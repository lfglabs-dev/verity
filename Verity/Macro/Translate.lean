import Lean
import Compiler.Modules.ERC20
import Compiler.Modules.Calls
import Compiler.Modules.Oracle
import Compiler.Modules.Precompiles
import Compiler.Selectors
import Compiler.CompilationModel.InternalNaming
import Compiler.Keccak.Sponge
import Verity.Macro.Translate.Parsing
import Verity.Macro.Translate.SSADesugar
import Verity.Macro.Translate.Expr
import Verity.Macro.Executable
import Verity.Macro.ExternalCalls
import Verity.Macro.Functions
import Verity.Macro.Interfaces
import Verity.Macro.Internal
import Verity.Macro.Storage
import Verity.Macro.Types
import Verity.Macro.Syntax

namespace Verity.Macro

open Lean
open Lean.Elab
open Lean.Elab.Command

set_option hygiene false

register_option verity.storageNamespace.default : Bool := {
  defValue := false
  descr := "Apply the default contract-name storage namespace to verity_contract declarations that omit storage_namespace"
}

private def translateCustomErrorArgExprs
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (errorDecls : Array ErrorDecl)
    (errorName : String)
    (args : Array Term)
    (translateExpr? : Option (Term → CommandElabM Term) := none) : CommandElabM (Array Term) := do
  let some errorDecl := errorDecls.find? (fun decl => decl.name == errorName)
    | throwError s!"unknown custom error '{errorName}'"
  if args.size != errorDecl.params.size then
    throwError s!"custom error '{errorName}' expects {errorDecl.params.size} args, got {args.size}"
  args.zip errorDecl.params |>.mapM fun (arg, expectedTy) => do
    let raw ← match translateExpr? with
      | some translate => translate arg
      | none => translatePureExprWithTypes fields constDecls immutableDecls params locals arg
    normalizeTranslatedExprForType expectedTy arg raw

/-- In a `tryCall … catch err => …` body, replace every `revert err` statement by
`replacement`; any other use of `err` is rejected (the compilation path keeps the
payload only as bytes to re-raise). `revert other` is left to the nested
`catch other =>` that binds it; a nested binder reusing `err` is rejected. -/
private def rewriteRevertPayload (errName : Ident) (replacement : Term) (seq : DoSeq)
    (checkNoOtherUse : Bool := true) : CommandElabM DoSeq := do
  let name := errName.getId
  let out ← seq.raw.replaceM fun stx => do
    match stx with
    | `(doElem| revert $x:ident) =>
        if x.getId == name then
          return some (← `(doElem| $replacement:term)).raw
        else
          return none
    | `(doElem| tryCall $_:term then $_:term catch $x:ident => $_:term) =>
        if x.getId == name then
          throwErrorAt x s!"nested catch payload '{name}' shadows an enclosing one; rename it"
        else
          return none
    | _ => return none
  if checkNoOtherUse && syntaxMentionsIdent out (toString name) then
    throwErrorAt errName
      s!"catch payload '{name}' can only be re-raised with `revert {name}`"
  return ⟨out⟩

/-- A `catch err =>` payload is the callee's revert data, so the attempt must be a call. -/
private def requireSelfCallAttemptForPayload (attempt : Term) (errName : Ident) :
    CommandElabM Unit := do
  match stripParens attempt with
  | `(term| selfCall $_:ident) | `(term| selfCall $_:ident($[$_:term],*)) => pure ()
  | _ =>
      throwErrorAt errName
        "`catch err =>` needs a `selfCall` attempt: a word attempt has no revert payload"

/-- A typed memory-array allocation `let x : Array T ← allocArray n` (`let mut` too): the
binder, the element type `T` (a single-word static type) and the untyped bind the rest of
the translation handles. An untyped `allocArray` allocates `Array Uint256`. -/
private def typedAllocArrayDoElem? (elem : TSyntax `doElem) :
    CommandElabM (Option (Ident × ValueType × TSyntax `doElem)) := do
  let (name, ty, rhs) ← match elem with
    | `(doElem| let $name:ident : $ty:term ← $rhs:term)
    | `(doElem| let mut $name:ident : $ty:term ← $rhs:term) => pure (name, ty, rhs)
    | _ => return none
  let `(term| allocArray $len:term) := stripParens rhs | return none
  match ← valueTypeFromSyntax #[] #[] #[] ty with
  | .array elemTy =>
      unless isSingleWordStaticValueType elemTy do
        throwErrorAt ty s!"allocArray supports only Array<wordLike>, got Array {renderValueType elemTy}"
      pure (some (name, elemTy, ← `(doElem| let $name:ident ← allocArray $len)))
  | other => throwErrorAt ty s!"allocArray allocates an Array, got {renderValueType other}"

/-- Give the memory-array local `name` the element type `elemTy`. -/
private def retypeMemoryArrayLocal (locals : Array TypedLocal) (name : String)
    (elemTy : ValueType) : Array TypedLocal :=
  locals.map fun l =>
    match l.source with
    | .memoryArray => if l.name == name then { l with ty := .array elemTy } else l
    | _ => l

/-- `returnReturndata` ends the call. It is accepted only in tail position of a function body:
the last statement of its path, directly or under `if`/`else`, with nothing after the enclosing
statements up to the end of the function, and never inside a loop or another construct. Then
nothing runs after it, in the executable EDSL as in the bytecode. `isTail` says whether `elems`
ends the function body. -/
private partial def checkReturnReturndataTailPosition
    (elems : Array (TSyntax `doElem)) (isTail : Bool) : CommandElabM Unit := do
  for elem in elems, i in [0:elems.size] do
    let tailHere := isTail && i + 1 == elems.size
    let checkSeq (seq : TSyntax `Lean.Parser.Term.doSeq) : CommandElabM Unit := do
      match seq with
      | `(doSeq| $[$inner:doElem]*) => checkReturnReturndataTailPosition inner tailHere
      | _ =>
          if syntaxMentionsReturnReturndata seq.raw then
            throwErrorAt seq returnReturndataTailError
    match elem with
    | `(doElem| returnReturndata) =>
        unless tailHere do throwErrorAt elem returnReturndataTailError
    | `(doElem| if $_:term then $thenSeq:doSeq else $elseSeq:doSeq) =>
        checkSeq thenSeq
        checkSeq elseSeq
    | `(doElem| if $_:term then $thenSeq:doSeq) =>
        checkSeq thenSeq
    | _ =>
        if syntaxMentionsReturnReturndata elem.raw then
          throwErrorAt elem returnReturndataTailError
where
  returnReturndataTailError : String :=
    "`returnReturndata` ends the call: it is only allowed as the last statement of a Unit " ++
      "function body, directly or under if/else, with nothing after it on any path " ++
      "(not in loops, constructors or modifiers)"

mutual
private partial def returnTypeContainsEnum : ValueType → Bool
  | .enum _ _ => true
  | .array ty | .fixedArray ty _ | .newtype _ ty => returnTypeContainsEnum ty
  | .tuple tys => tys.any returnTypeContainsEnum
  | .struct _ fields => fields.any (fun field => returnTypeContainsEnum field.snd)
  | _ => false

private partial def validateDoSeqExprTypes
    (ownerName : String)
    (returnTy : ValueType)
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (functions : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (doSeq : DoSeq) : CommandElabM Unit := do
  match doSeq with
  | `(doSeq| $[$elems:doElem]*) =>
      let _ ← validateDoElemsExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals elems
      pure ()
  | _ => throwErrorAt doSeq "unsupported branch body; expected do-sequence"

private partial def expectDoBlock (stx : Term) : CommandElabM DoSeq := do
  match stripParens stx with
  | `(term| do $body:doSeq) => pure body
  | _ => throwErrorAt stx "tryCall branch must be a do block"

private partial def validateDoElemsExprTypes
    (ownerName : String)
    (returnTy : ValueType)
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (functions : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (elems : Array (TSyntax `doElem)) : CommandElabM (Array TypedLocal) := do
  let mut branchLocals := locals
  for elem in elems do
    branchLocals ← validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params branchLocals elem
  pure branchLocals

private partial def validateDoElemExprTypes
    (ownerName : String)
    (returnTy : ValueType)
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (functions : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (elem : TSyntax `doElem) : CommandElabM (Array TypedLocal) := do
  let tupleCase? ← do
    let stx := elem.raw
    if stx.getKind == `Lean.Parser.Term.doLet then
      let decl := stx[3]
      let patDecl := decl[0]
      match tupleBinderNames? patDecl[0] with
      | some names =>
          let rhs : Term := ⟨patDecl[4]⟩
          match ← resolveTypedInterfaceCallEarly? fields constDecls immutableDecls externalDecls params locals rhs with
          | some (ext, _, _, some _, _) =>
              pure (some (locals ++ typedInterfaceTupleLocals ext names))
          | _ => match ← resolveQualifiedFunctionApp? fields constDecls immutableDecls externalDecls params locals rhs with
          | some (qualifiedName, _) =>
              let typedNames ← qualifiedTupleBindTypedLocals patDecl qualifiedName names
              pure (some (locals ++ typedNames))
          | none =>
              match (← tryExternalCallBindStmt? fields constDecls immutableDecls externalDecls params locals rhs names) with
              | some (_, typedNames) => pure (some (locals ++ typedNames))
              | none =>
                  match (← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs) with
                  | some valueTys =>
                      if names.size != valueTys.size then
                        throwErrorAt patDecl s!"tuple destructuring binds {names.size} names, but the source provides {valueTys.size} values"
                      for (name?, ty) in names.zip valueTys do
                        if let some name := name? then
                          requireSupportedLocalBindingType patDecl s!"local binding '{name}'" ty
                      let typedNames := (names.zip valueTys).filterMap fun (name?, ty) =>
                        name?.map (fun name => mkTypedLocal name ty)
                      pure (some (locals ++ typedNames))
                  | none => pure none
      | none => pure none
    else if stx.getKind == `Lean.Parser.Term.doLetArrow then
      let patDecl := stx[3]
      match tupleBinderNames? patDecl[0] with
      | some names =>
          let rhs : Term := ⟨patDecl[3][0]⟩
          match ← resolveTypedInterfaceCallEarly? fields constDecls immutableDecls externalDecls params locals rhs with
          | some (ext, _, _, some _, _) =>
              pure (some (locals ++ typedInterfaceTupleLocals ext names))
          | _ => match ← resolveQualifiedFunctionApp? fields constDecls immutableDecls externalDecls params locals rhs with
          | some (qualifiedName, _) =>
              let typedNames ← qualifiedTupleBindTypedLocals patDecl qualifiedName names
              pure (some (locals ++ typedNames))
          | none =>
              match (← tryExternalCallBindStmt? fields constDecls immutableDecls externalDecls params locals rhs names) with
              | some (_, typedNames) => pure (some (locals ++ typedNames))
              | none =>
                  match (← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs) with
                  | some valueTys =>
                      if names.size != valueTys.size then
                        throwErrorAt patDecl s!"tuple destructuring binds {names.size} names, but the source provides {valueTys.size} values"
                      for (name?, ty) in names.zip valueTys do
                        if let some name := name? then
                          requireSupportedLocalBindingType patDecl s!"local binding '{name}'" ty
                      let typedNames := (names.zip valueTys).filterMap fun (name?, ty) =>
                        name?.map (fun name => mkTypedLocal name ty)
                      pure (some (locals ++ typedNames))
                  | none => pure none
      | none => pure none
    else
      pure none
  match tupleCase? with
  | some typedLocals => pure typedLocals
  | none =>
      if let some desugared ← SSADesugar.desugarDiscardDoElem? "discard" "discard" params (typedLocalNames locals) #[] elem then
        validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls
          errorDecls eventDecls functions params locals desugared
      else if let some (name, elemTy, untyped) ← typedAllocArrayDoElem? elem then
        let locals ← validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls
          externalDecls errorDecls eventDecls functions params locals untyped
        pure (retypeMemoryArrayLocal locals (toString name.getId) elemTy)
      else if let some desugared ← SSADesugar.desugarTypedDoElem? elem then
        validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls
          errorDecls eventDecls functions params locals desugared
      else if let some desugared ← SSADesugar.desugarOneArmedIfDoElem? elem then
        validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls
          errorDecls eventDecls functions params locals desugared
      else match elem with
      | `(doElem| let mut $name:ident := $rhs:term) =>
          let ty ← inferPureExprType fields constDecls immutableDecls externalDecls params locals rhs
          requireSupportedLocalBindingType name s!"local binding '{toString name.getId}'" ty
          let interfaceName? ← interfaceNameOfTerm? params locals rhs
          pure <| locals.push (mkTypedLocal (toString name.getId) ty interfaceName?)
      | `(doElem| let mut $name:ident ← $rhs:term) =>
          validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls
            errorDecls eventDecls functions params locals (← `(doElem| let $name:ident ← $rhs:term))
      | `(doElem| let $name:ident := $rhs:term) =>
          match arrayElementAliasSource? params rhs with
          | some (paramName, index, elemTy) =>
              if syntaxContainsCallExternal index then
                throwErrorAt index
                  "arrayElement alias index cannot contain callExternal because the alias re-evaluates its index at each projection; bind the external result first"
              requireWordLikeType index "arrayElement alias index"
                (← inferPureExprType fields constDecls immutableDecls externalDecls params locals index)
              pure <| locals.push
                { name := toString name.getId
                  ty := elemTy
                  source := .arrayElement paramName index elemTy }
          | none =>
              let ty ← inferPureExprType fields constDecls immutableDecls externalDecls params locals rhs
              requireSupportedLocalBindingType name s!"local binding '{toString name.getId}'" ty
              let interfaceName? ← interfaceNameOfTerm? params locals rhs
              pure <| locals.push (mkTypedLocal (toString name.getId) ty interfaceName?)
      | `(doElem| let $name:ident ← $rhs:term) =>
          match stripParens rhs with
          | `(term| allocArray $len:term) =>
              requireWordLikeType len "allocArray length"
                (← inferPureExprType fields constDecls immutableDecls externalDecls params locals len)
              pure <| locals.push
                { name := toString name.getId
                  ty := .array .uint256
                  source := .memoryArray }
          | _ =>
              match ← localInternalArrayReturnBind? fields constDecls immutableDecls externalDecls functions params locals rhs with
              | some (_, _, elemTy) =>
                  pure <| locals.push
                    { name := toString name.getId
                      ty := .array elemTy
                      source := .memoryArray }
              | none =>
                  -- requireSomeUintError is the only bind source that takes
                  -- a custom-error name; validate the error name against the
                  -- contract's `errors` block before falling through to the
                  -- generic bind-source typer.
                  match stripParens rhs with
                  | `(term| requireSomeUintError $_optExpr:term $errorName:ident($args,*)) =>
                      let argTypes ← args.getElems.mapM
                        (inferPureExprType fields constDecls immutableDecls externalDecls params locals)
                      validateCustomErrorCall ownerName (toString errorName.getId)
                        params errorDecls args.getElems argTypes
                  | _ => pure ()
                  match ← resolveTypedInterfaceCall? fields constDecls immutableDecls externalDecls params locals rhs with
                  | some (_, _, _, some retTy, _) =>
                      requireSupportedLocalBindingType name s!"local binding '{toString name.getId}'" retTy
                      pure <| locals.push (mkTypedLocal (toString name.getId) retTy)
                  | some (_, _, _, none, _) =>
                      -- void interface method: cannot bind its (empty) result
                      throwErrorAt rhs s!"interface call '{toString name.getId}' binds a void method; call it as a statement, not `let ... ←`"
                  | none =>
                      match ← callResultBindStmt? fields constDecls immutableDecls externalDecls params locals rhs (toString name.getId) with
                      | some (_, resultLocal) =>
                          pure <| locals.push resultLocal
                      | none =>
                          let ty ← inferBindSourceType fields constDecls immutableDecls externalDecls functions params locals rhs
                          requireSupportedLocalBindingType name s!"local binding '{toString name.getId}'" ty
                          pure <| locals.push (mkTypedLocal (toString name.getId) ty)
      | `(doElem| $name:ident := $rhs:term) =>
          let actualTy ← inferPureExprType fields constDecls immutableDecls externalDecls params locals rhs
          let some localInfo := locals.find? (fun entry => entry.name == toString name.getId)
            | throwErrorAt name s!"cannot resolve type of variable '{toString name.getId}'"
          requireDeclaredValueType rhs s!"assignment to '{localInfo.name}'" localInfo.ty actualTy
          pure locals
      | `(doElem| $name:ident ← $rhs:term) =>
          let actualTy ← inferBindSourceType fields constDecls immutableDecls externalDecls functions params locals rhs
          let some localInfo := locals.find? (fun entry => entry.name == toString name.getId)
            | throwErrorAt name s!"cannot resolve type of variable '{toString name.getId}'"
          requireDeclaredValueType rhs s!"assignment to '{localInfo.name}'" localInfo.ty actualTy
          pure locals
      | `(doElem| return $value:term) =>
          let actualTy ←
            match (← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals value) with
            | some valueTys => pure (.tuple valueTys.toList)
            | none => inferPureExprType fields constDecls immutableDecls externalDecls params locals value
          if returnTypeContainsEnum returnTy then
            requireDeclaredValueType value s!"return from '{ownerName}'" returnTy actualTy
          pure locals
      | `(doElem| pure ()) =>
          pure locals
      | `(doElem| if $cond:term then $thenBranch:doSeq else $elseBranch:doSeq) =>
          requireBoolType cond "if condition" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals cond)
          validateDoSeqExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals thenBranch
          validateDoSeqExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals elseBranch
          pure locals
      | `(doElem| if $cond:term then $thenBranch:doSeq) =>
          validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls
            errorDecls eventDecls functions params locals
            (← `(doElem| if $cond:term then $thenBranch:doSeq else pure ()))
      | `(doElem| forEach $name:term $count:term $body:term) =>
          requireWordLikeType count "forEach count" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals count)
          match stripParens body with
          | `(term| do $[$inner:doElem]*) =>
              let _ ← validateDoElemsExprTypes
                ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params
                (locals.push (mkTypedLocal (← expectStringOrIdent name) .uint256))
                inner
              pure locals
          | _ => throwErrorAt body "forEach body must be a do block"
      | `(doElem| forEachSetBit $name:term $bitmap:term $body:term) =>
          requireWordLikeType bitmap "forEachSetBit bitmap" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals bitmap)
          match stripParens body with
          | `(term| do $[$inner:doElem]*) =>
              let _ ← validateDoElemsExprTypes
                ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params
                (locals.push (mkTypedLocal (← expectStringOrIdent name) .uint256))
                inner
              pure locals
          | _ => throwErrorAt body "forEachSetBit body must be a do block"
      | `(doElem| requireError $cond:term $errorName:ident($args,*)) =>
          requireBoolType cond "requireError condition" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals cond)
          let argTypes ← args.getElems.mapM
            (inferPureExprType fields constDecls immutableDecls externalDecls params locals)
          validateCustomErrorCall ownerName (toString errorName.getId)
            params errorDecls args.getElems argTypes
          pure locals
      | `(doElem| revert $errorName:ident($args,*)) =>
          let argTypes ← args.getElems.mapM
            (inferPureExprType fields constDecls immutableDecls externalDecls params locals)
          validateCustomErrorCall ownerName (toString errorName.getId)
            params errorDecls args.getElems argTypes
          pure locals
      | `(doElem| revertError $errorName:ident($args,*)) =>
          let argTypes ← args.getElems.mapM
            (inferPureExprType fields constDecls immutableDecls externalDecls params locals)
          validateCustomErrorCall ownerName (toString errorName.getId)
            params errorDecls args.getElems argTypes
          pure locals
      | `(doElem| panic($code:term)) =>
          requireWordLikeType code "panic code"
            (← inferPureExprType fields constDecls immutableDecls externalDecls params locals code)
          pure locals
      | `(doElem| tryCatch $attempt:term $handler:term) => do
          requireWordLikeType attempt "tryCatch attempt"
            (← inferPureExprType fields constDecls immutableDecls externalDecls params locals attempt)
          let (payloadName?, catchElems) ← parseTryCatchHandler handler
          validateTryCatchHandlerDoesNotUsePayload handler payloadName? catchElems
          let _ ← validateDoElemsExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals catchElems
          pure locals
      | `(doElem| revert $x:ident) =>
          -- Bound payloads are rewritten by their `catch x =>` before validation.
          throwErrorAt x s!"`revert {x.getId}` re-raises a payload bound by `catch {x.getId} =>`; none is in scope"
      | `(doElem| tryCall $attempt:term then $succ:term catch $err:ident => $fail:term) => do
          requireSelfCallAttemptForPayload attempt err
          let failSeq ← rewriteRevertPayload err (← `(term| revertEmpty)) (← expectDoBlock fail)
          let plain ← `(doElem| tryCall $attempt then $succ catch (do $failSeq))
          validateDoElemExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls
            errorDecls eventDecls functions params locals plain
      | `(doElem| tryCall $attempt:term then $succ:term catch $fail:term) => do
          match stripParens attempt with
          | `(term| selfCall $fn:ident) =>
              unless functions.any (fun f => f.name == toString fn.getId) do
                throwErrorAt fn s!"selfCall '{fn.getId}' does not name a function of this contract"
              if let some target := functions.find? (fun f => f.name == toString fn.getId) then
                unless target.params.isEmpty do
                  throwErrorAt fn s!"selfCall '{fn.getId}' expects {target.params.size} argument(s), got 0; use `selfCall {fn.getId}(...)`"
          | `(term| selfCall $fn:ident($[$args:term],*)) =>
              let some target := functions.find? (fun f => f.name == toString fn.getId)
                | throwErrorAt fn s!"selfCall '{fn.getId}' does not name a function of this contract"
              unless target.params.size == args.size do
                throwErrorAt fn s!"selfCall '{fn.getId}' expects {target.params.size} argument(s), got {args.size}"
              for (arg, param) in args.zip target.params do
                let actualTy ← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg
                unless actualTy == param.ty || (isNatLiteralTerm arg && numericLiteralCompatibleValueType param.ty) do
                  throwErrorAt arg
                    s!"selfCall '{fn.getId}' argument '{param.name}' expects {renderValueType param.ty}, got {renderValueType actualTy}"
          | _ =>
              requireWordLikeType attempt "try attempt"
                (← inferPureExprType fields constDecls immutableDecls externalDecls params locals attempt)
          let succSeq ← expectDoBlock succ
          let failSeq ← expectDoBlock fail
          validateDoSeqExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals succSeq
          validateDoSeqExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals failSeq
          pure locals
      | `(doElem| unsafe $_reason:str do $body:doSeq) =>
          validateDoSeqExprTypes ownerName returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions params locals body
          pure locals
      | `(doElem| ecmBind $names:term $module:term $args:term) =>
          let resultVars ← expectStringList names
          ensureFreshLocalNames (typedLocalNames locals) (resultVars.map some) names
          validateEcmExprListLiteral fields constDecls immutableDecls externalDecls params locals
            args "ECM argument"
          validateResultEcmModuleTerm module resultVars
          pure <| locals ++ resultVars.map (fun name => mkTypedLocal name .uint256)
      | `(doElem| emit $eventName:term $values:term) =>
          match stripParens values with
          | `(term| [ $[$args],* ]) =>
              let eventNameString ← expectStringOrIdent eventName
              let some eventDecl := eventDecls.find? (fun ev => ev.name == eventNameString)
                | throwErrorAt eventName s!"unknown event '{eventNameString}'"
              if eventDecl.params.size != args.size then
                throwErrorAt values
                  s!"event '{eventNameString}' expects {eventDecl.params.size} args, got {args.size}"
              let mut branchLocals := locals
              for (arg, eventParam) in args.zip eventDecl.params do
                if (emitAbiLiteralItems? arg).isSome then
                  if eventParam.isIndexed then
                    throwErrorAt arg s!"event '{eventNameString}' indexed parameter '{eventParam.name}' cannot take an ABI literal"
                  validateEmitAbiLiteral
                    (inferPureExprType fields constDecls immutableDecls externalDecls params branchLocals)
                    eventParam.ty arg
                  continue
                match ← localInternalArrayReturnBind? fields constDecls immutableDecls externalDecls functions params branchLocals arg with
                | some (_, _, elemTy) =>
                    let tempName := freshSyntheticLocalName "emit_array" params branchLocals #[]
                    branchLocals := branchLocals.push
                      { name := tempName
                        ty := .array elemTy
                        source := .memoryArray }
                | none =>
                    let actualTy ← inferEmitArgExprType fields constDecls immutableDecls externalDecls params branchLocals arg
                    if let expectedTy@(.enum _ _) := eventParam.ty then
                      requireDeclaredValueType arg
                        s!"event '{eventNameString}' parameter '{eventParam.name}'"
                        expectedTy actualTy
              pure locals
          | _ => throwErrorAt values "expected list literal [..]"
      | `(doElem| $stmt:term) =>
          validateEffectStmtExprTypes fields constDecls immutableDecls externalDecls functions params locals stmt
          pure locals
      | _ => throwErrorAt elem "unsupported do element"

private partial def validateEffectStmtExprTypes
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (stx : Term) : CommandElabM Unit := do
  let stx := stripParens stx
  match stx with
  | `(term| safeTransfer $token:term $to:term $amount:term) =>
      for arg in [token, to, amount] do
        requireWordLikeType arg "ERC-20 helper" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg)
  | `(term| safeTransferFrom $token:term $fromAddr:term $to:term $amount:term) =>
      for arg in [token, fromAddr, to, amount] do
        requireWordLikeType arg "ERC-20 helper" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg)
  | `(term| safeApprove $token:term $spender:term $amount:term) =>
      for arg in [token, spender, amount] do
        requireWordLikeType arg "ERC-20 helper" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg)
  | `(term| legacyStringSafeTransfer $token:term $to:term $amount:term) =>
      for arg in [token, to, amount] do
        requireWordLikeType arg "ERC-20 helper" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg)
  | `(term| legacyStringSafeTransferFrom $token:term $fromAddr:term $to:term $amount:term) =>
      for arg in [token, fromAddr, to, amount] do
        requireWordLikeType arg "ERC-20 helper" (← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg)
  | `(term| setStorage $field:ident $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.adtInfo?, f.ty with
      | some _, _ => pure ()
      | none, .scalar (.adt _ _) => pure ()
      | _, .scalar (expectedTy@(.enum _ _)) =>
          requireDeclaredValueType value "setStorage value" expectedTy
            (← inferPureExprType fields constDecls immutableDecls externalDecls params locals value)
      | _, _ =>
          let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
          pure ()
  | `(term| setStorageAddr $_field:ident $value:term)
    | `(term| require $value:term $_msg) =>
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      pure ()
  | `(term| setPackedStorage $_field:ident $_wordOffset:num $value:term) =>
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      pure ()
  | `(term| pushStorageArray $_field:ident $value:term) => do
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      pure ()
  | `(term| popStorageArray $_field:ident) =>
      pure ()
  | `(term| setStorageArrayElement $_field:ident $index:term $value:term) => do
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals index
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      pure ()
  | `(term| setMapping $field:ident $key:term $value:term) | `(term| setMappingAddr $field:ident $key:term $value:term)
    | `(term| setMappingUint $field:ident $key:term $value:term) | `(term| setMappingUintAddr $field:ident $key:term $value:term)
    | `(term| setMappingWord $field:ident $key:term $_wordOffset:num $value:term) => do
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key
      let actualTy ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      if let some f := fields.find? (fun f => f.name == toString field.getId) then
        if let some expectedTy := storageTypeMappingValueType? f.ty then
          requireDeclaredValueType value "mapping value" expectedTy actualTy
  | `(term| setStructMember $_field:term $key:term $_member:term $value:term) => do
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
  | `(term| setMapping2 $field:ident $key1:term $key2:term $value:term) => do
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key1
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key2
      let actualTy ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      if let some f := fields.find? (fun f => f.name == toString field.getId) then
        if let some expectedTy := storageTypeMappingValueType? f.ty then
          requireDeclaredValueType value "mapping value" expectedTy actualTy
  | `(term| setStructMember2 $_field:term $key1:term $key2:term $_member:term $value:term) => do
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key1
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key2
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
  | `(term| setMappingN $field:ident $keys:term $value:term) => do
      for key in (← expectMappingKeyTerms keys) do
        let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals key
      let actualTy ← inferPureExprType fields constDecls immutableDecls externalDecls params locals value
      if let some f := fields.find? (fun f => f.name == toString field.getId) then
        if let some expectedTy := storageTypeMappingValueType? f.ty then
          requireDeclaredValueType value "mapping value" expectedTy actualTy
  | `(term| setMemoryArrayElement $name:term $index:term $value:term) => do
      let (_, elemTy) ← requireSupportedMemoryArrayLocal name "setMemoryArrayElement" locals
      unless isSingleWordStaticValueType elemTy do
        throwErrorAt name s!"setMemoryArrayElement currently supports only Array<wordLike> memory locals, got Array {renderValueType elemTy}"
      requireWordLikeType index "memory array index"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals index)
      requireDeclaredValueType value "setMemoryArrayElement value" elemTy
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals value)
      pure ()
  | `(term| mstore $offset:term $value:term) | `(term| memoryStore($offset, $value))
    | `(term| tstore $offset:term $value:term) => do
      requireWordLikeType offset "memory-store offset"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals offset)
      requireWordLikeType value "memory-store value"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals value)
  | `(term| copyBytes $data:term $destOffset:term) => do
      match directParamNameWithType? params data, paramDynamicMemberProjection? params data with
      | some (_, .bytes), _ => pure ()
      | _, some (_, .bytes, _) => pure ()
      | _, _ => throwErrorAt data "copyBytes expects a Bytes parameter or a Bytes member of a struct parameter"
      requireWordLikeType destOffset "copyBytes destination offset"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals destOffset)
  | `(term| calldatacopy $destOffset:term $sourceOffset:term $size:term)
    | `(term| returndataCopy $destOffset:term $sourceOffset:term $size:term)
    | `(term| returnDataCopy($destOffset, $sourceOffset, $size)) => do
      requireWordLikeType destOffset "returndata-copy destination offset"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals destOffset)
      requireWordLikeType sourceOffset "returndata-copy source offset"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals sourceOffset)
      requireWordLikeType size "returndata-copy size"
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals size)
  | `(term| rawLog $topics:term $dataOffset:term $dataSize:term) => do
      match stripParens topics with
      | `(term| [ $[$xs],* ]) =>
          for x in xs do
            let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals x
      | _ => throwErrorAt topics "expected list literal [..]"
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals dataOffset
      let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals dataSize
  | `(term| returnValues $values:term) => do
      match stripParens values with
      | `(term| [ $[$xs],* ]) =>
          for x in xs do
            let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals x
      | _ => throwErrorAt values "expected list literal [..]"
      pure ()
  | `(term| emit $_eventName:term $values:term) => do
      match stripParens values with
      | `(term| [ $[$xs],* ]) =>
          for x in xs do
            if (emitAbiLiteralItems? x).isSome then
              validateEmitAbiLiteralLeaves
                (inferPureExprType fields constDecls immutableDecls externalDecls params locals) x
            else
              let _ ← inferEmitArgExprType fields constDecls immutableDecls externalDecls params locals x
      | _ => throwErrorAt values "expected list literal [..]"
      pure ()
  | `(term| ecmDo $_module:term $args:term) => do
      validateEcmExprListLiteral fields constDecls immutableDecls externalDecls params locals
        args "ECM argument"
      pure ()
  | `(term| returnArray $name:term) => do
      match localMemoryArray? locals name with
      | some (_, elemTy) =>
          unless isSingleWordStaticValueType elemTy do
            throwErrorAt name s!"returnArray currently supports only Array<wordLike> memory locals, got Array {renderValueType elemTy}"
      | none =>
          let ty ← requireDirectParamRef name "returnArray" params
          requireSupportedReturnArrayType name "returnArray" ty
  | `(term| returnBytes $name:term) => do
      let ty ← requireDirectParamRef name "returnBytes" params
      requireSupportedReturnBytesType name "returnBytes" ty
  | `(term| returnStorageWords $name:term) => do
      let ty ← requireDirectParamRef name "returnStorageWords" params
      requireSupportedReturnStorageWordsType name "returnStorageWords" ty
  | `(term| returnCodeData $pointer:term) => do
      requireDeclaredValueType pointer "returnCodeData pointer" .address
        (← inferPureExprType fields constDecls immutableDecls externalDecls params locals pointer)
  | `(term| externalCallBind $_names:term $_fnName:term $args:term)
    | `(term| tryExternalCallBind $_successVar:term $_names:term $_fnName:term $args:term) =>
      match stripParens args with
      | `(term| [ $[$xs],* ]) =>
          for x in xs do
            let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals x
      | _ => throwErrorAt args "expected list literal [..]"
  | `(term| callExternal $name:ident ($[$args:term],*)) => do
      let extName := toString name.getId
      let ext ← match externalDecls.find? (fun ext => ext.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown linked external '{extName}'"
      unless ext.returnTys.isEmpty do
        throwErrorAt stx s!"callExternal '{extName}' returns values; bind it with `let ... ← ...`"
      validateLinkedExternalCallArgs fields constDecls immutableDecls externalDecls params locals
        extName ext.params args
      let _ ← translateLinkedExternalCallArgs fields constDecls immutableDecls params locals args
  | `(term| revertEmpty) | `(term| revertReturndata) | `(term| returnReturndata) =>
      pure ()
  | `(term| revertBytes $name:term) =>
      unless (memoryBytesLocal? locals name).isSome do
        throwErrorAt name "revertBytes expects the Bytes of a (Bool, Bytes) typed-interface return"
  | _ =>
      -- a typed interface call in statement position is only valid when the
      -- method is void; `resolveTypedInterfaceCall?` already validates arg
      -- count, arg types, and the supported typed-interface ABI fragment.
      match ← resolveTypedInterfaceCall? fields constDecls immutableDecls externalDecls params locals stx with
      | some (_, _, _, none, _) => do
          pure ()
      | some (_, _, _, some retTy, _) =>
          throwErrorAt stx
            s!"interface call returns {renderValueType retTy}; bind it with `let ... ← ...`"
      | none =>
      match ← resolveLocalFunctionApp? fields constDecls immutableDecls externalDecls functions params locals stx with
      | some (fn, argTerms) =>
          ensureCallableAsInternalHelper stx fn
          if fn.returnTy != .unit then
            throwErrorAt stx
              s!"helper call '{fn.name}' returns {renderValueType fn.returnTy}; use `let ... ← {fn.name} ...` or tuple destructuring"
          for arg in argTerms do
            let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals arg
          pure ()
      | none =>
          let _ ← inferPureExprType fields constDecls immutableDecls externalDecls params locals stx
          pure ()
end

private def validateFunctionBodyExprTypes
    (fields : Array StorageFieldDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (fn : FunctionDecl) : CommandElabM Unit := do
  match fn.body with
  | `(term| do $[$elems:doElem]*) =>
      -- Generated enum casts accept a raw Uint256, guard it against the member
      -- count, and only then return it as the enum. Type the guarded parameter
      -- as that enum while validating this compiler-generated body so the
      -- exact enum-return rule does not reject the proven refinement.
      let validationParams :=
        match fn.isInternal, fn.returnTy, fn.params with
        | true, enumTy@(.enum enumName _), #[param] =>
            if fn.name == enumName && param.ty == .uint256 then
              #[{ param with ty := enumTy }]
            else
              fn.params
        | _, _, _ => fn.params
      let _ ← validateDoElemsExprTypes fn.name fn.returnTy fields constDecls immutableDecls externalDecls errorDecls eventDecls functions validationParams #[] elems
      if syntaxMentionsReturnReturndata fn.body.raw then
        if fn.returnTy != .unit then
          throwErrorAt fn.body (s!"function '{fn.name}' uses `returnReturndata`, which ends " ++
            "the call with the forwarded bytes: its return type must be Unit")
      checkReturnReturndataTailPosition elems true
  | _ => throwErrorAt fn.body "function body must be a do block"

private def validateConstantExprTypes
    (constDecls : Array ConstantDecl) : CommandElabM Unit := do
  for constant in constDecls do
    let inferredTy ← inferPureExprType #[] constDecls #[] #[] #[] #[] constant.body
    -- Enum members are the only compiler-generated enum literals. Their
    -- qualified name and in-range ordinal make the exception unforgeable by
    -- ordinary user constants; every other enum value remains exact-typed.
    let generatedEnumMember := match constant.ty, inferredTy, constant.body.raw.isNatLit? with
      | .enum enumName memberCount, .uint256, some value =>
          constant.name.startsWith s!"{enumName}." && value < memberCount
      | _, _, _ => false
    unless generatedEnumMember do
      requireDeclaredValueType constant.body s!"constant '{constant.name}'" constant.ty inferredTy

private def validateConstructorBodyExprTypes
    (fields : Array StorageFieldDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (ctor : ConstructorDecl) : CommandElabM Unit := do
  match ctor.body with
  | `(term| do $[$elems:doElem]*) =>
      let _ ← validateDoElemsExprTypes "constructor" .unit fields constDecls immutableDecls externalDecls errorDecls eventDecls functions ctor.params #[] elems
      checkReturnReturndataTailPosition elems false
  | _ => throwErrorAt ctor.body "constructor body must be a do block"

private def translateERC20BindStmt?
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (varName : String)
    (rhs : Term) : CommandElabM (Option Term) := do
  let rhs := stripParens rhs
  match rhs with
  | `(term| balanceOf $token:term $owner:term) =>
      match lookupFunctionByNameAndArity functions "balanceOf" 2 with
      | some localFn =>
          throwErrorAt rhs
            s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
      | none =>
          let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
          let ownerExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals owner
          pure <| some (← `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.Modules.ERC20.balanceOfModule $(strTerm varName))
            [$tokenExpr, $ownerExpr]))
  | `(term| allowance $token:term $owner:term $spender:term) =>
      match lookupFunctionByNameAndArity functions "allowance" 3 with
      | some localFn =>
          throwErrorAt rhs
            s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
      | none =>
          let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
          let ownerExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals owner
          let spenderExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals spender
          pure <| some (← `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.Modules.ERC20.allowanceModule $(strTerm varName))
            [$tokenExpr, $ownerExpr, $spenderExpr]))
  | `(term| totalSupply $token:term) =>
      match lookupFunctionByNameAndArity functions "totalSupply" 1 with
      | some localFn =>
          throwErrorAt rhs
            s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
      | none =>
          let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
          pure <| some (← `(Compiler.CompilationModel.Stmt.ecm
            (Compiler.Modules.ERC20.totalSupplyModule $(strTerm varName))
            [$tokenExpr]))
  | _ => pure none

private def adtConstructorApp? (stx : Term) : Option (Ident × Array Term) :=
  let stx := stripParens stx
  match stx with
  | `(term| $ctor:ident) => some (ctor, #[])
  | `(term| $ctor:ident $args:term*) => some (ctor, args)
  | _ => none

private def adtConstructorSyntax? (stx : Term) : Option (String × Array Term) :=
  let stx := stripParens stx
  match stx with
  | `(term| $variant:str) => some (variant.getString, #[])
  | `(term| ($variant:str, [ $[$args:term],* ])) => some (variant.getString, args)
  | `(term| adt $variant:str) => some (variant.getString, #[])
  | `(term| adt $variant:str [ $[$args:term],* ]) => some (variant.getString, args)
  | _ =>
      match adtConstructorApp? stx with
      | some (variant, args) =>
          if toString variant.getId == "adt" then
            match args with
            | #[arg] =>
                match stripParens arg with
                | `(term| $variant:str) => some (variant.getString, #[])
                | _ => none
            | #[arg, argList] =>
                match stripParens arg, stripParens argList with
                | `(term| $variant:str), `(term| [ $[$payloadArgs:term],* ]) =>
                    some (variant.getString, payloadArgs)
                | _, _ => none
            | _ => none
          else
            some (toString variant.getId, args)
      | none => none

private def translateAdtConstructForStorage
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (adtName : String)
    (value : Term) : CommandElabM Term := do
  match adtConstructorSyntax? value with
  | some (variantName, args) =>
      let argExprs ← args.mapM
        (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals)
      `(Compiler.CompilationModel.Expr.adtConstruct
          $(strTerm adtName)
          $(strTerm variantName)
          [ $[$argExprs],* ])
  | none =>
      throwErrorAt value
        s!"ADT storage assignment for '{adtName}' must use a variant constructor so payload slots are preserved"

private def storageFieldAdtName? (field : StorageFieldDecl) : Option String :=
  match field.adtInfo? with
  | some (adtName, _) => some adtName
  | none =>
      match field.ty with
      | .scalar (.adt adtName _) => some adtName
      | _ => none

/-- `revertBytes data`: revert with the `Bytes` of a `(Bool, Bytes)` typed-interface return. -/
private def translateRevertBytesStmt (locals : Array TypedLocal) (name : Term) :
    CommandElabM Term := do
  let some localName := memoryBytesLocal? locals name
    | throwErrorAt name "revertBytes expects the Bytes of a (Bool, Bytes) typed-interface return"
  let lengthWord := memoryArrayDataOffsetName (Compiler.Modules.Calls.abiReturnBytesArrayName localName)
  `(Compiler.CompilationModel.Stmt.ecm Compiler.Modules.Calls.revertMemoryBytesModule
      [Compiler.CompilationModel.Expr.add
         (Compiler.CompilationModel.Expr.localVar $(strTerm lengthWord))
         (Compiler.CompilationModel.Expr.literal 32),
       $(← memoryBytesLengthExpr localName)])

/-- A void typed-interface call in statement position: the ABI-frame call module for
`isAbiFrameTypedInterface` methods, otherwise the no-return ECM (selector + args call,
failure-returndata bubbled, but no returndatasize check and no return decode). -/
private def translateVoidTypedInterfaceCallStmt
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (ext : ExternalDecl) (target : Term) (argTerms : Array Term) (selector : Nat) :
    CommandElabM Term := do
  let targetExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals target
  if isAbiFrameTypedInterface ext.params ext.returnTys then
    let (shapes, words) ← translateAbiFrameCallArgs fields constDecls immutableDecls
      externalDecls params locals ext.params argTerms
    return ← abiFrameCallStmt ext selector targetExpr shapes words
      (← `(Compiler.Modules.Calls.AbiCallReturnShape.words []))
  -- One expression per ABI word (a static tuple argument contributes one per component).
  let argExprs ← translateLinkedExternalCallArgs fields constDecls immutableDecls params locals argTerms
    (translateExpr? := some (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals))
  let isStaticTerm ← if ext.isView then `(true) else `(false)
  `(Compiler.CompilationModel.Stmt.ecm
      (Compiler.Modules.Calls.noReturnModule
        $(natTerm selector)
        $(natTerm argExprs.size)
        $isStaticTerm)
      [ $targetExpr, $[$argExprs],* ])

private def translateEffectStmt
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (stx : Term) : CommandElabM Term := do
  let stx := stripParens stx
  match stx with
  | `(term| safeTransfer $token:term $to:term $amount:term) =>
      match lookupFunctionByNameAndArity functions "safeTransfer" 3 with
      | some localFn =>
          throwErrorAt stx
            s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
      | _ =>
          let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
          let toExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals to
          let amountExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals amount
          `(Compiler.CompilationModel.Stmt.ecm
              Compiler.Modules.ERC20.safeTransferModule
              [$tokenExpr, $toExpr, $amountExpr])
  | `(term| safeTransferFrom $token:term $fromAddr:term $to:term $amount:term) =>
      match lookupFunctionByNameAndArity functions "safeTransferFrom" 4 with
      | some localFn =>
          throwErrorAt stx
            s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
      | _ =>
          let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
          let fromExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals fromAddr
          let toExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals to
          let amountExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals amount
          `(Compiler.CompilationModel.Stmt.ecm
              Compiler.Modules.ERC20.safeTransferFromModule
              [$tokenExpr, $fromExpr, $toExpr, $amountExpr])
   | `(term| safeApprove $token:term $spender:term $amount:term) =>
       match lookupFunctionByNameAndArity functions "safeApprove" 3 with
       | some localFn =>
           throwErrorAt stx
             s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
       | _ =>
           let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
           let spenderExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals spender
           let amountExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals amount
           `(Compiler.CompilationModel.Stmt.ecm
               Compiler.Modules.ERC20.safeApproveModule
               [$tokenExpr, $spenderExpr, $amountExpr])
   | `(term| legacyStringSafeTransfer $token:term $to:term $amount:term) =>
       match lookupFunctionByNameAndArity functions "legacyStringSafeTransfer" 3 with
       | some localFn =>
           throwErrorAt stx
             s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
       | _ =>
           let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
           let toExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals to
           let amountExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals amount
           `(Compiler.CompilationModel.Stmt.ecm
               Compiler.Modules.ERC20.legacyStringSafeTransferModule
               [$tokenExpr, $toExpr, $amountExpr])
   | `(term| legacyStringSafeTransferFrom $token:term $fromAddr:term $to:term $amount:term) =>
       match lookupFunctionByNameAndArity functions "legacyStringSafeTransferFrom" 4 with
       | some localFn =>
           throwErrorAt stx
             s!"ERC-20 helper form '{localFn.name}' conflicts with contract function '{localFn.name}'; rename the function or avoid the direct helper syntax here"
       | _ =>
           let tokenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals token
           let fromExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals fromAddr
           let toExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals to
           let amountExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals amount
           `(Compiler.CompilationModel.Stmt.ecm
               Compiler.Modules.ERC20.legacyStringSafeTransferFromModule
               [$tokenExpr, $fromExpr, $toExpr, $amountExpr])
   | `(term| ecmDo $module:term $args:term) =>
      validateEffectOnlyEcmModuleTerm module
      -- Same expansion as `ecmCall`/`ecmBind` and as the model (`executableEcmArgWords`):
      -- a direct dynamic parameter is passed as `data_offset, length`.
      let argExprs ← expectEcmExprList fields constDecls immutableDecls params locals args
        (some (translateDeclaredPureExpr
          fields constDecls immutableDecls externalDecls params locals))
      `(Compiler.CompilationModel.Stmt.ecm
          $module
          [ $[$argExprs],* ])
  | `(term| setStorage $field:ident $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match storageFieldAdtName? f with
      | some adtName =>
          `(Compiler.CompilationModel.Stmt.setStorage
              $(strTerm f.name)
              $(← translateAdtConstructForStorage fields constDecls immutableDecls externalDecls params locals adtName value))
      | none =>
          match f.ty with
          | .scalar .uint256 | .scalar .int256 | .scalar .uint8 | .scalar .uint16 | .scalar (.uintN _)
          | .scalar (.newtype _ .uint256) | .scalar (.enum _ _) =>
              `(Compiler.CompilationModel.Stmt.setStorage $(strTerm f.name) $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
          | .scalar .bool =>
              requireBoolType value s!"setStorage {f.name}"
                (← inferPureExprType fields constDecls immutableDecls externalDecls params locals value)
              `(Compiler.CompilationModel.Stmt.setStorage $(strTerm f.name) $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
          | .scalar (.adt adtName _) =>
              `(Compiler.CompilationModel.Stmt.setStorage
                  $(strTerm f.name)
                  $(← translateAdtConstructForStorage fields constDecls immutableDecls externalDecls params locals adtName value))
          | .scalar .address | .scalar (.newtype _ .address) =>
              throwErrorAt stx s!"field '{f.name}' is Address-valued; use setStorageAddr"
          | .dynamicArray _ =>
              throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
          | _ =>
              throwErrorAt stx s!"field '{f.name}' is not Uint256; use setStorageAddr"
  | `(term| setStorageAddr $field:ident $value) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .scalar .address | .scalar (.newtype _ .address) =>
          `(Compiler.CompilationModel.Stmt.setStorageAddr $(strTerm f.name) $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .scalar .uint256 | .scalar (.newtype _ .uint256) =>
          throwErrorAt stx s!"field '{f.name}' is Uint256-valued; use setStorage"
      | .dynamicArray _ | .scalar (.fixedArray (.uintN 128) _) =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
      | _ =>
          throwErrorAt stx s!"field '{f.name}' is not Address; use setStorage"
  | `(term| setPackedStorage $field:ident $wordOffset:num $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .scalar _ =>
          `(Compiler.CompilationModel.Stmt.setStorageWord
              $(strTerm f.name)
              $(natTerm (← natFromSyntax wordOffset))
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .dynamicArray _ =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; setPackedStorage requires a scalar root slot"
      | .mappingAddressToUint256 | .mappingUintToUint256 | .mapping2AddressToAddressToUint256
      | .mappingAddressToEnum _ _ | .mappingUintToEnum _ _ | .mapping2AddressToAddressToEnum _ _
      | .mappingChain _ | .mappingChainEnum _ _ _ | .mappingStruct _ _ | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a mapping; setPackedStorage requires a scalar root slot"
  | `(term| setMapping $field:ident $key:term $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .mappingAddressToUint256 | .mappingAddressToEnum _ _ =>
          `(Compiler.CompilationModel.Stmt.setMapping
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mappingUintToUint256 | .mappingUintToEnum _ _ =>
          `(Compiler.CompilationModel.Stmt.setMappingUint
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mapping2AddressToAddressToUint256 | .mapping2AddressToAddressToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a double mapping; use setMapping2"
      | .mappingChain _ | .mappingChainEnum _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' uses {storageTypeMappingDepth? f.ty |>.getD 0} mapping keys; use setMappingN"
      | .dynamicArray _ =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
      | .mappingStruct _ _ | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember/setStructMember2"
      | .scalar _ => throwErrorAt stx s!"field '{f.name}' is not a mapping"
  | `(term| setMappingAddr $field:ident $key:term $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .mappingAddressToUint256 =>
          `(Compiler.CompilationModel.Stmt.setMapping
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mappingUintToUint256 =>
          throwErrorAt stx s!"field '{f.name}' is Uint256-keyed; use setMappingUintAddr"
      | .mappingAddressToEnum _ _ | .mappingUintToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is enum-valued; use setMapping/setMappingUint"
      | .mapping2AddressToAddressToUint256 | .mapping2AddressToAddressToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a double mapping; use setMapping2"
      | .mappingChain _ | .mappingChainEnum _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' uses {storageTypeMappingDepth? f.ty |>.getD 0} mapping keys; use setMappingN"
      | .dynamicArray _ =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
      | .mappingStruct _ _ | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember/setStructMember2"
      | .scalar _ => throwErrorAt stx s!"field '{f.name}' is not a mapping"
  | `(term| setMappingUint $field:ident $key:term $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .mappingUintToUint256 | .mappingUintToEnum _ _ =>
          `(Compiler.CompilationModel.Stmt.setMappingUint
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mappingAddressToUint256 | .mappingAddressToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is Address-keyed; use setMapping"
      | .mapping2AddressToAddressToUint256 | .mapping2AddressToAddressToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a double mapping; use setMapping2"
      | .mappingChain _ | .mappingChainEnum _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' uses {storageTypeMappingDepth? f.ty |>.getD 0} mapping keys; use setMappingN"
      | .dynamicArray _ =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
      | .mappingStruct _ _ | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember/setStructMember2"
      | .scalar _ => throwErrorAt stx s!"field '{f.name}' is not a mapping"
  | `(term| setMappingUintAddr $field:ident $key:term $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .mappingUintToUint256 =>
          `(Compiler.CompilationModel.Stmt.setMappingUint
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mappingAddressToUint256 =>
          throwErrorAt stx s!"field '{f.name}' is Address-keyed; use setMappingAddr"
      | .mappingAddressToEnum _ _ | .mappingUintToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is enum-valued; use setMapping/setMappingUint"
      | .mapping2AddressToAddressToUint256 | .mapping2AddressToAddressToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a double mapping; use setMapping2"
      | .mappingChain _ | .mappingChainEnum _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' uses {storageTypeMappingDepth? f.ty |>.getD 0} mapping keys; use setMappingN"
      | .dynamicArray _ =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
      | .mappingStruct _ _ | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember/setStructMember2"
      | .scalar _ => throwErrorAt stx s!"field '{f.name}' is not a mapping"
  | `(term| setMappingWord $field:ident $key:term $wordOffset:num $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .mappingAddressToUint256 | .mappingUintToUint256
        | .mappingAddressToEnum _ _ | .mappingUintToEnum _ _ =>
          `(Compiler.CompilationModel.Stmt.setMappingWord
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key)
              $wordOffset
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mapping2AddressToAddressToUint256 | .mapping2AddressToAddressToEnum _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a double mapping; use setMapping2Word"
      | .mappingStruct _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember"
      | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a nested struct mapping; use setStructMember2"
      | .dynamicArray _ =>
          throwErrorAt stx s!"field '{f.name}' is a storage dynamic array; use pushStorageArray/popStorageArray/setStorageArrayElement"
      | .scalar _ => throwErrorAt stx s!"field '{f.name}' is not a mapping"
      | .mappingChain _ | .mappingChainEnum _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' uses {storageTypeMappingDepth? f.ty |>.getD 0} mapping keys; use setMappingN"
  | `(term| setMapping2 $field:ident $key1:term $key2:term $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .mapping2AddressToAddressToUint256 | .mapping2AddressToAddressToEnum _ _ =>
          `(Compiler.CompilationModel.Stmt.setMapping2
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key1)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals key2)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | .mappingStruct2 _ _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a nested struct mapping; use setStructMember2"
      | .mappingStruct _ _ =>
          throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember"
      | _ => throwErrorAt stx s!"field '{f.name}' is not a double mapping"
  | `(term| setMappingN $field:ident $keys:term $value:term) => do
      let f ← lookupStorageField fields (toString field.getId)
      let keyTerms ← expectMappingKeyTerms keys
      match storageTypeMappingKeyTypes? f.ty with
      | some keyTypes =>
          if keyTerms.size != keyTypes.length then
            throwErrorAt stx s!"field '{f.name}' expects {keyTypes.length} mapping keys, but setMappingN received {keyTerms.size}"
          let keyExprs ← keyTerms.mapM (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals)
          `(Compiler.CompilationModel.Stmt.setMappingChain
              $(strTerm f.name)
              [ $[$keyExprs],* ]
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | none =>
          match f.ty with
          | .mappingStruct _ _ | .mappingStruct2 _ _ _ =>
              throwErrorAt stx s!"field '{f.name}' is a struct-valued mapping; use setStructMember/setStructMember2"
          | _ => throwErrorAt stx s!"field '{f.name}' is not a mapping"
  | `(term| pushStorageArray $field:ident $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .dynamicArray _ =>
          `(Compiler.CompilationModel.Stmt.storageArrayPush
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | _ => throwErrorAt stx s!"field '{f.name}' is not a storage dynamic array"
  | `(term| popStorageArray $field:ident) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .dynamicArray _ =>
          `(Compiler.CompilationModel.Stmt.storageArrayPop $(strTerm f.name))
      | _ => throwErrorAt stx s!"field '{f.name}' is not a storage dynamic array"
  | `(term| setStorageArrayElement $field:ident $index:term $value:term) =>
      let f ← lookupStorageField fields (toString field.getId)
      match f.ty with
      | .dynamicArray _ | .scalar (.fixedArray (.uintN 128) _) =>
          `(Compiler.CompilationModel.Stmt.setStorageArrayElement
              $(strTerm f.name)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals index)
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
      | _ => throwErrorAt stx s!"field '{f.name}' is not a storage dynamic array"
  | `(term| require $cond $msg) =>
      `(Compiler.CompilationModel.Stmt.require
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals cond)
          $(strTerm (← expectStringLiteral msg)))
  | `(term| setMemoryArrayElement $name:term $index:term $value:term) => do
      let (arrayName, elemTy) ← requireSupportedMemoryArrayLocal name "setMemoryArrayElement" locals
      unless isSingleWordStaticValueType elemTy do
        throwErrorAt name s!"setMemoryArrayElement currently supports only Array<wordLike> memory locals, got Array {renderValueType elemTy}"
      let indexExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals index
      let valueExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value
      let dataOffsetExpr : Term ←
        `(Compiler.CompilationModel.Expr.localVar $(strTerm (memoryArrayDataOffsetName arrayName)))
      let elementOffsetExpr : Term ←
        `(Compiler.CompilationModel.Expr.add
            $dataOffsetExpr
            (Compiler.CompilationModel.Expr.mul $indexExpr (Compiler.CompilationModel.Expr.literal 32)))
      -- Bounds-checked like `Contracts.setMemoryArrayElement`: an out-of-range index would
      -- write past the array, into memory the next allocation hands out.
      let lengthExpr : Term ←
        `(Compiler.CompilationModel.Expr.localVar $(strTerm (memoryArrayLengthName arrayName)))
      `(Compiler.CompilationModel.Stmt.unsafeBlock
          "write memory-backed word array element"
          [Compiler.CompilationModel.Stmt.require
            (Compiler.CompilationModel.Expr.lt $indexExpr $lengthExpr)
            "Array index out of bounds",
           Compiler.CompilationModel.Stmt.mstore $elementOffsetExpr $valueExpr])
  | `(term| mstore $offset:term $value:term) | `(term| memoryStore($offset, $value)) =>
      `(Compiler.CompilationModel.Stmt.mstore
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals offset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
  | `(term| tstore $offset:term $value:term) =>
      `(Compiler.CompilationModel.Stmt.tstore
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals offset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
  | `(term| copyBytes $data:term $destOffset:term) =>
      match directParamNameWithType? params data, paramDynamicMemberProjection? params data with
      | some (name, .bytes), _ =>
          `(Compiler.CompilationModel.Stmt.calldatacopy
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals destOffset)
              (Compiler.CompilationModel.Expr.param $(strTerm s!"{name}_data_offset"))
              (Compiler.CompilationModel.Expr.param $(strTerm s!"{name}_length")))
      -- `copyBytes s.field dest` for a `Bytes` member of a dynamically encoded struct
      -- parameter: the member's data offset and length are read through the checked
      -- head-word helpers, as `arrayLength s.field` does.
      | _, some (name, .bytes, wordOffset) =>
          `(Compiler.CompilationModel.Stmt.calldatacopy
              $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals destOffset)
              (Compiler.CompilationModel.Expr.paramDynamicMemberDataOffset $(strTerm name) $(natTerm wordOffset))
              (Compiler.CompilationModel.Expr.paramDynamicMemberLength $(strTerm name) $(natTerm wordOffset)))
      | _, _ => throwErrorAt data "copyBytes expects a Bytes parameter or a Bytes member of a struct parameter"
  | `(term| calldatacopy $destOffset:term $sourceOffset:term $size:term) =>
      `(Compiler.CompilationModel.Stmt.calldatacopy
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals destOffset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals sourceOffset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals size))
  | `(term| returndataCopy $destOffset:term $sourceOffset:term $size:term)
    | `(term| returnDataCopy($destOffset, $sourceOffset, $size)) =>
      `(Compiler.CompilationModel.Stmt.returndataCopy
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals destOffset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals sourceOffset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals size))
  | `(term| revertEmpty) =>
      `(Compiler.CompilationModel.Stmt.revertEmpty)
  | `(term| revertReturndata) =>
      `(Compiler.CompilationModel.Stmt.revertReturndata)
  | `(term| returnReturndata) =>
      `(Compiler.CompilationModel.Stmt.returnReturndata)
  | `(term| revertCaughtPayload $ptr:ident $len:ident) =>
      `(Compiler.CompilationModel.Stmt.revertMemory
          (Compiler.CompilationModel.Expr.localVar $(strTerm (toString ptr.getId)))
          (Compiler.CompilationModel.Expr.localVar $(strTerm (toString len.getId))))
  | `(term| revertBytes $name:term) =>
      translateRevertBytesStmt locals name
  | `(term| returnValues $values:term) =>
      let valueExprs ← expectExprList fields constDecls immutableDecls params locals values
        (some (translateDeclaredPureExpr
          fields constDecls immutableDecls externalDecls params locals))
      `(Compiler.CompilationModel.Stmt.returnValues [ $[$valueExprs],* ])
  | `(term| returnArray $name:term) =>
      `(Compiler.CompilationModel.Stmt.returnArray $(strTerm (← expectStringOrIdent name)))
  | `(term| returnBytes $name:term) =>
      `(Compiler.CompilationModel.Stmt.returnBytes $(strTerm (← expectStringOrIdent name)))
  | `(term| returnStorageWords $name:term) =>
      `(Compiler.CompilationModel.Stmt.returnStorageWords $(strTerm (← expectStringOrIdent name)))
  | `(term| returnCodeData $pointer:term) =>
      `(Compiler.CompilationModel.Stmt.returnCodeData
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals pointer))
  | `(term| emit $eventName:term $args:term) =>
      let evName := ← expectStringOrIdent eventName
      let argExprs ← expectEmitExprList fields constDecls immutableDecls params locals args
        (some (translateDeclaredPureExpr
          fields constDecls immutableDecls externalDecls params locals))
      `(Compiler.CompilationModel.Stmt.emit $(strTerm evName) [ $[$argExprs],* ])
  | `(term| rawLog $topics:term $dataOffset:term $dataSize:term) =>
      let topicExprs ← expectExprList fields constDecls immutableDecls params locals topics
        (some (translateDeclaredPureExpr
          fields constDecls immutableDecls externalDecls params locals))
      `(Compiler.CompilationModel.Stmt.rawLog
          [ $[$topicExprs],* ]
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals dataOffset)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals dataSize))
  | `(term| externalCallBind $names:term $fnName:term $args:term) =>
      let resultNames := ← expectStringList names
      let resultNameTerms := resultNames.map strTerm
      let targetFn := ← expectStringOrIdent fnName
      let argExprs ←
        match stripParens args with
        | `(term| [ $[$xs],* ]) =>
            translateLinkedExternalCallArgs fields constDecls immutableDecls params locals xs
        | _ => throwErrorAt args "expected list literal [..]"
      `(Compiler.CompilationModel.Stmt.externalCallBind
          [ $[$resultNameTerms],* ]
          $(strTerm targetFn)
          [ $[$argExprs],* ])
  | `(term| callExternal $name:ident ($[$args:term],*)) =>
      let extName := toString name.getId
      let ext ← match externalDecls.find? (fun ext => ext.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown linked external '{extName}'"
      unless ext.returnTys.isEmpty do
        throwErrorAt stx s!"callExternal '{extName}' returns values; bind it with `let ... ← ...`"
      validateLinkedExternalCallArgs fields constDecls immutableDecls externalDecls params locals
        extName ext.params args
      let argExprs ← translateLinkedExternalCallArgs fields constDecls immutableDecls params locals args
        (some ext.params) (some (translateDeclaredPureExpr
          fields constDecls immutableDecls externalDecls params locals))
      `(Compiler.CompilationModel.Stmt.externalCallBind [] $(strTerm extName) [ $[$argExprs],* ])
  | `(term| setStructMember $field:term $key:term $member:term $value:term) =>
      let fieldName := ← expectStringOrIdent field
      let memberName := ← expectStringOrIdent member
      let _ ← lookupStructMemberDecl fields fieldName memberName false
      `(Compiler.CompilationModel.Stmt.setStructMember
          $(strTerm fieldName)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals
              (← checkMappingKeyTerm key))
          $(strTerm memberName)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
  | `(term| setStructMember2 $field:term $key1:term $key2:term $member:term $value:term) =>
      let fieldName := ← expectStringOrIdent field
      let memberName := ← expectStringOrIdent member
      let _ ← lookupStructMemberDecl fields fieldName memberName true
      `(Compiler.CompilationModel.Stmt.setStructMember2
          $(strTerm fieldName)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals
              (← checkMappingKeyTerm key1))
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals
              (← checkMappingKeyTerm key2))
          $(strTerm memberName)
          $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value))
  | _ =>
      -- void typed interface call in statement position
      -- (`translateVoidTypedInterfaceCallStmt`).
      match ← resolveTypedInterfaceCall? fields constDecls immutableDecls externalDecls params locals stx with
      | some (ext, target, argTerms, none, selector) =>
          translateVoidTypedInterfaceCallStmt fields constDecls immutableDecls externalDecls
            params locals ext target argTerms selector
      | some (_, _, _, some retTy, _) =>
          throwErrorAt stx
            s!"interface call returns {renderValueType retTy}; bind it with `let ... ← ...`"
      | none =>
      match ← resolveLocalFunctionApp? fields constDecls immutableDecls externalDecls functions params locals stx with
      | some (fn, argTerms) =>
          ensureCallableAsInternalHelper stx fn
          if fn.returnTy != .unit then
            throwErrorAt stx
              s!"helper call '{fn.name}' returns {renderValueType fn.returnTy}; use `let ... ← {fn.name} ...` or tuple destructuring"
          let argExprs ← translateInternalHelperCallArgs
            fields constDecls immutableDecls params locals fn argTerms
            (some (translateDeclaredPureExpr
              fields constDecls immutableDecls externalDecls params locals))
          `(Compiler.CompilationModel.Stmt.internalCall
              $(strTerm (internalHelperSpecNameFor fn))
              [ $[$argExprs],* ])
      | none =>
          throwErrorAt stx "unsupported statement in do block"

/-- `let x := if c then a else b`, `let mut x := ...` and `x := ...` whose branches can revert
(`revertingIteParts?`) lower to `Stmt.ite` assigning `x`, so only the taken branch runs, as
in the EDSL. The branch-free `Expr.ite` select would evaluate (and revert in) both. -/
private def translateRevertingIteDoElem?
    (fields : Array StorageFieldDecl) (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl) (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl) (locals : Array TypedLocal) (mutableLocals : Array String)
    (elem : TSyntax `doElem) :
    CommandElabM (Option (Array Term × Array TypedLocal × Array String)) := do
  let (name, rhs, binder?) ← match elem with
    | `(doElem| let mut $name:ident := $rhs:term) => pure (name, rhs, some true)
    | `(doElem| let $name:ident := $rhs:term) => pure (name, rhs, some false)
    | `(doElem| $name:ident := $rhs:term) => pure (name, rhs, none)
    | _ => return none
  let some (cond, thenVal, elseVal) := revertingIteParts? rhs | return none
  let varName := toString name.getId
  let translate (term : Term) : CommandElabM Term :=
    translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals term
  let ty ← match binder?, locals.find? (·.name == varName) with
    | some _, some _ => throwErrorAt name s!"duplicate local variable '{varName}'"
    | some _, none =>
        inferPureExprType fields constDecls immutableDecls externalDecls params locals rhs
    | none, some localInfo => do
        unless mutableLocals.contains varName do
          throwErrorAt name
            s!"cannot assign immutable variable '{varName}'; declare it with 'let mut'"
        pure localInfo.ty
    | none, none => throwErrorAt name s!"cannot assign unknown variable '{varName}'"
  let assign (branch : Term) : CommandElabM Term := do
    let value ← normalizeTranslatedExprForType ty branch (← translate branch)
    `(Compiler.CompilationModel.Stmt.assignVar $(strTerm varName) $value)
  let select ← `(Compiler.CompilationModel.Stmt.ite $(← translate cond)
    [$(← assign thenVal)] [$(← assign elseVal)])
  match binder? with
  | none => pure (some (#[select], locals, mutableLocals))
  | some isMut =>
      let decl ← `(Compiler.CompilationModel.Stmt.letVar $(strTerm varName)
        (Compiler.CompilationModel.Expr.literal 0))
      let mutableLocals := if isMut then mutableLocals.push varName else mutableLocals
      pure (some (#[decl, select], locals.push (mkTypedLocal varName ty none), mutableLocals))

mutual
private partial def translateDoElems
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (errorDecls : Array ErrorDecl)
    (functions : Array FunctionDecl)
    (returnTy : ValueType)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (mutableLocals : Array String)
    (elems : Array (TSyntax `doElem)) : CommandElabM (Array Term × Array TypedLocal × Array String) := do
  let mut branchLocals := locals
  let mut branchMutableLocals := mutableLocals
  let mut stmts : Array Term := #[]
  for elem in elems do
    let (newStmts, newLocals, newMutableLocals) ←
      translateDoElem fields constDecls immutableDecls externalDecls errorDecls functions returnTy params branchLocals branchMutableLocals elem
    stmts := stmts ++ newStmts
    branchLocals := newLocals
    branchMutableLocals := newMutableLocals
  pure (stmts, branchLocals, branchMutableLocals)

private partial def translateDoSeqToStmtTerms
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (errorDecls : Array ErrorDecl)
    (functions : Array FunctionDecl)
    (returnTy : ValueType)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (mutableLocals : Array String)
    (doSeq : DoSeq) : CommandElabM (Array Term) := do
  match doSeq with
  | `(doSeq| $[$elems:doElem]*) =>
      pure (← (translateDoElems fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals elems)).1
  | _ => throwErrorAt doSeq "unsupported branch body; expected do-sequence"

private partial def translateDoElem
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (errorDecls : Array ErrorDecl)
    (functions : Array FunctionDecl)
    (returnTy : ValueType)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (mutableLocals : Array String)
    (elem : TSyntax `doElem) : CommandElabM (Array Term × Array TypedLocal × Array String) := do
  let localNames := typedLocalNames locals
  let tupleCase? ← do
    let stx := elem.raw
    if stx.getKind == `Lean.Parser.Term.doLet then
      let decl := stx[3]
      let patDecl := decl[0]
      match tupleBinderNames? patDecl[0] with
      | some names =>
          ensureFreshLocalNames localNames names stx
          let rhs : Term := ⟨patDecl[4]⟩
          let rhs := stripParens rhs
          match rhs with
          | `(term| $id:ident) =>
              match (← tupleParamElemExprs? params (toString id.getId)) with
              | some valueExprs =>
                  if names.size != valueExprs.size then
                    throwErrorAt patDecl s!"tuple destructuring binds {names.size} names, but the source provides {valueExprs.size} values"
                  let boundPairs := (names.zip valueExprs).filterMap fun (name?, valueExpr) =>
                    name?.map (fun name => (name, valueExpr))
                  let stmts ← boundPairs.mapM fun (name, valueExpr) =>
                    `(Compiler.CompilationModel.Stmt.letVar $(strTerm name) $valueExpr)
                  let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                  match valueTys with
                  | some tys =>
                      let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                      pure (some (stmts, locals ++ typedPairs, mutableLocals))
                  | none => throwErrorAt rhs "unable to infer tuple local types"
              | none =>
                  match (← tupleInternalCallAssignStmt? fields constDecls immutableDecls externalDecls functions params locals rhs names) with
                  | some stmt =>
                      let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                      match valueTys with
                      | some tys =>
                          let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                          pure (some (#[(stmt)], locals ++ typedPairs, mutableLocals))
                      | none =>
                          match ← resolveQualifiedFunctionApp? fields constDecls immutableDecls externalDecls params locals rhs with
                          | some (qualifiedName, _) =>
                              let typedPairs ← qualifiedTupleBindTypedLocals patDecl qualifiedName names
                              pure (some (#[(stmt)], locals ++ typedPairs, mutableLocals))
                          | none => throwErrorAt rhs "unable to infer tuple local types"
                  | none =>
                      match (← tryExternalCallBindStmt? fields constDecls immutableDecls externalDecls params locals rhs names) with
                      | some (stmts, typedPairs) =>
                          pure (some (stmts, locals ++ typedPairs, mutableLocals))
                      | none => throwErrorAt rhs "tuple destructuring currently requires a tuple literal, tuple-typed parameter, structMembers/structMembers2 source, internal helper call, or tryExternalCall"
          | _ =>
              match (← arrayElementTupleDestructureStmts? fields constDecls immutableDecls params locals mutableLocals rhs names
                (some (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals))) with
              | some (stmts, syntheticLocal) =>
                  let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                  match valueTys with
                  | some tys =>
                      let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                      pure (some (stmts, locals.push syntheticLocal ++ typedPairs, mutableLocals))
                  | none => throwErrorAt rhs "unable to infer tuple local types"
              | none =>
                  match (← tupleLiteralOrStructValueExprs? fields constDecls immutableDecls params locals rhs
                    (some (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals))) with
                  | some valueExprs =>
                      if names.size != valueExprs.size then
                        throwErrorAt patDecl s!"tuple destructuring binds {names.size} names, but the source provides {valueExprs.size} values"
                      let boundPairs := (names.zip valueExprs).filterMap fun (name?, valueExpr) =>
                        name?.map (fun name => (name, valueExpr))
                      let stmts ← boundPairs.mapM fun (name, valueExpr) =>
                        `(Compiler.CompilationModel.Stmt.letVar $(strTerm name) $valueExpr)
                      let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                      match valueTys with
                      | some tys =>
                          let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                          pure (some (stmts, locals ++ typedPairs, mutableLocals))
                      | none => throwErrorAt rhs "unable to infer tuple local types"
                  | none =>
                      match (← tupleInternalCallAssignStmt? fields constDecls immutableDecls externalDecls functions params locals rhs names) with
                      | some stmt =>
                          let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                          match valueTys with
                          | some tys =>
                              let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                              pure (some (#[(stmt)], locals ++ typedPairs, mutableLocals))
                          | none =>
                              match ← resolveQualifiedFunctionApp? fields constDecls immutableDecls externalDecls params locals rhs with
                              | some (qualifiedName, _) =>
                                  let typedPairs ← qualifiedTupleBindTypedLocals patDecl qualifiedName names
                                  pure (some (#[(stmt)], locals ++ typedPairs, mutableLocals))
                              | none => throwErrorAt rhs "unable to infer tuple local types"
                      | none =>
                          match (← tryExternalCallBindStmt? fields constDecls immutableDecls externalDecls params locals rhs names) with
                          | some (stmts, typedPairs) =>
                              pure (some (stmts, locals ++ typedPairs, mutableLocals))
                          | none =>
                              let valueExprs ← tupleValueExprs fields constDecls immutableDecls params locals rhs
                              if names.size != valueExprs.size then
                                throwErrorAt patDecl s!"tuple destructuring binds {names.size} names, but the source provides {valueExprs.size} values"
                              let boundPairs := (names.zip valueExprs).filterMap fun (name?, valueExpr) =>
                                name?.map (fun name => (name, valueExpr))
                              let stmts ← boundPairs.mapM fun (name, valueExpr) =>
                                `(Compiler.CompilationModel.Stmt.letVar $(strTerm name) $valueExpr)
                              let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                              match valueTys with
                              | some tys =>
                                  let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                                  pure (some (stmts, locals ++ typedPairs, mutableLocals))
                              | none => throwErrorAt rhs "unable to infer tuple local types"
      | none => pure none
    else if stx.getKind == `Lean.Parser.Term.doLetArrow then
      let patDecl := stx[3]
      match tupleBinderNames? patDecl[0] with
      | some names =>
          ensureFreshLocalNames localNames names stx
          let rhs : Term := ⟨patDecl[3][0]⟩
          -- Typed interface calls have qualified syntax (`oracle.bounds`), so
          -- recognize their external ABI bind before the generic qualified
          -- helper path below.
          match (← tupleAbiFrameCallBindStmts? fields constDecls immutableDecls externalDecls params locals rhs names) with
          | some (stmts, typedLocals) =>
              pure (some (stmts, locals ++ typedLocals, mutableLocals))
          | none =>
          match (← tupleExternalCallBindStmt? fields constDecls immutableDecls externalDecls params locals rhs names) with
          | some stmt =>
              pure (some (#[(stmt.1)], locals ++ stmt.2, mutableLocals))
          | none =>
              match (← tupleInternalCallAssignStmt? fields constDecls immutableDecls externalDecls functions params locals rhs names) with
              | some stmt =>
                  let valueTys ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls functions params locals rhs
                  match valueTys with
                  | some tys =>
                      let typedPairs := (names.zip tys).filterMap fun (name?, ty) => name?.map (fun name => mkTypedLocal name ty)
                      pure (some (#[(stmt)], locals ++ typedPairs, mutableLocals))
                  | none =>
                      match ← resolveQualifiedFunctionApp? fields constDecls immutableDecls externalDecls params locals rhs with
                      | some (qualifiedName, _) =>
                          let typedPairs ← qualifiedTupleBindTypedLocals patDecl qualifiedName names
                          pure (some (#[(stmt)], locals ++ typedPairs, mutableLocals))
                      | none => throwErrorAt rhs "unable to infer tuple local types"
              | none =>
                  match (← tryExternalCallBindStmt? fields constDecls immutableDecls externalDecls params locals rhs names) with
                  | some (stmts, typedPairs) =>
                      pure (some (stmts, locals ++ typedPairs, mutableLocals))
                  | none => throwErrorAt rhs "tuple bind sources must be internal helper calls, callExternal, or tryExternalCall"
      | none => pure none
    else
      pure none
  match tupleCase? with
  | some result => pure result
  | none =>
      if let some desugared ← SSADesugar.desugarDiscardDoElem? "discard" "discard" params localNames mutableLocals elem then
        translateDoElem fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals desugared
      else if let some (name, elemTy, untyped) ← typedAllocArrayDoElem? elem then
        let (stmts, locals, mutableLocals) ← translateDoElem fields constDecls immutableDecls
          externalDecls errorDecls functions returnTy params locals mutableLocals untyped
        pure (stmts, retypeMemoryArrayLocal locals (toString name.getId) elemTy, mutableLocals)
      else if let some desugared ← SSADesugar.desugarTypedDoElem? elem then
        translateDoElem fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals desugared
      else if let some desugared ← SSADesugar.desugarOneArmedIfDoElem? elem then
        translateDoElem fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals desugared
      else if let some lowered ← translateRevertingIteDoElem? fields constDecls immutableDecls
          externalDecls params locals mutableLocals elem then
        pure lowered
      else match elem with
      | `(doElem| let mut $name:ident := $rhs:term) =>
          let varName := toString name.getId
          if localNames.contains varName then
            throwErrorAt name s!"duplicate local variable '{varName}'"
          let rhsExpr ← match stripParens rhs with
            | `(term| callExternal $_ ($[$_],*)) =>
                translateBindSource fields constDecls immutableDecls externalDecls functions params locals rhs
            | _ => translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals rhs
          let ty ← inferPureExprType fields constDecls immutableDecls externalDecls params locals rhs
          let interfaceName? ← interfaceNameOfTerm? params locals rhs
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.letVar $(strTerm varName) $rhsExpr))],
              locals.push (mkTypedLocal varName ty interfaceName?),
              mutableLocals.push varName)
      | `(doElem| let mut $name:ident ← $rhs:term) =>
          let varName := toString name.getId
          if localNames.contains varName then
            throwErrorAt name s!"duplicate local variable '{varName}'"
          let (stmts, newLocals, _) ←
            translateDoElem fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals
              (← `(doElem| let $name:ident ← $rhs:term))
          pure (stmts, newLocals, mutableLocals.push varName)
      | `(doElem| let $name:ident := $rhs:term) =>
          let varName := toString name.getId
          if localNames.contains varName then
            throwErrorAt name s!"duplicate local variable '{varName}'"
          match arrayElementAliasSource? params rhs with
          | some (paramName, index, elemTy) =>
              if syntaxContainsCallExternal index then
                throwErrorAt index
                  "arrayElement alias index cannot contain callExternal because the alias re-evaluates its index at each projection; bind the external result first"
              requireWordLikeType index "arrayElement alias index"
                (← inferPureExprType fields constDecls immutableDecls externalDecls params locals index)
              pure
                (#[],
                  locals.push
                    { name := varName
                      ty := elemTy
                      source := .arrayElement paramName index elemTy },
                  mutableLocals)
          | none =>
              let rhsExpr ← match stripParens rhs with
                | `(term| callExternal $_ ($[$_],*)) =>
                    translateBindSource fields constDecls immutableDecls externalDecls functions params locals rhs
                | _ => translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals rhs
              let ty ← inferPureExprType fields constDecls immutableDecls externalDecls params locals rhs
              let interfaceName? ← interfaceNameOfTerm? params locals rhs
              pure
                (#[(← `(Compiler.CompilationModel.Stmt.letVar $(strTerm varName) $rhsExpr))],
                  locals.push (mkTypedLocal varName ty interfaceName?),
                  mutableLocals)
      | `(doElem| let $name:ident ← $rhs:term) =>
          let varName := toString name.getId
          if localNames.contains varName then
            throwErrorAt name s!"duplicate local variable '{varName}'"
          match stripParens rhs with
          | `(term| callExternal $externalName:ident ($[$args:term],*)) =>
              let extName := toString externalName.getId
              let ext ← match externalDecls.find? (fun ext => ext.name == extName) with
                | some ext => pure ext
                | none => throwErrorAt externalName s!"unknown linked external '{extName}'"
              match ext.returnTys.toList with
              | [retTy] =>
                  unless isSingleWordStaticValueType retTy do
                    throwErrorAt rhs s!"callExternal '{extName}' return type cannot be bound to one source variable; bind composite results explicitly"
                  validateLinkedExternalCallArgs fields constDecls immutableDecls externalDecls params locals
                    extName ext.params args
                  let argExprs ← translateLinkedExternalCallArgs fields constDecls immutableDecls params locals args
                    (some ext.params) (some (translateDeclaredPureExpr
                      fields constDecls immutableDecls externalDecls params locals))
                  let flatNames ← flattenExternalResultNames varName retTy
                  if flatNames.length != 1 then
                    throwErrorAt rhs s!"callExternal '{extName}' return type expands to {flatNames.length} values and cannot be bound to one source variable"
                  let resultTerms := flatNames.toArray.map strTerm
                  let bindStmt ← `(Compiler.CompilationModel.Stmt.externalCallBind
                    [ $[$resultTerms],* ] $(strTerm extName) [ $[$argExprs],* ])
                  let normalization? ← normalizeBoundValueStmt? retTy rhs varName
                  let stmts := match normalization? with
                    | some normalization => #[bindStmt, normalization]
                    | none => #[bindStmt]
                  pure
                    (stmts,
                      locals.push { name := varName, ty := retTy, source := LocalSource.value },
                      mutableLocals)
              | [] => throwErrorAt rhs s!"callExternal '{extName}' returns Unit; invoke it as a statement"
              | _ => throwErrorAt rhs s!"callExternal '{extName}' returns multiple values; use externalCallBind with explicit result names"
          | `(term| callResult $_extName:term $_args:term) =>
              match (← callResultBindStmt? fields constDecls immutableDecls externalDecls params locals rhs varName) with
              | some (stmts, resultLocal) => pure (stmts, locals.push resultLocal, mutableLocals)
              | none => throwErrorAt rhs "invalid callResult bind"
          | `(term| ecmCall $moduleFactory:term $args:term) =>
              let argExprs ← expectEcmExprList fields constDecls immutableDecls params locals args
                (some (translateDeclaredPureExpr
                  fields constDecls immutableDecls externalDecls params locals))
              let moduleTerm ← `(term| (($moduleFactory) $(strTerm varName)))
              validateSingleResultEcmModuleTerm moduleTerm varName
              pure
                (#[(← `(Compiler.CompilationModel.Stmt.ecm
                        $moduleTerm
                        [ $[$argExprs],* ]))],
                  locals.push (mkTypedLocal varName .uint256),
                  mutableLocals)
          | `(term| ecrecover $hash:term $v:term $r:term $s:term) =>
              let hashExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals hash
              let vExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals v
              let rExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals r
              let sExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals s
              pure
                (#[(← `(Compiler.CompilationModel.Stmt.ecm
                        (Compiler.Modules.Precompiles.ecrecoverModule $(strTerm varName))
                        [$hashExpr, $vExpr, $rExpr, $sExpr]))],
                  locals.push (mkTypedLocal varName .address),
                  mutableLocals)
          | `(term| tryExternalCall $extName:term $args:term) =>
              -- Zero-return tryExternalCall: `let success ← tryExternalCall "fn" [args]`
              -- produces Stmt.tryExternalCallBind successVar [] externalName args
              let targetFn := ← expectStringOrIdent extName
              let ext ←
                match externalDecls.find? (fun ext => ext.name == targetFn) with
                | some ext => pure ext
                | none => throwErrorAt rhs s!"unknown external function '{targetFn}'"
              let argTerms ← match stripParens args with
                | `(term| [ $[$xs],* ]) => pure xs
                | _ => throwErrorAt args "expected list literal [..]"
              validateLinkedExternalCallArgs fields constDecls immutableDecls externalDecls params locals
                targetFn ext.params argTerms
              let argExprs ← translateLinkedExternalCallArgs
                fields constDecls immutableDecls params locals argTerms (some ext.params)
                (some (translateDeclaredPureExpr
                  fields constDecls immutableDecls externalDecls params locals))
              let bindStmt ← `(Compiler.CompilationModel.Stmt.tryExternalCallBind
                  $(strTerm varName)
                  []
                  $(strTerm targetFn)
                  [ $[$argExprs],* ])
              let successNormalization ← normalizeBoundValueStmt? .bool rhs varName
              pure
                (#[bindStmt] ++ successNormalization.toArray,
                  locals.push (mkTypedLocal varName .bool),
                  mutableLocals)
          | `(term| allocArray $len:term) =>
              requireWordLikeType len "allocArray length"
                (← inferPureExprType fields constDecls immutableDecls externalDecls params locals len)
              let lenExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals len
              let lengthName := memoryArrayLengthName varName
              let dataOffsetName := memoryArrayDataOffsetName varName
              let lengthLocal : Term ← `(Compiler.CompilationModel.Expr.localVar $(strTerm lengthName))
              let dataOffsetLocal : Term ← `(Compiler.CompilationModel.Expr.localVar $(strTerm dataOffsetName))
              let dataOffsetExpr : Term ←
                `(Compiler.CompilationModel.Expr.add
                    (Compiler.CompilationModel.Expr.mload (Compiler.CompilationModel.Expr.literal 64))
                    (Compiler.CompilationModel.Expr.literal 32))
              let arrayHeadExpr : Term ←
                `(Compiler.CompilationModel.Expr.sub $dataOffsetLocal (Compiler.CompilationModel.Expr.literal 32))
              let freePtrExpr : Term ←
                `(Compiler.CompilationModel.Expr.add
                    $dataOffsetLocal
                    (Compiler.CompilationModel.Expr.mul $lengthLocal (Compiler.CompilationModel.Expr.literal 32)))
              pure
                (#[
                    (← `(Compiler.CompilationModel.Stmt.letVar $(strTerm lengthName) $lenExpr)),
                    (← `(Compiler.CompilationModel.Stmt.letVar $(strTerm dataOffsetName) $dataOffsetExpr)),
                    (← `(Compiler.CompilationModel.Stmt.unsafeBlock
                          "allocate memory-backed uint256 array"
                          [Compiler.CompilationModel.Stmt.mstore $arrayHeadExpr $lengthLocal,
                           -- Zero the elements, as `allocArray` is `len` zero words in the
                           -- EDSL: copying from past the end of calldata reads zeros
                           -- (Solidity's `new T[](n)` does the same).
                           Compiler.CompilationModel.Stmt.calldatacopy
                            $dataOffsetLocal
                            Compiler.CompilationModel.Expr.calldatasize
                            (Compiler.CompilationModel.Expr.mul
                              $lengthLocal (Compiler.CompilationModel.Expr.literal 32)),
                           Compiler.CompilationModel.Stmt.mstore
                            (Compiler.CompilationModel.Expr.literal 64)
                            $freePtrExpr]))
                  ],
                  locals.push
                    { name := varName
                      ty := .array .uint256
                      source := .memoryArray },
                  mutableLocals)
          | _ =>
              let compositeHelper? ← do
                match ← resolveLocalFunctionApp? fields constDecls immutableDecls externalDecls functions params locals rhs with
                | some (fn, argTerms) =>
                    let leaves := staticLeafBindings varName fn.returnTy
                    match fn.returnTy with
                    -- (Tuples are destructured instead: `let (a, b) ← helper …`.)
                    | .fixedArray .. | .struct .. =>
                        if leaves.length > 1 && some leaves.length == staticAbiWordCount? fn.returnTy then
                          pure (some (fn, argTerms, leaves))
                        else pure none
                    | _ => pure none
                | none => pure none
              match compositeHelper? with
              | some (fn, argTerms, leaves) =>
                  -- A helper returning a static composite returns one Yul value per ABI
                  -- word; bind each to a leaf, as for a composite typed-interface result.
                  ensureCallableAsInternalHelper rhs fn
                  let argExprs ← translateInternalHelperCallArgs
                    fields constDecls immutableDecls params locals fn argTerms
                    (some (translateDeclaredPureExpr
                      fields constDecls immutableDecls externalDecls params locals))
                  let leafTerms := leaves.toArray.map (fun (leaf, _) => strTerm leaf)
                  let leafLocals := leaves.toArray.map (fun (leaf, leafTy) => mkTypedLocal leaf leafTy)
                  return (#[(← `(Compiler.CompilationModel.Stmt.internalCallAssign
                            [ $[$leafTerms],* ]
                            $(strTerm (internalHelperSpecNameFor fn))
                            [ $[$argExprs],* ]))],
                      (locals ++ leafLocals).push
                        { name := varName, ty := fn.returnTy, source := .compositeLeaves },
                      mutableLocals)
              | none =>
              match ← localInternalArrayReturnBind? fields constDecls immutableDecls externalDecls functions params locals rhs with
              | some (fn, argTerms, elemTy) =>
                  let argExprs ← translateInternalHelperCallArgs
                    fields constDecls immutableDecls params locals fn argTerms
                    (some (translateDeclaredPureExpr
                      fields constDecls immutableDecls externalDecls params locals))
                  let resultNameTerms := #[
                    strTerm (memoryArrayDataOffsetName varName),
                    strTerm (memoryArrayLengthName varName)
                  ]
                  pure
                    (#[(← `(Compiler.CompilationModel.Stmt.internalCallAssign
                            [ $[$resultNameTerms],* ]
                            $(strTerm (internalHelperSpecNameFor fn))
                            [ $[$argExprs],* ]))],
                      locals.push
                        { name := varName
                          ty := .array elemTy
                          source := .memoryArray },
                      mutableLocals)
              | none =>
                  let safeBind? ← translateSafeRequireBind fields constDecls immutableDecls externalDecls params locals varName rhs
                  match safeBind? with
                  | some safeStmts =>
                      let safeTy ← inferBindSourceType
                        fields constDecls immutableDecls externalDecls functions params locals rhs
                      pure (safeStmts, locals.push (mkTypedLocal varName safeTy), mutableLocals)
                  | none =>
                      match (← translateERC20BindStmt? fields constDecls immutableDecls externalDecls functions params locals varName rhs) with
                      | some stmt =>
                          pure (#[(stmt)], locals.push (mkTypedLocal varName .uint256), mutableLocals)
                      | none =>
                          match ← resolveTypedInterfaceCall? fields constDecls immutableDecls externalDecls params locals rhs with
                          | some (ext, target, argTerms, some retTy, selector) =>
                              let targetExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals target
                              if isAbiFrameTypedInterface ext.params ext.returnTys then
                                if isBoolBytesReturn ext.returnTys then
                                  throwErrorAt rhs s!"typed interface call '{ext.name}' returns (Bool, Bytes); bind it with tuple destructuring `let (ok, data) ← ...`"
                                let leaves := staticLeafBindings varName retTy
                                unless some leaves.length == staticAbiWordCount? retTy do
                                  throwErrorAt rhs s!"typed interface call '{ext.name}' returns {renderValueType retTy}, which has no static ABI word layout"
                                let (shapes, words) ← translateAbiFrameCallArgs fields constDecls immutableDecls
                                  externalDecls params locals ext.params argTerms
                                let leafTerms := leaves.toArray.map (fun (leaf, _) => strTerm leaf)
                                let checkTerms ← leaves.toArray.mapM (fun (_, leafTy) => returnWordCheckTerm leafTy)
                                let ret ← `(Compiler.Modules.Calls.AbiCallReturnShape.words [ $[$leafTerms],* ])
                                let stmts := #[← abiFrameCallStmt ext selector targetExpr shapes words ret checkTerms]
                                if leaves.length > 1 then
                                  let leafLocals := leaves.toArray.map (fun (leaf, leafTy) => mkTypedLocal leaf leafTy)
                                  return (stmts,
                                    (locals ++ leafLocals).push
                                      { name := varName, ty := retTy, source := .compositeLeaves },
                                    mutableLocals)
                                return (stmts, locals.push (mkTypedLocal varName retTy), mutableLocals)
                              -- One expression per ABI word (a static tuple argument contributes one per component).
                              let argExprs ← translateLinkedExternalCallArgs fields constDecls immutableDecls params locals argTerms
                                (translateExpr? := some (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals))
                              let leaves := staticLeafBindings varName retTy
                              if !ext.isView && leaves.length > 1 then
                                -- A static composite return (tuple/struct/fixed array) is
                                -- ABI-decoded word by word into its leaves; `withReturnModule`
                                -- would keep only the first word.
                                unless some leaves.length == staticAbiWordCount? retTy do
                                  throwErrorAt rhs s!"typed interface call '{ext.name}' returns {renderValueType retTy}, which has no static ABI word layout"
                                let leafTerms := leaves.toArray.map (fun (leaf, _) => strTerm leaf)
                                let checkTerms ← leaves.toArray.mapM (fun (_, leafTy) => returnWordCheckTerm leafTy)
                                let stmt ← `(Compiler.CompilationModel.Stmt.ecm
                                    (Compiler.Modules.Calls.withReturnsModule
                                      [ $[$leafTerms],* ]
                                      $(natTerm selector)
                                      $(natTerm argExprs.size)
                                      false
                                      [ $[$checkTerms],* ])
                                    [ $targetExpr, $[$argExprs],* ])
                                let leafLocals := leaves.toArray.map (fun (leaf, leafTy) => mkTypedLocal leaf leafTy)
                                return (#[stmt],
                                  (locals ++ leafLocals).push
                                    { name := varName, ty := retTy, source := .compositeLeaves },
                                  mutableLocals)
                              let checkTerm ← returnWordCheckTerm retTy
                              let stmt ←
                                if ext.isView then
                                  match staticAbiWordCount? retTy with
                                  | some 1 =>
                                      `(Compiler.CompilationModel.Stmt.ecm
                                          (Compiler.Modules.Oracle.typedReadWordSummaryModule
                                            $(strTerm varName)
                                            $(strTerm ext.name)
                                            $(natTerm selector)
                                            $(natTerm argExprs.size)
                                            $checkTerm)
                                          [ $targetExpr, $[$argExprs],* ])
                                  | some n =>
                                      throwErrorAt rhs
                                        s!"typed interface view call '{ext.name}' can use the oracle summary only for one static ABI word; return has {n} static ABI words ({renderValueType retTy}). ABI-frame typed-interface view returns are not implemented yet (#1982)."
                                  | none =>
                                      throwErrorAt rhs
                                        s!"typed interface view call '{ext.name}' can use the oracle summary only for one static ABI word; return has no static ABI word layout ({renderValueType retTy}). ABI-frame typed-interface view returns are not implemented yet (#1982)."
                                else
                                  `(Compiler.CompilationModel.Stmt.ecm
                                      (Compiler.Modules.Calls.withReturnModule
                                        $(strTerm varName)
                                        $(natTerm selector)
                                        $(natTerm argExprs.size)
                                        false
                                        $checkTerm)
                                      [ $targetExpr, $[$argExprs],* ])
                              pure
                                (#[stmt],
                                  locals.push (mkTypedLocal varName retTy),
                                  mutableLocals)
                          | some (_, _, _, none, _) =>
                              -- void interface method bound with `let ... ←`: not allowed
                              throwErrorAt rhs s!"interface call '{varName}' binds a void method; call it as a statement, not `let ... ←`"
                          | none =>
                              let rhsExpr ← translateBindSource fields constDecls immutableDecls externalDecls functions params locals rhs
                              let ty ← inferBindSourceType fields constDecls immutableDecls externalDecls functions params locals rhs
                              pure
                                (#[(← `(Compiler.CompilationModel.Stmt.letVar $(strTerm varName) $rhsExpr))],
                                  locals.push (mkTypedLocal varName ty),
                                  mutableLocals)
      | `(doElem| $name:ident := $rhs:term) =>
          let varName := toString name.getId
          if !localNames.contains varName then
            throwErrorAt name s!"cannot assign unknown variable '{varName}'"
          if !mutableLocals.contains varName then
            throwErrorAt name s!"cannot assign immutable variable '{varName}'; declare it with 'let mut'"
          let some localInfo := locals.find? (fun entry => entry.name == varName)
            | throwErrorAt name s!"cannot resolve type of mutable variable '{varName}'"
          let rawRhsExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals rhs
          let rhsExpr ← normalizeTranslatedExprForType localInfo.ty rhs rawRhsExpr
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.assignVar $(strTerm varName) $rhsExpr))],
              locals,
              mutableLocals)
      | `(doElem| $name:ident ← $rhs:term) =>
          let varName := toString name.getId
          if !localNames.contains varName then
            throwErrorAt name s!"cannot assign unknown variable '{varName}'"
          if !mutableLocals.contains varName then
            throwErrorAt name s!"cannot assign immutable variable '{varName}'; declare it with 'let mut'"
          let some localInfo := locals.find? (fun entry => entry.name == varName)
            | throwErrorAt name s!"cannot resolve type of mutable variable '{varName}'"
          let rawRhsExpr ← translateBindSource fields constDecls immutableDecls externalDecls functions params locals rhs
          let rhsExpr ← normalizeTranslatedExprForType localInfo.ty rhs rawRhsExpr
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.assignVar $(strTerm varName) $rhsExpr))],
              locals,
              mutableLocals)
      | `(doElem| return ()) | `(doElem| return) =>
          -- Early exit from a `Unit` function: the same `Stmt.stop` that ends its body
          -- (EVM `stop()` externally, `leave` in an internal helper), not an empty tuple.
          if returnTy != .unit then
            throwErrorAt elem "`return ()` is only allowed in a function returning Unit"
          pure (#[(← `(Compiler.CompilationModel.Stmt.stop))], locals, mutableLocals)
      | `(doElem| return $value:term) =>
          match (← arrayElementTupleReturnStmts? fields constDecls immutableDecls params locals mutableLocals value
            (some (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals))) with
          | some (stmts, syntheticLocal) =>
              pure (stmts, locals.push syntheticLocal, mutableLocals)
          | none =>
              match (← tupleReturnValueExprs? fields constDecls immutableDecls params locals value
                (some (translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals))) with
              | some valueExprs =>
                  pure (#[(← `(Compiler.CompilationModel.Stmt.returnValues [ $[$valueExprs],* ]))], locals, mutableLocals)
              | none =>
                  let valueExpr ←
                    match returnTy with
                    | .bytesN bytes =>
                        match stripParens value with
                        | `(term| $n:num) =>
                            let literal ← natFromSyntax n
                            let normalized := (literal % 2 ^ (8 * bytes)) * 2 ^ (8 * (32 - bytes))
                            `(Compiler.CompilationModel.Expr.literal $(natTerm normalized))
                        | _ =>
                            translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value
                    | _ =>
                        translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals value
                  pure (#[(← `(Compiler.CompilationModel.Stmt.return $valueExpr))], locals, mutableLocals)
      | `(doElem| pure ()) =>
          pure (#[], locals, mutableLocals)
      | `(doElem| if $cond:term then $thenBranch:doSeq else $elseBranch:doSeq) =>
          let condExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals cond
          let thenStmts ← translateDoSeqToStmtTerms fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals thenBranch
          let elseStmts ← translateDoSeqToStmtTerms fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals elseBranch
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.ite
              $condExpr
              [ $[$thenStmts],* ]
              [ $[$elseStmts],* ]))],
              locals,
              mutableLocals)
      | `(doElem| if $cond:term then $thenBranch:doSeq) =>
          translateDoElem fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals
            (← `(doElem| if $cond:term then $thenBranch:doSeq else pure ()))
      | `(doElem| tryCatch $attempt:term $handler:term) => do
          let trySuccessName :=
            freshSyntheticLocalName "verity_try_success" params locals mutableLocals
          let (payloadName?, catchElems) ← parseTryCatchHandler handler
          validateTryCatchHandlerDoesNotUsePayload handler payloadName? catchElems
          let attemptExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals attempt
          let scopeLocals := locals.push (mkTypedLocal trySuccessName .uint256)
          let catchTranslation ←
            translateDoElems fields constDecls immutableDecls externalDecls errorDecls functions returnTy params scopeLocals mutableLocals catchElems
          let catchStmts := catchTranslation.1
          pure
            (#[
              (← `(Compiler.CompilationModel.Stmt.letVar $(strTerm trySuccessName) $attemptExpr)),
              (← `(Compiler.CompilationModel.Stmt.ite
                    (Compiler.CompilationModel.Expr.eq
                      (Compiler.CompilationModel.Expr.localVar $(strTerm trySuccessName))
                      (Compiler.CompilationModel.Expr.literal 0))
                    [ $[$catchStmts],* ]
                    []))
            ],
            scopeLocals,
            mutableLocals)
      | `(doElem| tryCall $attempt:term then $succ:term catch $err:ident => $fail:term) => do
          -- Copy the callee's returndata to fresh memory on catch entry, so later
          -- calls in the body cannot clobber what `revert err` re-raises.
          requireSelfCallAttemptForPayload attempt err
          let ptrName := freshSyntheticLocalName "verity_caught_ptr" params locals mutableLocals
          let ptrLocals := locals.push (mkTypedLocal ptrName .uint256)
          let lenName := freshSyntheticLocalName "verity_caught_len" params ptrLocals mutableLocals
          let caughtLocals := ptrLocals.push (mkTypedLocal lenName .uint256)
          let failSeq ← rewriteRevertPayload err
            (← `(term| revertCaughtPayload $(mkIdent (Name.mkSimple ptrName))
                  $(mkIdent (Name.mkSimple lenName))))
            (← expectDoBlock fail) (checkNoOtherUse := false)
          let plain ← `(doElem| tryCall $attempt then $succ catch (do $failSeq))
          let (stmts, locals', mutableLocals') ← translateDoElem fields constDecls immutableDecls
            externalDecls errorDecls functions returnTy params caughtLocals mutableLocals plain
          let ptr : Term ← `(Compiler.CompilationModel.Expr.localVar $(strTerm ptrName))
          let len : Term ← `(Compiler.CompilationModel.Expr.localVar $(strTerm lenName))
          let prologue : Array Term := #[
            ← `(Compiler.CompilationModel.Stmt.letVar $(strTerm ptrName)
                  (Compiler.CompilationModel.Expr.mload (Compiler.CompilationModel.Expr.literal 64))),
            ← `(Compiler.CompilationModel.Stmt.letVar $(strTerm lenName)
                  Compiler.CompilationModel.Expr.returndataSize),
            ← `(Compiler.CompilationModel.Stmt.returndataCopy $ptr
                  (Compiler.CompilationModel.Expr.literal 0) $len),
            ← `(Compiler.CompilationModel.Stmt.mstore (Compiler.CompilationModel.Expr.literal 64)
                  (Compiler.CompilationModel.Expr.add $ptr
                    (Compiler.CompilationModel.Expr.mul
                      (Compiler.CompilationModel.Expr.div
                        (Compiler.CompilationModel.Expr.add $len
                          (Compiler.CompilationModel.Expr.literal 31))
                        (Compiler.CompilationModel.Expr.literal 32))
                      (Compiler.CompilationModel.Expr.literal 32))))]
          let some last := stmts.back? | throwErrorAt err "internal: tryCall produced no statements"
          match last with
          | `(Compiler.CompilationModel.Stmt.ite $c [ $[$f],* ] [ $[$t],* ]) =>
              let catchStmts := prologue ++ f
              let rebuilt ← `(Compiler.CompilationModel.Stmt.ite $c [ $[$catchStmts],* ] [ $[$t],* ])
              pure (stmts.pop.push rebuilt, locals', mutableLocals')
          | _ => throwErrorAt err "internal: tryCall did not end in its success test"
      | `(doElem| tryCall $attempt:term then $succ:term catch $fail:term) => do
          let trySuccessName :=
            freshSyntheticLocalName "verity_try_success" params locals mutableLocals
          -- The synthetic names stay in scope after this statement, so a later or
          -- nested `tryCall` in the same function must pick different ones.
          let successLocals := locals.push (mkTypedLocal trySuccessName .uint256)
          let ptrName :=
            freshSyntheticLocalName "verity_self_call_ptr" params successLocals mutableLocals
          let scopeLocals := successLocals.push (mkTypedLocal ptrName .uint256)
          -- `this.f(args)`: ABI-encode `f`'s selector and single-word static arguments
          -- at the free memory pointer (scratch, not reserved) and CALL this contract
          -- with all available gas (a `2^256 - 1` request is capped by EIP-150).
          let selfCallEncoding (fn : Ident) (args : Array Term) :
              CommandElabM (Array Term × Term) := do
            let some target := functions.find? (fun f => f.name == toString fn.getId)
              | throwErrorAt fn s!"selfCall '{fn.getId}' does not name a function of this contract"
            if target.isInternal then
              throwErrorAt fn s!"selfCall '{fn.getId}' targets an internal function; `this.f()` needs an external function"
            for param in target.params do
              unless isSingleWordStaticValueType param.ty do
                throwErrorAt fn s!"selfCall '{fn.getId}' parameter '{param.name}' has type {valueTypeToSolidityString param.ty}; only single-word static parameters are ABI-encoded on the compilation path"
            let selector := Compiler.keccak256_first_4_bytes
              (interfaceFunctionSignature target.name (target.params.map (·.ty)))
            let ptr : Term ← `(Compiler.CompilationModel.Expr.localVar $(strTerm ptrName))
            let mut stmts : Array Term := #[
              (← `(Compiler.CompilationModel.Stmt.letVar $(strTerm ptrName)
                    (Compiler.CompilationModel.Expr.mload (Compiler.CompilationModel.Expr.literal 64)))),
              (← `(Compiler.CompilationModel.Stmt.mstore $ptr
                    (Compiler.CompilationModel.Expr.shl (Compiler.CompilationModel.Expr.literal 224)
                      (Compiler.CompilationModel.Expr.literal $(natTerm selector)))))]
            for i in [0:args.size] do
              let argExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals args[i]!
              stmts := stmts.push (← `(Compiler.CompilationModel.Stmt.mstore
                (Compiler.CompilationModel.Expr.add $ptr (Compiler.CompilationModel.Expr.literal $(natTerm (4 + 32 * i))))
                $argExpr))
            let callExpr ← `(Compiler.CompilationModel.Expr.call
                (Compiler.CompilationModel.Expr.literal $(natTerm (2 ^ 256 - 1)))
                Compiler.CompilationModel.Expr.contractAddress
                (Compiler.CompilationModel.Expr.literal 0)
                $ptr
                (Compiler.CompilationModel.Expr.literal $(natTerm (4 + 32 * args.size)))
                (Compiler.CompilationModel.Expr.literal 0)
                (Compiler.CompilationModel.Expr.literal 0))
            pure (stmts, callExpr)
          let (encodeStmts, attemptExpr) ←
            match stripParens attempt with
            | `(term| selfCall $fn:ident) => selfCallEncoding fn #[]
            | `(term| selfCall $fn:ident($[$args:term],*)) => selfCallEncoding fn args
            | _ =>
                pure (#[], ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals attempt)
          let succSeq ← expectDoBlock succ
          let failSeq ← expectDoBlock fail
          let succStmts ← translateDoSeqToStmtTerms fields constDecls immutableDecls externalDecls errorDecls functions returnTy params scopeLocals mutableLocals succSeq
          let failStmts ← translateDoSeqToStmtTerms fields constDecls immutableDecls externalDecls errorDecls functions returnTy params scopeLocals mutableLocals failSeq
          pure
            (encodeStmts ++ #[
              (← `(Compiler.CompilationModel.Stmt.letVar $(strTerm trySuccessName) $attemptExpr)),
              (← `(Compiler.CompilationModel.Stmt.ite
                    (Compiler.CompilationModel.Expr.eq
                      (Compiler.CompilationModel.Expr.localVar $(strTerm trySuccessName))
                      (Compiler.CompilationModel.Expr.literal 0))
                    [ $[$failStmts],* ]
                    [ $[$succStmts],* ]))
            ],
            scopeLocals,
            mutableLocals)
      | `(doElem| forEach $name:term $count:term $body:term) =>
          let loopVar := ← expectStringOrIdent name
          let countExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals count
          let bodyStmts ←
            match stripParens body with
            | `(term| do $[$inner:doElem]*) =>
                pure (← (translateDoElems fields constDecls immutableDecls externalDecls errorDecls functions returnTy params (locals.push (mkTypedLocal loopVar .uint256)) mutableLocals inner)).1
            | _ => throwErrorAt body "forEach body must be a do block"
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.forEach
                $(strTerm loopVar)
                $countExpr
                [ $[$bodyStmts],* ]))],
              locals,
              mutableLocals)
      | `(doElem| forEachSetBit $name:term $bitmap:term $body:term) =>
          let loopVar := ← expectStringOrIdent name
          let bitmapExpr ← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals bitmap
          let bodyStmts ←
            match stripParens body with
            | `(term| do $[$inner:doElem]*) =>
                pure (← (translateDoElems fields constDecls immutableDecls externalDecls errorDecls functions returnTy params (locals.push (mkTypedLocal loopVar .uint256)) mutableLocals inner)).1
            | _ => throwErrorAt body "forEachSetBit body must be a do block"
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.forEachSetBit
                $(strTerm loopVar)
                $bitmapExpr
                [ $[$bodyStmts],* ]))],
              locals,
              mutableLocals)
      | `(doElem| requireError $cond:term $errorName:ident($args,*)) =>
          let argExprs ← translateCustomErrorArgExprs fields constDecls immutableDecls params locals
            errorDecls (toString errorName.getId) args.getElems
            (some (translateDeclaredPureExpr
              fields constDecls immutableDecls externalDecls params locals))
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.requireError
                    $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals cond)
                    $(strTerm (toString errorName.getId))
                    [ $[$argExprs],* ]))],
              locals,
              mutableLocals)
      | `(doElem| revert $errorName:ident($args,*)) =>
          let argExprs ← translateCustomErrorArgExprs fields constDecls immutableDecls params locals
            errorDecls (toString errorName.getId) args.getElems
            (some (translateDeclaredPureExpr
              fields constDecls immutableDecls externalDecls params locals))
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.revertError
                    $(strTerm (toString errorName.getId))
                    [ $[$argExprs],* ]))],
              locals,
              mutableLocals)
      | `(doElem| revertError $errorName:ident($args,*)) =>
          let argExprs ← translateCustomErrorArgExprs fields constDecls immutableDecls params locals
            errorDecls (toString errorName.getId) args.getElems
            (some (translateDeclaredPureExpr
              fields constDecls immutableDecls externalDecls params locals))
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.revertError
                    $(strTerm (toString errorName.getId))
                    [ $[$argExprs],* ]))],
              locals,
              mutableLocals)
      | `(doElem| panic($code:term)) =>
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.panicCode
                    $(← translateDeclaredPureExpr fields constDecls immutableDecls externalDecls params locals code)))],
              locals,
              mutableLocals)
      | `(doElem| unsafe $reason:str do $body:doSeq) =>
          let bodyStmts ← translateDoSeqToStmtTerms fields constDecls immutableDecls externalDecls errorDecls functions returnTy params locals mutableLocals body
          let reasonStr := reason.getString
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.unsafeBlock
                    $(Lean.Quote.quote reasonStr)
                    [ $[$bodyStmts],* ]))],
              locals,
              mutableLocals)
      | `(doElem| ecmBind $names:term $module:term $args:term) =>
          let resultVars ← expectStringList names
          ensureFreshLocalNames localNames (resultVars.map some) names
          validateResultEcmModuleTerm module resultVars
          let argExprs ← expectEcmExprList fields constDecls immutableDecls params locals args
            (some (translateDeclaredPureExpr
              fields constDecls immutableDecls externalDecls params locals))
          let typedLocals := resultVars.map (fun name => mkTypedLocal name .uint256)
          pure
            (#[(← `(Compiler.CompilationModel.Stmt.ecm
                    $module
                    [ $[$argExprs],* ]))],
              locals ++ typedLocals,
              mutableLocals)
      | `(doElem| emit $eventName:term $values:term) =>
          let evName := ← expectStringOrIdent eventName
          match stripParens values with
          | `(term| [ $[$args],* ]) =>
              let mut stmts : Array Term := #[]
              let mut branchLocals := locals
              let mut emitArgs : Array Term := #[]
              for arg in args do
                match ← localInternalArrayReturnBind? fields constDecls immutableDecls externalDecls functions params branchLocals arg with
                | some (fn, argTerms, elemTy) =>
                    let tempName := freshSyntheticLocalName "emit_array" params branchLocals mutableLocals
                    let argExprs ← translateInternalHelperCallArgs
                      fields constDecls immutableDecls params branchLocals fn argTerms
                      (some (translateDeclaredPureExpr
                        fields constDecls immutableDecls externalDecls params branchLocals))
                    let resultNameTerms := #[
                      strTerm (memoryArrayDataOffsetName tempName),
                      strTerm (memoryArrayLengthName tempName)
                    ]
                    stmts := stmts.push (← `(Compiler.CompilationModel.Stmt.internalCallAssign
                      [ $[$resultNameTerms],* ]
                      $(strTerm (internalHelperSpecNameFor fn))
                      [ $[$argExprs],* ]))
                    branchLocals := branchLocals.push
                      { name := tempName
                        ty := .array elemTy
                        source := .memoryArray }
                    let tempTerm : Term := ⟨(mkIdent (Name.mkSimple tempName)).raw⟩
                    emitArgs := emitArgs.push (← translateEmitArgExpr fields constDecls immutableDecls params branchLocals tempTerm)
                | none =>
                    emitArgs := emitArgs.push (← translateEmitArgExpr
                      fields constDecls immutableDecls params branchLocals arg
                      (some (translateDeclaredPureExpr
                        fields constDecls immutableDecls externalDecls params branchLocals)))
              stmts := stmts.push (← `(Compiler.CompilationModel.Stmt.emit $(strTerm evName) [ $[$emitArgs],* ]))
              pure (stmts, locals, mutableLocals)
          | _ => throwErrorAt values "expected list literal [..]"
      | `(doElem| $stmt:term) =>
          pure (#[(← translateEffectStmt fields constDecls immutableDecls externalDecls functions params locals stmt)], locals, mutableLocals)
      | _ => throwErrorAt elem "unsupported do element"
end

private def translateBodyToStmtTerms
    (fields : Array StorageFieldDecl)
    (roleDecls : Array RoleDecl)
    (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (fn : FunctionDecl) : CommandElabM (Array Term) := do
  match fn.body with
  | `(term| do $[$elems:doElem]*) =>
      let enumGuardCount := fn.params.countP fun param =>
        match param.ty with | .enum _ _ => true | _ => false
      let guardPrelude ← initGuardPreludeStmtTerms fields fn
      let rolePrelude ← roleGuardPreludeStmtTerms fields roleDecls fn
      let modifierPrelude ← fn.modifiers.mapM fun modIdent =>
        `(Compiler.CompilationModel.Stmt.internalCall $(strTerm (modifierInternalName (toString modIdent.getId))) [])
      let bodyStmts := (← translateDoElems fields constDecls immutableDecls externalDecls errorDecls functions fn.returnTy fn.params #[] #[] elems).1
      -- ABI decoding (including enum validity) precedes every function-level
      -- prelude in Solidity. Keep those guards first on the model path too.
      let stmts := bodyStmts.take enumGuardCount ++ guardPrelude ++ rolePrelude ++
        modifierPrelude ++ bodyStmts.drop enumGuardCount
      let mut stmts := stmts
      if fn.returnTy == .unit then
        stmts := stmts.push (← `(Compiler.CompilationModel.Stmt.stop))
      pure stmts
  | _ => throwErrorAt fn.body "function body must be a do block"

private def translateConstructorBodyToStmtTerms
    (fields : Array StorageFieldDecl)
    (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (ctor : ConstructorDecl) : CommandElabM (Array Term) := do
  match ctor.body with
  | `(term| do $[$elems:doElem]*) =>
      pure (← (translateDoElems fields constDecls immutableDecls externalDecls errorDecls functions .unit ctor.params #[] #[] elems)).1
  | _ => throwErrorAt ctor.body "constructor body must be a do block"

private def immutableInitStmtTerms
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (ctorParams : Array ParamDecl) : CommandElabM (Array Term) := do
  let mut out := #[]
  for imm in immutableDecls do
    let mkStore (valueExpr : Term) : CommandElabM Term := do
      match imm.ty with
      | .uint256 | .int256 | .uint8 | .uint16 | .bytes32 | .bool =>
          `(Compiler.CompilationModel.Stmt.setImmutable $(strTerm imm.name) $valueExpr)
      | .uintN bits =>
          `(Compiler.CompilationModel.Stmt.setImmutable $(strTerm imm.name)
              (Compiler.CompilationModel.Expr.bitAnd $valueExpr
                (Compiler.CompilationModel.Expr.literal $(natTerm (2 ^ bits - 1)))))
      | .intN bits =>
          `(Compiler.CompilationModel.Stmt.setImmutable $(strTerm imm.name)
              (Compiler.CompilationModel.Expr.signextend
                (Compiler.CompilationModel.Expr.literal $(natTerm (bits / 8 - 1))) $valueExpr))
      | .bytesN bytes =>
          let mask := (2 ^ (8 * bytes) - 1) * 2 ^ (8 * (32 - bytes))
          `(Compiler.CompilationModel.Stmt.setImmutable $(strTerm imm.name)
              (Compiler.CompilationModel.Expr.bitAnd $valueExpr
                (Compiler.CompilationModel.Expr.literal $(natTerm mask))))
      | .address =>
          `(Compiler.CompilationModel.Stmt.setImmutable $(strTerm imm.name) $valueExpr)
      | _ =>
          throwErrorAt imm.ident s!"immutable '{imm.name}' uses unsupported type"
    let checkedInit? ←
      translateSafeRequireBind fields constDecls #[] #[] ctorParams #[]
        "__immutable_init_value" imm.body
    match checkedInit? with
    | some stmts =>
        match stmts.back? with
        | some stmt =>
            match stmt with
            | `(Compiler.CompilationModel.Stmt.letVar $_ $valueExpr) =>
                out := out ++ stmts.pop.push (← mkStore valueExpr)
            | _ =>
                throwErrorAt imm.ident
                  s!"immutable '{imm.name}' checked initializer lowered to an unexpected statement shape"
        | none =>
            throwErrorAt imm.ident
              s!"immutable '{imm.name}' checked initializer lowered to an unexpected statement shape"
    | none =>
        let valueExpr ← translatePureExpr fields constDecls #[] ctorParams #[] imm.body
        out := out.push (← mkStore valueExpr)
  pure out

def mkSuffixedIdent (base : Ident) (suffix : String) : CommandElabM Ident :=
  let rec appendSuffix : Name → Name
    | .anonymous => .str .anonymous suffix
    | .str p s => .str p (s ++ suffix)
    | .num p n => .str p (toString n ++ suffix)
  pure <| mkIdent <| appendSuffix base.getId

private def mkContractFnType (params : Array ParamDecl) (retTy : ValueType) : CommandElabM Term := do
  let mut ty ← `(_root_.Verity.Contract $(← contractValueTypeTerm retTy))
  for param in params.reverse do
    ty ← `(($(← contractValueTypeTerm param.ty)) → $ty)
  pure ty

private def adversaryModelTypeTerm : CommandElabM Term :=
  `(Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel)

private def executableCallContextTypeTerm : CommandElabM Term :=
  `(_root_.Contracts.ExecutableCallContext)

private def mkContractFnTypeWithAdversary
    (params : Array ParamDecl) (retTy : ValueType) : CommandElabM Term := do
  let base ← mkContractFnType params retTy
  `(($(← executableCallContextTypeTerm)) → $base)

private def mkTupleProjectionTerm (base : Term) (elemTys : List ValueType) (idx : Nat) : CommandElabM Term := do
  let rec go (tupleTerm : Term) (remaining : List ValueType) (targetIdx : Nat) : CommandElabM Term := do
    match remaining with
    | [] => throwError "tuple projection index out of bounds"
    | [_] =>
        if targetIdx == 0 then
          pure tupleTerm
        else
          throwError "tuple projection index out of bounds"
    | _ :: rest =>
        if targetIdx == 0 then
          `(Prod.fst $tupleTerm)
        else
          go (← `(Prod.snd $tupleTerm)) rest (targetIdx - 1)
  go base elemTys idx

private def injectTupleParamAliases (params : Array ParamDecl) (body : Term) : CommandElabM Term := do
  let mut wrappedBody := body
  for param in params.reverse do
    match param.ty with
    | .tuple elemTys =>
        -- The user's own identifier (with its source position), so that the component
        -- aliases count as a use of the tuple parameter for the unused-variable linter.
        let baseTerm : Term := param.ident
        for (_elemTy, idx) in (elemTys.toArray.zipIdx).reverse do
          let aliasName := mkIdent <| Name.str .anonymous s!"{param.name}_{idx}"
          let projection ← mkTupleProjectionTerm baseTerm elemTys idx
          wrappedBody ← `(term| let $aliasName := $projection; $wrappedBody)
    | _ => pure ()
  pure wrappedBody

private def typedInterfaceCallReturnType?
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (stx : Term) : CommandElabM (Option ValueType) := do
  let some (target, methodName, _argTerms) := typedDotCallSyntax? stx
    | pure none
  let targetName ←
    match stripParens target with
    | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
    | _ => pure ""
  let some interfaceName := lookupInterfaceName? params locals targetName
    | pure none
  let externalName := interfaceExternalName interfaceName methodName
  let some ext := externalDecls.find? (fun ext => ext.name == externalName)
    | pure none
  match ext.returnTys.toList with
  | [retTy] => pure (some retTy)
  | _ => pure none

/-- True when `stx` is a typed interface call whose method is void (no returns
    clause). Used to drop statement-position void calls from the executable
    wrapper, where they have nothing to bind. -/
private def isVoidTypedInterfaceCall?
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (stx : Term) : CommandElabM Bool := do
  let some (target, methodName, _argTerms) := typedDotCallSyntax? stx
    | pure false
  let targetName ←
    match stripParens target with
    | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
    | _ => pure ""
  let some interfaceName := lookupInterfaceName? params locals targetName
    | pure false
  let externalName := interfaceExternalName interfaceName methodName
  let some ext := externalDecls.find? (fun ext => ext.name == externalName)
    | pure false
  pure ext.returnTys.isEmpty

private def annotateExecutableLinkedCall?
    (externalDecls : Array ExternalDecl)
    (term : Term) : CommandElabM Term := do
  match stripParens term with
  | `(term| callExternal $name:ident ($[$_args:term],*)) =>
      let extName := toString name.getId
      match externalDecls.find? (fun ext => ext.name == extName) with
      | some ext =>
          match ext.returnTys.toList with
          | [retTy] =>
              let retTyTerm ← contractValueTypeTerm retTy
              `(($term : $retTyTerm))
          | _ => pure term
      | none => pure term
  | _ => pure term

/-- Executable lowering of `structMembers` / `structMembers2`: one generated
`structMember` / `structMember2` read per selected member, so the executable
plane observes the hashed struct-mapping slots instead of the pure `default`
stub (`Contracts.structMembers`). Returns the binds and the bound identifiers
in member order; `none` when `rhs` is not a struct-members source. -/
private def structMembersExecutableReads?
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (names : Array (Option String))
    (rhs : Term) : CommandElabM (Option (Array (TSyntax `doElem) × Array Ident)) := do
  let mkReads (mkRead : Term → CommandElabM Term) (members : Term) :
      CommandElabM (Option (Array (TSyntax `doElem) × Array Ident)) := do
    let memberNames ← expectStringList members
    if memberNames.isEmpty || names.size != memberNames.size then
      return none
    let mut elems : Array (TSyntax `doElem) := #[]
    let mut idents : Array Ident := #[]
    let mut used : Array String := #[]
    for (name?, memberName) in names.zip memberNames do
      let binderName :=
        match name? with
        | some n => n
        | none => freshSyntheticLocalName "__structMember" params locals used
      used := used.push binderName
      let binder := mkIdent (Name.mkSimple binderName)
      let read ← mkRead (strTerm memberName)
      elems := elems.push (← `(doElem| let $binder:ident ← $read:term))
      idents := idents.push binder
    return some (elems, idents)
  -- Unscoped identifiers resolve to the contract-generated helpers.
  let structMemberFn := mkIdent (Name.mkSimple "structMember")
  let structMember2Fn := mkIdent (Name.mkSimple "structMember2")
  match stripParens rhs with
  | `(term| structMembers $field:term $key:term $members:term) =>
      mkReads (fun member => `($structMemberFn:ident $field $key $member)) members
  | `(term| structMembers2 $field:term $key1:term $key2:term $members:term) =>
      mkReads (fun member => `($structMember2Fn:ident $field $key1 $key2 $member)) members
  | _ => return none

/-- Names bound by a `let`/reassignment binder (an identifier or a tuple pattern). -/
private def loopBinderNames (binder : Syntax) : Array String :=
  match binder with
  | .ident _ raw _ _ => #[raw.toString]
  | .node _ `Lean.Parser.Term.letId #[.ident _ raw _ _] => #[raw.toString]
  | _ => (tupleBinderNames? binder).getD #[] |>.filterMap id

/-- Locals a loop body reassigns (`x := e`, `x ← e`) and locals it declares, at the body's own
`do` level (nested lambdas, such as an inner loop's step function, are their own scope). -/
private partial def loopBodyNames (stx : Syntax) : Array String × Array String :=
  if stx.getKind == `Lean.Parser.Term.fun then (#[], #[]) else
  let kind := stx.getKind
  let here : Array String × Array String :=
    if kind == `Lean.Parser.Term.doReassign || kind == `Lean.Parser.Term.doReassignArrow then
      (loopBinderNames stx[0][0], #[])
    else if kind == `Lean.Parser.Term.doLet then (#[], loopBinderNames stx[3][0][0])
    else if kind == `Lean.Parser.Term.doLetArrow then (#[], loopBinderNames stx[3][0])
    else (#[], #[])
  stx.getArgs.foldl (fun acc arg =>
    let (r, d) := loopBodyNames arg
    (acc.1 ++ r, acc.2 ++ d)) here

/-- The source identifier of a reassignment (`x := e`, `x ← e`) of `name` in a loop body. -/
private def loopReassignIdent? (name : String) (stx : Syntax) : Option Ident :=
  let isNamed (s : Syntax) : Bool :=
    match s with
    | .ident _ raw _ _ => raw.toString == name
    | _ => false
  let isReassign (s : Syntax) : Bool :=
    (s.getKind == `Lean.Parser.Term.doReassign || s.getKind == `Lean.Parser.Term.doReassignArrow)
      && (s[0][0].find? isNamed).isSome
  (stx.find? isReassign).bind fun s => (s[0][0].find? isNamed).map (⟨·⟩)

/-- The executable of a loop: run `inner` once per element of `indices`, with `loopIdent`
bound to the index, threading every enclosing `let mut` local the body reassigns through
`Contracts.loopList` (Lean's `for` cannot elaborate in `Contract`, an `abbrev` of a function
type). An early `return` in the body is rejected by type checking.

The threaded values are read (the loop's initial state, the step's result) through the
source identifier of a reassignment in the body: those reads are the source-level uses of
the enclosing local and of the body's last reassignment, which the generated binders would
otherwise hide from the unused-variables linter. -/
private def loopExecutableDoElem (loopIdent : Ident) (indices : Term)
    (inner : Array (TSyntax `doElem)) : CommandElabM (TSyntax `doElem) := do
  let (reassigned, declared) := inner.foldl (fun acc elem =>
    let (r, d) := loopBodyNames elem.raw
    (acc.1 ++ r, acc.2 ++ d)) (#[], #[])
  let threaded := reassigned.foldl (fun acc n =>
    if declared.contains n || acc.contains n then acc else acc.push n) #[]
  let ids : Array Ident := threaded.map fun n => mkIdent (Name.mkSimple n)
  let uses : Array Ident := threaded.map fun n =>
    (inner.findSome? fun elem => loopReassignIdent? n elem.raw).getD (mkIdent (Name.mkSimple n))
  let bindIdx ← `(doElem| let $loopIdent : Uint256 := _root_.Verity.Core.Uint256.ofNat __loopIdx)
  match ids.toList, uses.toList with
  | [x], [xUse] =>
      let body := #[← `(doElem| let mut $x:ident := __loopState), bindIdx] ++ inner ++
        #[← `(doElem| pure $xUse:ident)]
      `(doElem| $x:ident ← _root_.Contracts.loopList $indices $xUse:ident
        (fun __loopIdx __loopState => do $[$body:doElem]*))
  | x :: rest, xUse :: restUses =>
      let restArr : Array Term := rest.toArray.map fun i => ⟨i.raw⟩
      let restUseArr : Array Term := restUses.toArray.map fun i => ⟨i.raw⟩
      let tuple ← `(term| ($x, $[$restArr],*))
      let useTuple ← `(term| ($xUse, $[$restUseArr],*))
      let muts ← ids.mapM fun i => `(doElem| let mut $i:ident := $i:ident)
      let body := #[← `(doElem| let $tuple:term := __loopState)] ++ muts ++ #[bindIdx] ++ inner ++
        #[← `(doElem| pure $useTuple:term)]
      `(doElem| $tuple:term ← _root_.Contracts.loopList $indices $useTuple:term
        (fun __loopIdx __loopState => do $[$body:doElem]*))
  | _, _ =>
      let body := #[bindIdx] ++ inner ++ #[← `(doElem| pure ())]
      `(doElem| let _ ← _root_.Contracts.loopList $indices () (fun __loopIdx _ => do $[$body:doElem]*))

/-- The executable of a memory-array allocation keeps its element type (`Array Uint256` when
the source gives none): `allocArray` is polymorphic in the element. -/
private def allocArrayExecutableDoElem? (elem : TSyntax `doElem) :
    CommandElabM (Option (TSyntax `doElem)) := do
  let (isMut, name, ty?, rhs) ← match elem with
    | `(doElem| let $name:ident ← $rhs:term) => pure (false, name, none, rhs)
    | `(doElem| let mut $name:ident ← $rhs:term) => pure (true, name, none, rhs)
    | `(doElem| let $name:ident : $ty:term ← $rhs:term) => pure (false, name, some ty, rhs)
    | `(doElem| let mut $name:ident : $ty:term ← $rhs:term) => pure (true, name, some ty, rhs)
    | _ => return none
  let `(term| allocArray $len:term) := stripParens rhs | return none
  let ty ← match ty? with
    | some ty => pure ty
    | none => `(term| Array Uint256)
  if isMut then
    some <$> `(doElem| let mut $name:ident : $ty ← _root_.Contracts.allocArray $len)
  else
    some <$> `(doElem| let $name:ident : $ty ← _root_.Contracts.allocArray $len)

/-- The memory-array locals a body writes with `setMemoryArrayElement`. -/
private partial def memoryArrayWrittenNames (stx : Syntax) : Array Name :=
  let here :=
    if stx.getKind == ``Lean.Parser.Term.app && stx[0].isIdent &&
        stx[0].getId.eraseMacroScopes == `setMemoryArrayElement && stx[1][0].isIdent then
      #[stx[1][0].getId.eraseMacroScopes]
    else #[]
  stx.getArgs.foldl (fun acc arg => acc ++ memoryArrayWrittenNames arg) here

/-- Bind every memory-array local the body writes as `let mut`: its executable write
rebinds it (`arr ← setMemoryArrayElement arr i v`), inside loops and branches too. -/
private def mutateWrittenMemoryArrays (body : Term) : CommandElabM Term := do
  let written := memoryArrayWrittenNames body.raw
  if written.isEmpty then return body
  let out ← body.raw.replaceM fun stx => do
    match (⟨stx⟩ : TSyntax `doElem) with
    | `(doElem| let $name:ident ← $rhs:term) =>
        if written.contains name.getId.eraseMacroScopes then
          some <$> `(doElem| let mut $name:ident ← $rhs:term)
        else pure none
    | `(doElem| let $name:ident : $ty:term ← $rhs:term) =>
        if written.contains name.getId.eraseMacroScopes then
          some <$> `(doElem| let mut $name:ident : $ty ← $rhs:term)
        else pure none
    | _ => pure none
  pure ⟨out⟩

/-- Resolve a storage reference (`a`, or a `StorageStruct` path `st.inner.a`)
    to its flattened field declaration (#3103). -/
private def findStorageFieldRef? (fields : Array StorageFieldDecl) (name : String) :
    Option StorageFieldDecl :=
  fields.find? (fun candidate => candidate.name == name || candidate.aliases.contains name)

/-- Executable word slot of a storage reference, whatever its declared slot type. -/
private def executableWordSlotTerm (field : Ident) : CommandElabM Term :=
  `((_root_.Verity.StorageSlot.mk (_root_.Verity.StorageSlot.slot $field:ident) : _root_.Verity.StorageSlot Uint256))

/-- Executable read of a field's storage word: the `packed(offset, width)` slice
    when packed (matching the compiled `and(shr(offset, sload(slot)), mask)`),
    otherwise the whole word. -/
private def executableFieldWordRead (field : Ident) (isTransient : Bool)
    (packedBits : Option (Nat × Nat)) : CommandElabM Term := do
  let slotTerm ← executableWordSlotTerm field
  match packedBits, isTransient with
  | some (offset, width), false =>
      `(_root_.Verity.getPackedStorage $slotTerm $(natTerm offset) $(natTerm width))
  | some (offset, width), true =>
      `(_root_.Verity.getPackedTransientStorage $slotTerm $(natTerm offset) $(natTerm width))
  | none, false => `(_root_.Verity.getStorage $slotTerm)
  | none, true => `(_root_.Verity.getTransientStorage $slotTerm)

/-- Executable write of a field's storage word, preserving neighbouring bits
    for packed fields (matching the compiled read-modify-write). -/
private def executableFieldWordWrite (field : Ident) (isTransient : Bool)
    (packedBits : Option (Nat × Nat)) (word : Term) : CommandElabM Term := do
  let slotTerm ← executableWordSlotTerm field
  match packedBits, isTransient with
  | some (offset, width), false =>
      `(_root_.Verity.setPackedStorage $slotTerm $(natTerm offset) $(natTerm width) $word)
  | some (offset, width), true =>
      `(_root_.Verity.setPackedTransientStorage $slotTerm $(natTerm offset) $(natTerm width) $word)
  | none, false => `(_root_.Verity.setStorage $slotTerm $word)
  | none, true => `(_root_.Verity.setTransientStorage $slotTerm $word)

/-- Read a `Bool` field or a packed or transient `Address` field.
    Decode `Bool` as `word != 0` and extract packed addresses from their bit range
    in the selected storage space (#3103, #3104, #3156). -/
private def executableStorageBindRewrite?
    (fields : Array StorageFieldDecl) (name : Ident) (rhs : Term) :
    CommandElabM (Option (TSyntax `doElem × Option ValueType)) := do
  match stripParens rhs with
  | `(term| getStorage $field:ident) =>
      match findStorageFieldRef? fields (toString field.getId) with
      | some { ty := .scalar .bool, isTransient, packedBits, .. } =>
          let read ← executableFieldWordRead field isTransient packedBits
          pure (some (← `(doElem| let $name:ident ← do
            let word ← $read:term
            pure (word != 0)), some .bool))
      | _ => pure none
  | `(term| getStorageAddr $field:ident) =>
      match findStorageFieldRef? fields (toString field.getId) with
      | some { isTransient, packedBits, .. } =>
          if isTransient || packedBits.isSome then
            let read ← executableFieldWordRead field isTransient packedBits
            pure (some (← `(doElem| let $name:ident ← do
              let word ← $read:term
              pure (_root_.Verity.wordToAddress word)), none))
          else
            pure none
      | _ => pure none
  | _ => pure none

/-- Write a `Bool` field or a packed or transient `Address` field.
    Convert the value to a word and preserve adjacent bits for packed fields. -/
private def executableStorageWriteRewrite?
    (fields : Array StorageFieldDecl) (stmt : Term) :
    CommandElabM (Option (TSyntax `doElem)) := do
  match stripParens stmt with
  | `(term| setStorage $field:ident $value:term) =>
      match findStorageFieldRef? fields (toString field.getId) with
      | some { ty := .scalar .bool, isTransient, packedBits, .. } =>
          let write ← executableFieldWordWrite field isTransient packedBits
            (← `(_root_.Verity.boolToWord $value:term))
          pure (some (← `(doElem| $write:term)))
      | _ => pure none
  | `(term| setStorageAddr $field:ident $value:term) =>
      match findStorageFieldRef? fields (toString field.getId) with
      | some { isTransient, packedBits, .. } =>
          if isTransient || packedBits.isSome then
            let write ← executableFieldWordWrite field isTransient packedBits
              (← `(_root_.Verity.addressToWord $value:term))
            pure (some (← `(doElem| $write:term)))
          else
            pure none
      | _ => pure none
  | _ => pure none

mutual

private partial def rewriteForEachExecutableDoSeq
    (fields : Array StorageFieldDecl)
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (doSeq : DoSeq) : CommandElabM DoSeq := do
  match doSeq with
  | `(doSeq| $[$elems:doElem]*) =>
      let (elems, _) ← rewriteForEachExecutableDoElems fields externalDecls params locals elems
      `(doSeq| $[$elems:doElem]*)
  | _ => throwErrorAt doSeq "unsupported branch body; expected do-sequence"

private partial def rewriteForEachExecutableDoElems
    (fields : Array StorageFieldDecl)
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (elems : Array (TSyntax `doElem)) : CommandElabM (Array (TSyntax `doElem) × Array TypedLocal) := do
  let mut rewritten : Array (TSyntax `doElem) := #[]
  let mut currentLocals := locals
  for elem in elems do
    let (newElems, newLocals) ← rewriteForEachExecutableDoElem fields externalDecls params currentLocals elem
    rewritten := rewritten ++ newElems
    currentLocals := newLocals
  pure (rewritten, currentLocals)

private partial def rewriteForEachExecutableDoElem
    (fields : Array StorageFieldDecl)
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (elem : TSyntax `doElem) : CommandElabM (Array (TSyntax `doElem) × Array TypedLocal) := do
  if let some alloc ← allocArrayExecutableDoElem? elem then
    pure (#[alloc], locals)
  else if let some desugared ← SSADesugar.desugarDiscardDoElem? "__discard" "__discard" params (typedLocalNames locals) #[] elem then
    rewriteForEachExecutableDoElem fields externalDecls params locals desugared
  else if let some desugared ← SSADesugar.desugarTypedDoElem? elem then
    rewriteForEachExecutableDoElem fields externalDecls params locals desugared
  else if let some desugared ← SSADesugar.desugarOneArmedIfDoElem? elem then
    rewriteForEachExecutableDoElem fields externalDecls params locals desugared
  else match elem with
  | `(doElem| let mut $name:ident := $rhs:term) =>
      let varName := toString name.getId
      let interfaceName? ← interfaceNameOfTerm? params locals rhs
      let locals :=
        match interfaceName? with
        | some iface => locals.push (mkTypedLocal varName .address (some iface))
        | none => locals
      pure (#[elem], locals)
  | `(doElem| let mut $name:ident ← $rhs:term) =>
      let (elems, locals) ←
        rewriteForEachExecutableDoElem fields externalDecls params locals
          (← `(doElem| let $name:ident ← $rhs:term))
      pure (← elems.mapM SSADesugar.rewriteBindElemToMut, locals)
  | `(doElem| $name:ident ← $rhs:term) =>
      let (elems, locals) ←
        rewriteForEachExecutableDoElem fields externalDecls params locals
          (← `(doElem| let $name:ident ← $rhs:term))
      pure (← elems.mapM SSADesugar.rewriteBindElemToReassign, locals)
  | `(doElem| let $name:ident := $rhs:term) =>
      let varName := toString name.getId
      let interfaceName? ← interfaceNameOfTerm? params locals rhs
      let locals :=
        match interfaceName? with
        | some iface => locals.push (mkTypedLocal varName .address (some iface))
        | none => locals
      pure (#[elem], locals)
  | `(doElem| let $name:ident ← $rhs:term) =>
      if let some (rewritten, ty?) ← executableStorageBindRewrite? fields name rhs then
        let locals := match ty? with
          | some ty => locals.push (mkTypedLocal (toString name.getId) ty)
          | none => locals
        return (#[rewritten], locals)
      match stripParens rhs with
      | `(term| getStorageArrayElement $field:ident $index:term) =>
          match findStorageFieldRef? fields (toString field.getId) with
          | some { ty := .scalar (.fixedArray (.uintN 128) size), .. } =>
              pure (#[← `(doElem| let $name:ident ←
                _root_.Verity.getFixedStorageArrayElement $field:ident $(natTerm size) $index:term)],
                locals.push (mkTypedLocal (toString name.getId) (.uintN 128)))
          | _ => pure (#[elem], locals)
      | `(term| getStorage $field:ident) =>
          match findStorageFieldRef? fields (toString field.getId) with
          | some { ty := .scalar .uint16, isTransient, packedBits := some (offset, width), .. } =>
              let read ← if isTransient then
                `(_root_.Verity.getPackedTransientStorage $field:ident $(natTerm offset) $(natTerm width))
              else
                `(_root_.Verity.getPackedStorage $field:ident $(natTerm offset) $(natTerm width))
              pure (#[← `(doElem| let $name:ident ← do
                let word ← $read:term
                pure (_root_.Verity.wordToUint16 word))],
                locals.push (mkTypedLocal (toString name.getId) .uint16))
          | some { ty := .scalar (.uintN bits), isTransient, packedBits := some (offset, width), .. } =>
              let bitsTerm := natTerm bits
              let read ← if isTransient then
                `(_root_.Verity.getPackedTransientStorage $field:ident $(natTerm offset) $(natTerm width))
              else
                `(_root_.Verity.getPackedStorage $field:ident $(natTerm offset) $(natTerm width))
              pure (#[← `(doElem| let $name:ident ← do
                let word ← $read:term
                pure (_root_.Verity.Core.UIntN.ofUint256 $bitsTerm word))],
                locals.push (mkTypedLocal (toString name.getId) (.uintN bits)))
          | some { isTransient := true, packedBits := some (offset, width), .. } =>
              let read ←
                `(_root_.Verity.getPackedTransientStorage $field:ident $(natTerm offset) $(natTerm width))
              pure (#[← `(doElem| let $name:ident ← $read:term)], locals)
          | some { packedBits := some (offset, width), .. } =>
              let read ←
                `(_root_.Verity.getPackedStorage $field:ident $(natTerm offset) $(natTerm width))
              pure (#[← `(doElem| let $name:ident ← $read:term)], locals)
          -- `Int256` fields are stored as raw words (`StorageSlot Uint256`).
          -- Reinterpret the word as `Int256` so that later checked arithmetic
          -- (`addPanic cur delta`, ...) resolves to the signed instance, as in
          -- the compilation model, instead of the unsigned one through the
          -- `Int256 → Uint256` coercion (G28).
          | some { ty := .scalar .int256, isTransient, packedBits := none, .. } =>
              let read ← if isTransient then
                `(_root_.Verity.getTransientStorage $field:ident)
              else
                `(_root_.Verity.getStorage $field:ident)
              pure (#[← `(doElem| let $name:ident ← do
                let word ← $read:term
                pure (_root_.Verity.Core.Int256.ofUint256 word))],
                locals.push (mkTypedLocal (toString name.getId) .int256))
          | some { isTransient := true, packedBits := none, .. } =>
              pure (#[← `(doElem| let $name:ident ← _root_.Verity.getTransientStorage $field:ident)], locals)
          | _ => pure (#[elem], locals)
      | `(term| getMappingN $field:ident $keys:term) =>
          -- Transient mapping chains read the EIP-1153 channel in the
          -- executable plane, matching `readFieldWord` in the model plane.
          match findStorageFieldRef? fields (toString field.getId) with
          | some { isTransient := true, .. } =>
              pure (#[← `(doElem| let $name:ident ←
                _root_.Contracts.getTransientMappingN $field:ident $keys:term)], locals)
          | _ => pure (#[elem], locals)
      | _ =>
          match ← typedInterfaceCallReturnType? externalDecls params locals rhs with
          | some retTy =>
              match typedDotCallSyntax? rhs with
              | some (target, methodName, argTerms) =>
                  let targetName ←
                    match stripParens target with
                    | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
                    | _ => pure ""
                  let some interfaceName := lookupInterfaceName? params locals targetName
                    | pure (#[elem], locals.push (mkTypedLocal (toString name.getId) retTy))
                  let extName := interfaceExternalName interfaceName methodName
                  let linked ← `(term| __verityTypedCall $target $(strTerm extName)
                    [ $[$argTerms],* ])
                  pure (#[← `(doElem| let $name:ident ← $linked:term)],
                    locals.push (mkTypedLocal (toString name.getId) retTy))
              | none =>
                  pure (#[elem], locals.push (mkTypedLocal (toString name.getId) retTy))
          | none =>
              match stripParens rhs with
              | `(term| tryExternalCall $extNameTerm:term $_args:term) =>
                  let extName := ← expectStringOrIdent extNameTerm
                  match externalDecls.find? (fun ext => ext.name == extName) with
                  | some ext =>
                      match ext.returnTys.toList with
                      | [] =>
                          pure (#[← `(doElem| let ($name:ident, _) ←
                            ($rhs : _root_.Verity.Contract (Bool × Unit)))],
                            locals.push (mkTypedLocal (toString name.getId) .bool))
                      | _ => pure (#[elem], locals)
                  | none => pure (#[elem], locals)
              | _ => pure (#[elem], locals)
  | `(doElem| let $pat:term ← $rhs:term) =>
      match tupleBinderNames? pat with
      | some _ =>
          match ← resolveTypedInterfaceCallEarly? fields #[] #[] externalDecls params locals rhs with
          | some (ext, target, args, some _, _) =>
              let linked ← `(term| __verityTypedCall $target $(strTerm ext.name)
                [ $[$args],* ])
              pure (#[← `(doElem| let $pat:term ← $linked:term)], locals)
          | _ =>
              match stripParens rhs with
              | `(term| tryExternalCall $name:term $_args:term) =>
                  let extName := ← expectStringOrIdent name
                  match externalDecls.find? (fun ext => ext.name == extName) with
                  | some ext =>
                      match ext.returnTys.toList with
                      | [retTy] =>
                          let retTyTerm ← contractValueTypeTerm retTy
                          pure (#[← `(doElem| let $pat:term ← ($rhs : _root_.Verity.Contract (Bool × $retTyTerm)))], locals)
                      | _ => pure (#[elem], locals)
                  | none => pure (#[elem], locals)
              | _ => pure (#[elem], locals)
      | none => pure (#[elem], locals)
  -- Loops run like the compiled Yul (`Compile.lean`, `Stmt.forEach`/`Stmt.forEachSetBit`):
  -- the bound is evaluated once, the body runs once per index the compiled loop visits, in
  -- the same order, threading the `let mut` locals the body reassigns (`loopExecutableDoElem`).
  | `(doElem| forEach $name:term $count:term $body:term) =>
      let loopIdent := mkIdent (Name.mkSimple (← expectStringOrIdent name))
      match stripParens body with
      | `(term| do $[$inner:doElem]*) =>
          let (inner, _) ← rewriteForEachExecutableDoElems fields externalDecls params locals inner
          let indices ← `(term| List.range (($count : Uint256)).val)
          pure (#[← loopExecutableDoElem loopIdent indices inner], locals)
      | _ => throwErrorAt body "forEach body must be a do block"
  | `(doElem| forEachSetBit $name:term $bitmap:term $body:term) =>
      let loopIdent := mkIdent (Name.mkSimple (← expectStringOrIdent name))
      match stripParens body with
      | `(term| do $[$inner:doElem]*) =>
          let (inner, _) ← rewriteForEachExecutableDoElems fields externalDecls params locals inner
          let indices ← `(term| _root_.Contracts.setBitsDesc ($bitmap : Uint256))
          pure (#[← loopExecutableDoElem loopIdent indices inner], locals)
      | _ => throwErrorAt body "forEachSetBit body must be a do block"
  | `(doElem| if $cond:term then $thenBranch:doSeq else $elseBranch:doSeq) =>
      let thenBranch ← rewriteForEachExecutableDoSeq fields externalDecls params locals thenBranch
      let elseBranch ← rewriteForEachExecutableDoSeq fields externalDecls params locals elseBranch
      pure (#[← `(doElem| if $cond then $thenBranch else $elseBranch)], locals)
  | `(doElem| if $cond:term then $thenBranch:doSeq) =>
      rewriteForEachExecutableDoElem fields externalDecls params locals
        (← `(doElem| if $cond:term then $thenBranch:doSeq else pure ()))
  | `(doElem| tryCatch $attempt:term $handler:term) =>
      let tryCatchFn := Lean.mkIdentFrom attempt `_root_.Contracts.tryCatchWord
      match stripParens handler with
      | `(term| fun $name:ident => do $[$catchElems:doElem]*) =>
          let (catchElems, _) ← rewriteForEachExecutableDoElems fields externalDecls params locals catchElems
          pure (#[← `(doElem| $tryCatchFn:ident $attempt (fun $name => do $[$catchElems:doElem]*))], locals)
      | `(term| do $[$catchElems:doElem]*) =>
          let (catchElems, _) ← rewriteForEachExecutableDoElems fields externalDecls params locals catchElems
          pure (#[← `(doElem| $tryCatchFn:ident $attempt (fun _ => do $[$catchElems:doElem]*))], locals)
      | _ =>
          throwErrorAt handler
            "tryCatch handler must be `fun _ => do ...` or a direct `do ...` block"
  | `(doElem| tryCall $attempt:term then $succ:term catch $err:ident => $fail:term) => do
      let failSeq ← rewriteRevertPayload err (← `(term| _root_.Verity.revertWith $err))
        (← expectDoBlock fail) (checkNoOtherUse := false)
      let succ ← rewriteForEachExecutableDoSeq fields externalDecls params locals (← expectDoBlock succ)
      let fail ← rewriteForEachExecutableDoSeq fields externalDecls params locals failSeq
      let attemptLean ←
        match stripParens attempt with
        | `(term| selfCall $fn:ident) =>
            `(term| _root_.Verity.Contract.selfCall ($fn:ident()))
        | `(term| selfCall $fn:ident($[$args:term],*)) =>
            `(term| _root_.Verity.Contract.selfCall ($fn:ident($[$args:term],*)))
        | _ => throwErrorAt err "`catch err =>` needs a `selfCall` attempt"
      pure (#[← `(doElem|
        _root_.Verity.Contract.tryWith $attemptLean
          (fun _ => do $succ)
          (fun $err => do $fail))], locals)
  | `(doElem| tryCall $attempt:term then $succ:term catch $fail:term) => do
      let succSeq ← expectDoBlock succ
      let failSeq ← expectDoBlock fail
      let succ ← rewriteForEachExecutableDoSeq fields externalDecls params locals succSeq
      let fail ← rewriteForEachExecutableDoSeq fields externalDecls params locals failSeq
      let attemptLean ←
        match stripParens attempt with
        | `(term| selfCall $fn:ident) =>
            -- Paren-call form so the executable adversary pass threads the
            -- call context into hops that make external calls.
            `(term| _root_.Verity.Contract.selfCall ($fn:ident()))
        | `(term| selfCall $fn:ident($[$args:term],*)) =>
            `(term| _root_.Verity.Contract.selfCall ($fn:ident($[$args:term],*)))
        | _ =>
            `(term| (pure $attempt : _root_.Verity.Contract Uint256))
      pure (#[← `(doElem|
        _root_.Verity.Contract.tryWith $attemptLean
          (fun _ => do $succ)
          (fun _ => do $fail))], locals)
  | `(doElem| unsafe $_reason:str do $body:doSeq) =>
      let body ← rewriteForEachExecutableDoSeq fields externalDecls params locals body
      pure (#[← `(doElem| do $body)], locals)
  | `(doElem| emit $eventName:term [ $[$args:term],* ]) =>
      if args.any (fun arg => (emitAbiLiteralItems? arg).isSome) then
        -- ABI literal arguments: record their encoding (`Contracts.emitEncoded`), typed by the
        -- event's parameter list the macro defines in the contract namespace.
        let evName ← expectStringOrIdent eventName
        let typesIdent := mkIdent (Name.mkSimple (eventParamTypesName evName))
        let mut encodedArgs : Array Term := #[]
        for (arg, idx) in args.zipIdx do
          if (emitAbiLiteralItems? arg).isSome then
            let lit ← executableEmitAbiLiteral arg
            encodedArgs := encodedArgs.push (← `(_root_.Contracts.EventArg.encoded
              (Compiler.CompilationModel.abiLitWords
                (List.getD $typesIdent $(Lean.quote idx) Compiler.CompilationModel.ParamType.uint256) $lit)))
          else
            encodedArgs := encodedArgs.push (← annotateExecutableLinkedCall? externalDecls arg)
        pure (#[← `(doElem| _root_.Contracts.emitEncoded $eventName [ $[$encodedArgs],* ])], locals)
      else
        let args ← args.mapM (annotateExecutableLinkedCall? externalDecls)
        pure (#[← `(doElem| emit $eventName [ $[$args],* ])], locals)
  | `(doElem| requireError $cond:term $errorName:ident($args,*)) =>
      let args ← args.getElems.mapM (annotateExecutableLinkedCall? externalDecls)
      pure (#[← `(doElem| requireError $cond $errorName:ident($args,*))], locals)
  | `(doElem| $stmt:term) =>
      if let some rewritten ← executableStorageWriteRewrite? fields stmt then
        return (#[rewritten], locals)
      -- a void typed interface call in statement position is compiler-only;
      -- drop it from the executable wrapper (it returns nothing to bind).
      match stripParens stmt with
      | `(term| setMemoryArrayElement $name:ident $index:term $value:term) =>
          pure (#[← `(doElem| $name:ident ←
            _root_.Contracts.setMemoryArrayElement $name:ident $index:term $value:term)], locals)
      | `(term| setStorageArrayElement $field:ident $index:term $value:term) =>
          match findStorageFieldRef? fields (toString field.getId) with
          | some { ty := .scalar (.fixedArray (.uintN 128) size), .. } =>
              pure (#[← `(doElem| _root_.Verity.setFixedStorageArrayElement
                $field:ident $(natTerm size) $index:term $value:term)], locals)
          | _ => pure (#[elem], locals)
      | `(term| setStorage $field:ident $value:term) =>
          match findStorageFieldRef? fields (toString field.getId) with
          | some { ty := .scalar (.uintN _bits), isTransient, packedBits := some (offset, width), .. } =>
              let valueTy ← inferPureExprType fields #[] #[] externalDecls params locals value
              let encoded ← if match valueTy with | .uintN _ => true | _ => false then
                `(_root_.Verity.Core.UIntN.toUint256 $value:term)
              else
                pure value
              let write ← if isTransient then
                `(_root_.Verity.setPackedTransientStorage
                  $field:ident $(natTerm offset) $(natTerm width) $encoded:term)
              else
                `(_root_.Verity.setPackedStorage
                  $field:ident $(natTerm offset) $(natTerm width) $encoded:term)
              pure (#[← `(doElem| $write:term)], locals)
          | some { isTransient := true, packedBits := some (offset, width), .. } =>
              pure (#[← `(doElem| _root_.Verity.setPackedTransientStorage
                $field:ident $(natTerm offset) $(natTerm width) $value:term)], locals)
          | some { packedBits := some (offset, width), .. } =>
              pure (#[← `(doElem| _root_.Verity.setPackedStorage
                $field:ident $(natTerm offset) $(natTerm width) $value:term)], locals)
          | some { isTransient := true, packedBits := none, .. } =>
              pure (#[← `(doElem| _root_.Verity.setTransientStorage $field:ident $value:term)], locals)
          | _ => pure (#[elem], locals)
      | `(term| setMappingN $field:ident $keys:term $value:term) =>
          match findStorageFieldRef? fields (toString field.getId) with
          | some { isTransient := true, .. } =>
              pure (#[← `(doElem| _root_.Contracts.setTransientMappingN
                $field:ident $keys:term $value:term)], locals)
          | _ => pure (#[elem], locals)
      | _ =>
          if (← isVoidTypedInterfaceCall? externalDecls params locals stmt) then
            match typedDotCallSyntax? stmt with
            | some (target, methodName, argTerms) =>
                let targetName ←
                  match stripParens target with
                  | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
                  | _ => pure ""
                let some interfaceName := lookupInterfaceName? params locals targetName
                  | pure (#[elem], locals)
                let extName := interfaceExternalName interfaceName methodName
                let linked ← `(term| __verityTypedEffect $target $(strTerm extName)
                  [ $[$argTerms],* ])
                pure (#[← `(doElem| $linked:term)], locals)
            | none => pure (#[elem], locals)
          else
            pure (#[elem], locals)
  | `(doElem| let $pat:term := $rhs:term) =>
      match tupleBinderNames? pat with
      | some names =>
          match ← structMembersExecutableReads? params locals names rhs with
          | some (reads, _) => pure (reads, locals)
          | none => pure (#[elem], locals)
      | none => pure (#[elem], locals)
  | `(doElem| return $value:term) =>
      let members? : Option Term :=
        match stripParens value with
        | `(term| structMembers $_field:term $_key:term $members:term) => some members
        | `(term| structMembers2 $_field:term $_key1:term $_key2:term $members:term) => some members
        | _ => none
      match members? with
      | some members =>
          let memberNames ← expectStringList members
          let names : Array (Option String) := memberNames.map (fun _ => none)
          match ← structMembersExecutableReads? params locals names value with
          | some (reads, idents) =>
              -- `(a, b, c)` is right-nested `(a, (b, c))`, matching `Tuple`.
              let mut result : Term ← `(term| $(idents.back!):ident)
              for ident in idents.pop.reverse do
                result ← `(term| ($ident:ident, $result:term))
              pure (reads.push (← `(doElem| return $result:term)), locals)
          | none => pure (#[elem], locals)
      | none => pure (#[elem], locals)
  | other =>
      pure (#[other], locals)
end

private def rewriteForEachExecutableBody (fields : Array StorageFieldDecl) (externalDecls : Array ExternalDecl) (params : Array ParamDecl) (body : Term) : CommandElabM Term := do
  match ← mutateWrittenMemoryArrays body with
  | `(term| do $[$elems:doElem]*) =>
      let (elems, _) ← rewriteForEachExecutableDoElems fields externalDecls params #[] elems
      `(do $[$elems:doElem]*)
  | _ => pure body

mutual
/-- Executable reads that revert like their compiled form: every `arrayElement v i` becomes
`(← arrayElementChecked v i)` (out of range), and every `mulDiv512Down a b c` /
`mulDiv512Up a b c` becomes `(← mulDiv512DownChecked a b c)` / `(← mulDiv512UpChecked a b c)`
(zero divisor or quotient overflow). An `if`-expression whose branch holds such a read becomes
a monadic `if` whose branches are their own `do` blocks, so the read is lifted inside the
taken branch only, not ahead of the whole `if`. Returns the rewritten syntax and whether it
contains a checked read. -/
private partial def checkExecutableRevertingReads (stx : Syntax) :
    CommandElabM (Syntax × Bool) := do
  let checked (name : Name) := mkIdentFrom stx name
  let mulDiv (fn : Name) (a b c : Syntax) : CommandElabM (Syntax × Bool) := do
    let (a, _) ← checkExecutableRevertingReads a
    let (b, _) ← checkExecutableRevertingReads b
    let (c, _) ← checkExecutableRevertingReads c
    pure ((← `(term| (← $(checked fn):ident $(⟨a⟩) $(⟨b⟩) $(⟨c⟩)))), true)
  match stx with
  | `(term| arrayElement $values:term $index:term) =>
      let (values, _) ← checkExecutableRevertingReads values
      let (index, _) ← checkExecutableRevertingReads index
      let fn := checked `_root_.Contracts.arrayElementChecked
      pure ((← `(term| (← $fn:ident $(⟨values⟩) $(⟨index⟩)))), true)
  | `(term| mulDiv512Down $a:term $b:term $c:term) =>
      mulDiv `_root_.Contracts.mulDiv512DownChecked a b c
  | `(term| mulDiv512Up $a:term $b:term $c:term) =>
      mulDiv `_root_.Contracts.mulDiv512UpChecked a b c
  | `(term| if $c:term then $a:term else $b:term) | `(term| ite $c:term $a:term $b:term) =>
      let (a', aChecked) ← checkExecutableRevertingReads a
      let (b', bChecked) ← checkExecutableRevertingReads b
      if aChecked || bChecked then
        let (c', _) ← checkExecutableRevertingReads c
        pure ((← `(term| (← if $(⟨c'⟩) then (do pure $(⟨a'⟩)) else (do pure $(⟨b'⟩))))), true)
      else
        checkExecutableRevertingReadsChildren stx
  | _ => checkExecutableRevertingReadsChildren stx

/-- `checkExecutableRevertingReads` on each child of `stx`. -/
private partial def checkExecutableRevertingReadsChildren (stx : Syntax) :
    CommandElabM (Syntax × Bool) := do
  match stx with
  | .node info kind args =>
      let mut out := #[]
      let mut anyChecked := false
      for arg in args do
        let (arg, argChecked) ← checkExecutableRevertingReads arg
        out := out.push arg
        anyChecked := anyChecked || argChecked
      pure (.node info kind out, anyChecked)
  | _ => pure (stx, false)
end

private def mkContractFnValue (params : Array ParamDecl) (body : Term) : CommandElabM Term := do
  let mut value ← injectTupleParamAliases params ⟨(← checkExecutableRevertingReads body).1⟩
  for param in params.reverse do
    let pid := param.ident
    value ← `(fun ($pid : $(← contractValueTypeTerm param.ty)) => $value)
  pure value

private def mkContractFnValueWithAdversary
    (adv : Ident) (params : Array ParamDecl) (body : Term) : CommandElabM Term := do
  let value ← mkContractFnValue params body
  `(fun ($adv : $(← executableCallContextTypeTerm)) => $value)

def translatedBodyOpensReentrancyWindow
    (stmtTerms : Array Term) : CommandElabM Bool := do
  let bodyTerm : Term ← `([ $[$stmtTerms],* ])
  liftTermElabM do
    let predicate : Term ← `($(bodyTerm).any Compiler.CompilationModel.stmtOpensReentrancyWindow)
    let expr ← Lean.Elab.Term.elabTermEnsuringType predicate (mkConst ``Bool)
    match ← Lean.Meta.withTransparency .all (Lean.Meta.whnf expr) with
    | .const ``Bool.true _ => pure true
    | .const ``Bool.false _ => pure false
    | _ => throwErrorAt bodyTerm
        "failed to reduce the translated reentrancy-window predicate"

def translatedBodyContainsExternalCall
    (stmtTerms : Array Term) : CommandElabM Bool := do
  let bodyTerm : Term ← `([ $[$stmtTerms],* ])
  liftTermElabM do
    let predicate : Term ←
      `($(bodyTerm).any Compiler.CompilationModel.stmtContainsExternalCall)
    let expr ← Lean.Elab.Term.elabTermEnsuringType predicate (mkConst ``Bool)
    match ← Lean.Meta.withTransparency .all (Lean.Meta.whnf expr) with
    | .const ``Bool.true _ => pure true
    | .const ``Bool.false _ => pure false
    | _ => throwErrorAt bodyTerm
        "failed to reduce the translated external-call predicate"

private partial def syntaxContainsCalldataRead (stx : Syntax) : Bool :=
  match stx with
  | `(term| calldatasize) | `(term| calldataload $_) => true
  | _ => stx.getArgs.any syntaxContainsCalldataRead

def translatedBodyContainsCalldataRead
    (stmtTerms : Array Term) : CommandElabM Bool := do
  if stmtTerms.any (fun t => syntaxContainsCalldataRead t.raw) then
    return true
  let bodyTerm : Term ← `([ $[$stmtTerms],* ])
  liftTermElabM do
    let predicate : Term ←
      `($(bodyTerm).any (fun s =>
        Compiler.CompilationModel.Stmt.anyDeep
          (fun
            | .letVar _ (.calldatasize) => true
            | .letVar _ (.calldataload _) => true
            | .assignVar _ (.calldatasize) => true
            | .assignVar _ (.calldataload _) => true
            | .setStorage _ (.calldatasize) => true
            | .setStorage _ (.calldataload _) => true
            | .ite (.calldatasize) _ _ => true
            | .ite (.calldataload _) _ _ => true
            | .return (.calldatasize) => true
            | .return (.calldataload _) => true
            | _ => false)
          s))
    let expr ← Lean.Elab.Term.elabTermEnsuringType predicate (mkConst ``Bool)
    match ← Lean.Meta.withTransparency .all (Lean.Meta.whnf expr) with
    | .const ``Bool.true _ => pure true
    | .const ``Bool.false _ => pure false
    | _ =>
        -- Syntax walk already ran; if the model predicate does not reduce,
        -- keep the conservative syntax result (false here).
        pure false

/-- Whether a parameter reserves `name` in the lowered function namespace.
Tuple parameters synthesize aliases such as `config_0` for their components. -/
private def paramReservesName (param : ParamDecl) (name : String) : Bool :=
  param.name == name || match param.ty with
    | .tuple elemTys => (elemTys.toArray.zipIdx).any fun (_, idx) =>
        s!"{param.name}_{idx}" == name
    | _ => false

private def identEndsWithSuffix (name : Name) (suffix : String) : Bool :=
  let s := toString name
  s == suffix || s.endsWith ("." ++ suffix)

private partial def syntaxEndsWithSuffix (stx : Syntax) (suffix : String) : Bool :=
  match stx with
  | .ident _ _ name _ => identEndsWithSuffix name suffix
  | .node _ kind args =>
      if kind == ``Lean.Parser.Term.proj && args.size >= 3 then
        syntaxEndsWithSuffix args[2]! suffix
      else if args.isEmpty then
        false
      else
        syntaxEndsWithSuffix args.back! suffix
  | _ => false

private def selfCallCallee? (t : Term) : CommandElabM (Option (Ident × Array Term)) := do
  let calleeFrom (inner : Term) : CommandElabM (Option (Ident × Array Term)) := do
    match stripParens inner with
    | `(term| $fn:ident) => pure (some (fn, #[]))
    | `(term| $fn:ident()) => pure (some (fn, #[]))
    | `(term| $fn:ident($[$args:term],*)) => pure (some (fn, args))
    | `(term| $fn:ident $args:term*) => pure (some (fn, args))
    | _ => pure none
  match t with
  | `(term| selfCall $fn:ident) => pure (some (fn, #[]))
  | `(term| selfCall $fn:ident($[$args:term],*)) => pure (some (fn, args))
  | `(term| _root_.Verity.Contract.selfCall $inner:term) => calleeFrom inner
  | `(term| Verity.Contract.selfCall $inner:term) => calleeFrom inner
  | `(term| Contract.selfCall $inner:term) => calleeFrom inner
  | `(term| $name:ident $inner:term) =>
      if identEndsWithSuffix name.getId "selfCall" then
        calleeFrom inner
      else
        pure none
  | `(term| $name:ident($[$args:term],*)) =>
      if identEndsWithSuffix name.getId "selfCall" && args.size == 1 then
        calleeFrom ⟨args[0]!.raw⟩
      else
        pure none
  | _ =>
      match t.raw with
      | .node _ kind args =>
          if kind == ``Lean.Parser.Term.app && args.size >= 2 &&
              syntaxEndsWithSuffix args[0]! "selfCall" then
            calleeFrom ⟨args[1]!⟩
          else
            pure none
      | _ => pure none

private partial def syntaxCallsAnyHelper
    (helpers : Array FunctionDecl)
    (targetHelpers : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array String := #[])
    (stx : Syntax) : CommandElabM Bool := do
  let isShadowed (name : String) : Bool :=
    params.any (fun p => paramReservesName p name) || locals.contains name
  let helperMatchesName (h : FunctionDecl) (name : String) : Bool :=
    h.name == name || toString h.ident.getId == name
  let matchesTargetCall (name : String) (arity : Nat) : Bool :=
    targetHelpers.any (fun h => helperMatchesName h name && h.params.size == arity)
  let matchesBareTarget (name : String) : Bool :=
    !isShadowed name && matchesTargetCall name 0
  let doElemBoundNames (elem : TSyntax `doElem) : CommandElabM (Array String) := do
    if elem.raw.getKind == `Lean.Parser.Term.doLet then
      let binder := elem.raw[3][0][0]
      match binder with
      | .ident _ raw _ _ => pure #[raw.toString]
      | .node _ `Lean.Parser.Term.letId #[.ident _ raw _ _] => pure #[raw.toString]
      | _ => pure <| (tupleBinderNames? binder).getD #[] |>.filterMap id
    else if elem.raw.getKind == `Lean.Parser.Term.doLetArrow then
      let binder := elem.raw[3][0]
      match binder with
      | .ident _ raw _ _ => pure #[raw.toString]
      | .node _ `Lean.Parser.Term.letId #[.ident _ raw _ _] => pure #[raw.toString]
      | _ => pure <| (tupleBinderNames? binder).getD #[] |>.filterMap id
    else
      match elem with
      | `(doElem| ecmBind $names:term $_module:term $_args:term) =>
          (try expectStringList names catch _ => pure #[])
      | `(doElem| $stmt:term) =>
          match stripParens stmt with
          | `(term| externalCallBind $names:term $_fnName:term $_args:term) =>
              (try expectStringList names catch _ => pure #[])
          | `(term| tryExternalCallBind $successVar:term $names:term $_fnName:term $_args:term) =>
              let s ← (try pure #[← expectStringOrIdent successVar] catch _ => pure #[])
              let ns ← (try expectStringList names catch _ => pure #[])
              pure (s ++ ns)
          | _ => pure #[]
      | _ => pure #[]
  let scanDoElem (scope : Array String) (elem : TSyntax `doElem) : CommandElabM Bool := do
    let goWith (sc : Array String) (node : Syntax) :=
      syntaxCallsAnyHelper helpers targetHelpers params sc node
    if elem.raw.getKind == `Lean.Parser.Term.doLet then
      let patDecl := elem.raw[3][0]
      if patDecl.getNumArgs >= 5 then
        goWith scope patDecl[4]
      else
        goWith scope elem.raw
    else if elem.raw.getKind == `Lean.Parser.Term.doLetArrow then
      let patDecl := elem.raw[3]
      if patDecl.getNumArgs >= 4 && patDecl[3].getNumArgs >= 1 then
        goWith scope patDecl[3][0]
      else
        goWith scope elem.raw
    else
      match elem with
      | `(doElem| $name:ident := $rhs:term)
      | `(doElem| $name:ident ← $rhs:term) =>
          let _ := name
          goWith scope rhs.raw
      | `(doElem| forEach $name:term $count:term $body:term) =>
          if ← goWith scope count.raw then
            pure true
          else
            let loopVar ← (try pure #[← expectStringOrIdent name] catch _ => pure #[])
            goWith (scope ++ loopVar) body.raw
      | `(doElem| forEachSetBit $name:term $bitmap:term $body:term) =>
          if ← goWith scope bitmap.raw then
            pure true
          else
            let loopVar ← (try pure #[← expectStringOrIdent name] catch _ => pure #[])
            goWith (scope ++ loopVar) body.raw
      | `(doElem| ecmBind $_names:term $module:term $args:term) =>
          if ← goWith scope module.raw then pure true else goWith scope args.raw
      | `(doElem| tryCatch $attempt:term $handler:term) =>
          if ← goWith scope attempt.raw then
            pure true
          else
            match stripParens handler with
            | `(term| fun $name:ident => $body:term) =>
                goWith (scope.push (toString name.getId)) body.raw
            | _ => goWith scope handler.raw
      | `(doElem| $stmt:term) =>
          match stripParens stmt with
          | `(term| externalCallBind $_names:term $_fnName:term $args:term)
          | `(term| tryExternalCallBind $_successVar:term $_names:term $_fnName:term $args:term) =>
              goWith scope args.raw
          | _ => goWith scope stmt.raw
      | _ => goWith scope elem.raw
  let isProjectionFieldSyntax (kind : SyntaxNodeKind) : Bool :=
    kind == `Lean.Parser.Term.proj || kind == `fieldIdx
  match stx with
  | `(doSeq| $[$elems:doElem]*) =>
      let mut scope := locals
      for elem in elems do
        if ← scanDoElem scope elem then
          return true
        scope := scope ++ (← doElemBoundNames elem)
      pure false
  | `(term| fun $name:ident => $body:term) =>
      syntaxCallsAnyHelper helpers targetHelpers params (locals.push (toString name.getId)) body.raw
  | `(term| selfCall $name:ident) =>
      let fnName := name.getId.toString
      pure (matchesTargetCall fnName 0)
  | `(term| selfCall $name:ident($[$args:term],*)) =>
      let fnName := name.getId.toString
      let normArgs :=
        SSADesugar.normalizeZeroArgHelperArgs helpers fnName (args.map fun a => (⟨a.raw⟩ : Term))
      if matchesTargetCall fnName normArgs.size then
        pure true
      else
        args.anyM (fun term => syntaxCallsAnyHelper helpers targetHelpers params locals term.raw)
  | `(term| $name:ident($[$args:term],*)) =>
      let asTerm : Term := ⟨stx⟩
      if let some (selfFn, selfArgs) := (← selfCallCallee? asTerm) then
        let fnName := selfFn.getId.toString
        let normArgs := SSADesugar.normalizeZeroArgHelperArgs helpers fnName selfArgs
        if matchesTargetCall fnName normArgs.size then
          pure true
        else
          selfArgs.anyM (fun term => syntaxCallsAnyHelper helpers targetHelpers params locals term.raw)
      else
        let fnName := name.getId.toString
        let normArgs :=
          SSADesugar.normalizeZeroArgHelperArgs helpers fnName (args.map fun a => (⟨a.raw⟩ : Term))
        if matchesTargetCall fnName normArgs.size then pure true
        else args.anyM (fun term => syntaxCallsAnyHelper helpers targetHelpers params locals term.raw)
  | `(term| $name:ident $args:term*) =>
      let asTerm : Term := ⟨stx⟩
      if let some (selfFn, selfArgs) := (← selfCallCallee? asTerm) then
        let fnName := selfFn.getId.toString
        let normArgs := SSADesugar.normalizeZeroArgHelperArgs helpers fnName selfArgs
        if matchesTargetCall fnName normArgs.size then
          pure true
        else
          selfArgs.anyM (fun term => syntaxCallsAnyHelper helpers targetHelpers params locals term.raw)
      else
        let fnName := name.getId.toString
        let normArgs :=
          SSADesugar.normalizeZeroArgHelperArgs helpers fnName (args.map fun a => (⟨a.raw⟩ : Term))
        if matchesTargetCall fnName normArgs.size then pure true
        else args.anyM (fun term => syntaxCallsAnyHelper helpers targetHelpers params locals term.raw)
  | `(term| $name:ident) =>
      pure (matchesBareTarget name.getId.toString)
  | _ =>
      if isProjectionFieldSyntax stx.getKind && stx.getNumArgs >= 1 then
        syntaxCallsAnyHelper helpers targetHelpers params locals stx[0]
      else if stx.getKind == ``Lean.Parser.Term.structInstField then
        if stx.getNumArgs >= 2 then do
          let lvalHasHelper ←
            if stx[0].getNumArgs >= 2 then
              syntaxCallsAnyHelper helpers targetHelpers params locals stx[0][1]
            else
              pure false
          if lvalHasHelper then
            pure true
          else if stx[1].getNumArgs == 0 then
            syntaxCallsAnyHelper helpers targetHelpers params locals stx[0]
          else
            syntaxCallsAnyHelper helpers targetHelpers params locals stx[1]
        else
          pure false
      else do
        if stx.getKind == ``Lean.Parser.Term.app then
          let asTerm : Term := ⟨stx⟩
          if let some (selfFn, selfArgs) := (← selfCallCallee? asTerm) then
            let fnName := selfFn.getId.toString
            let normArgs := SSADesugar.normalizeZeroArgHelperArgs helpers fnName selfArgs
            if matchesTargetCall fnName normArgs.size then
              return true
            else
              return ← selfArgs.anyM (fun term =>
                syntaxCallsAnyHelper helpers targetHelpers params locals term.raw)
        stx.getArgs.anyM (syntaxCallsAnyHelper helpers targetHelpers params locals)

private def linkedExternalSiteId (externalDecls : Array ExternalDecl) (name : String) : Nat :=
  (externalDecls.findIdx? (fun ext => ext.name == name)).getD 0

private def flattenedExternalArity (ext : ExternalDecl) : CommandElabM Nat := do
  match ext.returnTys.toList with
  | [] => pure 0
  | [ty] =>
      match staticAbiWordCount? ty with
      | some n => pure n
      | none =>
          let names ← flattenExternalResultNames "result" ty
          pure names.length
  | tys =>
      let mut total := 0
      for ty in tys do
        match staticAbiWordCount? ty with
        | some n => total := total + n
        | none =>
            let names ← flattenExternalResultNames "result" ty
            total := total + names.length
      pure total

private def executableLinkedArgWords (arg : Term) (ty : ValueType) : CommandElabM Term := do
  match ty with
  | .fixedArray elemTy _ =>
      let value ← Lean.Elab.Term.mkFreshIdent (mkIdent `_fixedElem).raw
      let valueTerm : Term := ⟨value.raw⟩
      let elemWords ← executableLinkedArgWords valueTerm elemTy
      `(term| ($arg).toList.flatMap (fun $value => $elemWords))
  | _ =>
      if externalCallDynamicArgSupported ty then
        `(externalDynamicArgWords $arg)
      else
        `(ExternalArg.toWords $arg)

/-- Keep executable ECM request keys aligned with `expectEcmExprList`: a direct
dynamic source parameter denotes its synthetic calldata offset and length, not
the value-oriented `ExternalArg` length-and-contents journal encoding. -/
private def executableEcmArgWords
    (params : Array ParamDecl) (arg : Term) : CommandElabM Term := do
  match directParamNameWithType? params arg with
  | some (_, ty) =>
      if externalCallDynamicArgSupported ty then
        `(externalDynamicArgWords $arg)
      else
        `(ExternalArg.toWords $arg)
  | none => `(ExternalArg.toWords $arg)

private partial def executableExternalResultDecoder (ty : ValueType) : CommandElabM Term := do
  match ty with
  | .fixedArray elemTy size =>
      let elemDecoder ← executableExternalResultDecoder elemTy
      let width := (staticAbiWordCount? elemTy).getD 1
      `(term| fun words : List Uint256 =>
        (List.range $(natTerm size)).toArray.map fun i =>
          $elemDecoder ((words.drop (i * $(natTerm width))).take $(natTerm width)))
  | .tuple tys =>
      let rec decodeTuple (rest : List ValueType) (offset : Nat) : CommandElabM Term := do
        match rest with
        | [] => `(term| ())
        | [last] =>
            let decoder ← executableExternalResultDecoder last
            `(term| $decoder (words.drop $(natTerm offset)))
        | head :: tail =>
            let decoder ← executableExternalResultDecoder head
            let width := (staticAbiWordCount? head).getD 1
            let decodedTail ← decodeTuple tail (offset + width)
            `(term| ($decoder ((words.drop $(natTerm offset)).take $(natTerm width)), $decodedTail))
      let decoded ← decodeTuple tys 0
      `(term| fun words : List Uint256 => $decoded)
  | .struct name fields =>
      let structId := mkIdent (Name.mkSimple name)
      let mut offset := 0
      let mut fieldIds : Array Ident := #[]
      let mut values : Array Term := #[]
      for (fieldName, fieldTy) in fields do
        let decoder ← executableExternalResultDecoder fieldTy
        let width := (staticAbiWordCount? fieldTy).getD 1
        fieldIds := fieldIds.push (mkIdent (Name.mkSimple fieldName))
        values := values.push (← `(term|
          $decoder ((words.drop $(natTerm offset)).take $(natTerm width))))
        offset := offset + width
      `(term| fun words : List Uint256 =>
        (show $structId from { $[$fieldIds:ident := $values:term],* }))
  | .newtype _ baseTy => executableExternalResultDecoder baseTy
  | _ => `(term| fun words : List Uint256 => ExternalResult.fromWords words)

private def executableExternalResultValidator (ty : ValueType) : CommandElabM Term := do
  match ty with
  | .bool =>
      `(term| fun words : List Uint256 => decide ((words.head?.getD 0).val < 2))
  | .address =>
      `(term| fun words : List Uint256 => decide ((words.head?.getD 0).val < 2 ^ 160))
  | .uint8 =>
      `(term| fun words : List Uint256 => decide ((words.head?.getD 0).val < 256))
  | .uint16 =>
      `(term| fun words : List Uint256 => decide ((words.head?.getD 0).val < 65536))
  | .uintN bits =>
      if bits < 256 then
        `(term| fun words : List Uint256 => decide ((words.head?.getD 0).val < 2 ^ $(natTerm bits)))
      else
        `(term| fun _ : List Uint256 => true)
  | .intN bits =>
      if bits > 0 && bits < 256 then
        `(term| fun words : List Uint256 =>
          let w := words.head?.getD 0
          (Verity.Core.IntN.ofUint256 $(natTerm bits) w).toUint256 == w)
      else
        `(term| fun _ : List Uint256 => true)
  | .bytesN bytes =>
      if bytes < 32 then
        `(term| fun words : List Uint256 =>
          let w := words.head?.getD 0
          (Verity.Core.BytesN.ofUint256 $(natTerm bytes) w).toUint256 == w)
      else
        `(term| fun _ : List Uint256 => true)
  | .enum _ memberCount =>
      `(term| fun words : List Uint256 => decide ((words.head?.getD 0).val < $(natTerm memberCount)))
  | .fixedArray elemTy size =>
      let elemValidator ← executableExternalResultValidator elemTy
      let width := (staticAbiWordCount? elemTy).getD 1
      `(term| fun words : List Uint256 =>
        (List.range $(natTerm size)).all fun i =>
          $elemValidator ((words.drop (i * $(natTerm width))).take $(natTerm width)))
  | .tuple tys =>
      let mut checks : Array Term := #[]
      let mut offset := 0
      for elemTy in tys do
        let validator ← executableExternalResultValidator elemTy
        let width := (staticAbiWordCount? elemTy).getD 1
        checks := checks.push (← `(term|
          $validator ((words.drop $(natTerm offset)).take $(natTerm width))))
        offset := offset + width
      let combined ← checks.foldrM (fun c acc => `(term| $c && $acc)) (← `(term| true))
      `(term| fun words : List Uint256 => $combined)
  | .struct _ fields =>
      let mut checks : Array Term := #[]
      let mut offset := 0
      for field in fields do
        let validator ← executableExternalResultValidator field.2
        let width := (staticAbiWordCount? field.2).getD 1
        checks := checks.push (← `(term|
          $validator ((words.drop $(natTerm offset)).take $(natTerm width))))
        offset := offset + width
      let combined ← checks.foldrM (fun c acc => `(term| $c && $acc)) (← `(term| true))
      `(term| fun words : List Uint256 => $combined)
  | .newtype _ baseTy => executableExternalResultValidator baseTy
  | _ => `(term| fun _ : List Uint256 => true)
termination_by sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have hmem := List.sizeOf_lt_of_mem ‹_›; omega)
    | (have hmem := List.sizeOf_lt_of_mem ‹_›
       have hsnd : sizeOf field.2 < sizeOf field := by cases field; simp; omega
       omega)

private def withDeclaredExternalResultDecoder
    (ext : ExternalDecl) (resultTy body : Term) : CommandElabM Term := do
  let sourceTy := match ext.returnTys.toList with
    | [] => ValueType.unit
    | [ty] => ty
    | tys => .tuple tys
  let decoder ← executableExternalResultDecoder sourceTy
  let validator ← executableExternalResultValidator sourceTy
  let width ← flattenedExternalArity ext
  `(term| letI : ExternalResult $resultTy :=
      { wordCount := $(natTerm width)
        fromWord := fun value => $decoder [value]
        fromWords := $decoder
        validWords := $validator }
    $body)

private def externalReturnTypeTerm (ext : ExternalDecl) : CommandElabM Term := do
  let tys ← ext.returnTys.mapM contractValueTypeTerm
  let rec tupleType : List Term → CommandElabM Term
    | [] => `(Unit)
    | [ty] => pure ty
    | ty :: rest => do
        let tail ← tupleType rest
        `($ty × $tail)
  tupleType tys.toList

private def helperCallWithAdv (name : Ident) (args : Array Term) (adv : Term) : CommandElabM Term := do
  let mut app : Term := ⟨name.raw⟩
  app ← `(term| $app $adv)
  for arg in args do
    app ← `(term| $app $arg)
  pure app

private def helperCall (name : Ident) (args : Array Term) : CommandElabM Term := do
  let mut app : Term := ⟨name.raw⟩
  for arg in args do
    app ← `(term| $app $arg)
  pure app

/-- Resolve a generated callee constant the same way Lean resolves the name
    at the use site (current namespace, then the global name table). -/
private def resolveCalleeConstant? (n : Name) : CommandElabM (Option ConstantInfo) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let mut candidates : Array Name := #[ns ++ n, n]
  for (resolved, rest) in (← resolveGlobalName n) do
    if rest.isEmpty then
      candidates := candidates.push resolved
  for cand in candidates do
    if let some info := env.find? cand then
      return some info
  return none

private def qualifyShadowedLocalHelperIdent
    (params : Array ParamDecl) (locals : Array TypedLocal) (target : Ident) :
    CommandElabM Ident := do
  let targetStr := toString target.getId
  let shadowed :=
    params.any (fun p => paramReservesName p targetStr) ||
      locals.any (fun entry => entry.name == targetStr)
  if !shadowed then
    return target
  let ns ← getCurrNamespace
  if ns.isAnonymous then
    return mkIdentFrom target (SSADesugar.qualifyRootName target.getId)
  let env ← getEnv
  let currentNsConst := ns ++ target.getId
  if env.contains currentNsConst then
    return mkIdentFrom target (SSADesugar.qualifyRootName currentNsConst)
  match (← resolveCalleeConstant? target.getId) with
  | some info =>
      return mkIdentFrom target (SSADesugar.qualifyRootName info.name)
  | none =>
      return mkIdentFrom target (SSADesugar.qualifyRootName currentNsConst)

private def threadHelperApp?
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (helpers : Array FunctionDecl) (adversarialHelpers : Array FunctionDecl)
    (registryOnlyHelpers : Array FunctionDecl)
    (params : Array ParamDecl) (locals : Array TypedLocal)
    (name : Ident) (args : Array Term)
    (adv : Term)
    (originalArgsForOverload : Option (Array Term) := none)
    (keepPublicGuard : Bool := false) : CommandElabM (Option Term) := do
  let rawName := toString name.getId
  let args := SSADesugar.normalizeZeroArgHelperArgs helpers rawName args
  let matchesHelper := fun (fn : FunctionDecl) =>
    (fn.name == rawName || fn.ident.getId == name.getId ||
      rawName.endsWith ("." ++ fn.name)) &&
      fn.params.size == args.size
  let matchesExactHelper := fun (fn : FunctionDecl) =>
    (fn.name == rawName || fn.ident.getId == name.getId) &&
      fn.params.size == args.size
  let exactCandidates := helpers.filter matchesExactHelper
  let helper? ←
    if exactCandidates.size <= 1 then
      pure (exactCandidates[0]? <|> helpers.find? matchesHelper)
    else
      let resolveArgs :=
        SSADesugar.normalizeZeroArgHelperArgs helpers rawName
          (originalArgsForOverload.getD args)
      let app ← helperCall name resolveArgs
      try
        pure ((← resolveLocalFunctionApp? fields constDecls immutableDecls externalDecls
          helpers params locals app).map (·.1))
      catch _ =>
        -- Validation reports ill-typed or ambiguous calls. If local binders keep
        -- the argument types unavailable here, leave the original call intact
        -- instead of selecting an overload by declaration order.
        pure none
  match helper? with
  | some helper =>
      if !matchesExactHelper helper then
        -- A qualified application whose suffix happens to match a local helper
        -- is not a local helper call.  Leave it to the recursive traversal so
        -- linked calls nested in its arguments still receive the adversary.
        return none
      -- `registryOnlyHelpers` is the set that must be called as `_registry`
      -- / `_registry_unguarded`. Public bodies pass `#[]`; registry bodies pass
      -- every adversarial helper, including window-opening ones, so a nested
      -- `hop` stays on the registry path (live calldata, `_registry` callees).
      -- Same-contract `selfCall` is a public CALL: compiled dispatch still
      -- runs the nonReentrant tload prologue, so hops keep the guarded
      -- `*_registry` / public path rather than `*_unguarded`.
      let registryOnly := registryOnlyHelpers.any (fun candidate =>
        functionSignatureKey candidate == functionSignatureKey helper)
      let rawTarget ←
        if keepPublicGuard then
          if registryOnly then
            mkSuffixedIdent helper.ident "_registry"
          else
            pure helper.ident
        else if registryOnly && helper.nonReentrantLock.isSome && helper.reentrancyTrusted then
          mkSuffixedIdent helper.ident "_registry_unguarded"
        else if registryOnly then
          mkSuffixedIdent helper.ident "_registry"
        else if helper.nonReentrantLock.isSome && helper.reentrancyTrusted &&
            matchesExactHelper helper then
          mkSuffixedIdent helper.ident "_unguarded"
        else
          pure helper.ident
      let target ← qualifyShadowedLocalHelperIdent params locals rawTarget
      let targetChanged := target.getId != name.getId
      if matchesExactHelper helper &&
          (adversarialHelpers.any (fun candidate =>
              functionSignatureKey candidate == functionSignatureKey helper) ||
            registryOnly) then
        some <$> helperCallWithAdv target args adv
      else if helper.nonReentrantLock.isSome && helper.reentrancyTrusted then
        some <$> helperCall target args
      else if helper.params.isEmpty then
        some <$> helperCall target #[]
      else if targetChanged then
        some <$> helperCall target args
      else
        pure none
  | none => pure none

/-- Resolve a `linked_contracts` binding for an executable typed call.
    1. A receiver whose name matches a binding of this interface uses it.
    2. Otherwise the interface's bindings decide (runtime-target dispatch):
       - one binding, or several bindings that all resolve to the same callee
         contract: that callee's body runs in `Contract.hopCall` /
         `hopCallView` at the call's runtime target address, so storage is
         namespaced per target (two tokens of one contract type stay
         distinct);
       - several bindings that are all `deferred`: the deferred lowering
         (ABI call answered by the threaded context, whose `withLinks` /
         `withViewLinks` responders are keyed by the runtime target);
       - several bindings to different callees, or a mix of named and
         `deferred` bindings (G25): elaboration fails closed. Name the
         receiver after a binding, or bind every such interface as
         `deferred` and dispatch per target in the proof.
    Unbound interfaces return `none` (adversary-oracle path). -/
private def lookupLinkedBinding?
    (linked : Array LinkedContractDecl) (targetName : String) (extName : String) :
    CommandElabM (Option LinkedContractDecl) := do
  match extName.splitOn "." with
  | [] => return none
  | iface :: _ =>
      if let some b := linked.find? (fun b => b.name == targetName && b.interfaceName == iface) then
        return some b
      let ifaceBindings := linked.filter (fun b => b.interfaceName == iface)
      let some first := ifaceBindings[0]? | return none
      if ifaceBindings.size == 1 then return some first
      if ifaceBindings.all (·.isDeferred) then return some first
      let calleeKey (b : LinkedContractDecl) : Name :=
        if b.calleeResolvedName.isAnonymous then b.calleeIdent.getId else b.calleeResolvedName
      if ifaceBindings.all (fun b => !b.isDeferred && calleeKey b == calleeKey first) then
        return some first
      let described := ifaceBindings.toList.map fun b =>
        if b.isDeferred then s!"{b.name} := deferred" else s!"{b.name} := {b.calleeName}"
      let receiver := if targetName.isEmpty then "a computed receiver" else s!"receiver '{targetName}'"
      throwError s!"linked_contracts: typed call '{extName}' on {receiver} is ambiguous: interface '{iface}' is bound to different contracts ({", ".intercalate described}). Name the receiver after one binding, or bind every '{iface}' binding as `deferred` and answer the calls per runtime target with `ExecutableCallContext.withLinks` (G25)"

private partial def exprIsExecutableCallContext (ty : Expr) : Bool :=
  match ty.consumeMData with
  | .const n _ =>
    match n with
    | .str _ "ExecutableCallContext" => true
    | _ => false
  | .app f _ => exprIsExecutableCallContext f
  | _ => false

/-- Generated functions that consult the adversary take `ExecutableCallContext`
    as the first explicit binder (`mkContractFnTypeWithAdversary`). Skip implicit
    binders so universe/instance prefixes cannot hide that head. -/
private partial def forallHeadIsExecutableCallContext (ty : Expr) : Bool :=
  match ty.consumeMData with
  | .forallE _ binderTy body bi =>
    if bi.isExplicit then
      exprIsExecutableCallContext binderTy
    else
      forallHeadIsExecutableCallContext body
  | _ => false

/-- True when the already-elaborated callee `def` takes the executable call
    context. Bound hops must forward the caller's context in that case; callees
    that do not consult the adversary keep the ctx-free `hopCall` body. -/
def constantTakesExecutableCallContext (n : Name) : CommandElabM Bool := do
  match ← resolveCalleeConstant? n with
  | some info => pure (forallHeadIsExecutableCallContext info.type)
  | none => pure false

/-- Storage shapes a public state-variable getter can read (G23). -/
private inductive GetterStorageShape where
  | word
  | address
  | mapAddress
  | mapUint
  | map2Address

/-- If `n` names a generated `Verity.StorageSlot α` constant, classify `α`.
    `some none` means a storage field of an unsupported shape. -/
private def storageSlotGetterShape? (n : Name) :
    CommandElabM (Option (Option GetterStorageShape × Expr)) := do
  let some info ← resolveCalleeConstant? n | return none
  liftTermElabM do
    let ty ← Lean.Meta.whnfR info.type
    unless ty.getAppFn.isConstOf `Verity.StorageSlot && ty.getAppNumArgs == 1 do
      return none
    let inner := ty.appArg!
    let u256 := mkConst `Verity.Core.Uint256
    let addr := mkConst `Verity.Core.Address
    let candidates : List (GetterStorageShape × Expr) :=
      [(.word, u256), (.address, addr),
       (.mapAddress, mkForall `k .default addr u256),
       (.mapUint, mkForall `k .default u256 u256),
       (.map2Address, mkForall `k .default addr (mkForall `k2 .default addr u256))]
    for (shape, candidate) in candidates do
      if ← Lean.Meta.isDefEq inner candidate then
        return some (some shape, inner)
    return some (none, inner)

/-- Lower a bound typed call whose method names a public storage field of the
    callee (Solidity auto-generated getter, G23) to a typed storage read of
    that field in the callee's frame. Bool getters read the 0/1 storage word
    and return `word != 0`, the same decoding `ExternalResult Bool` applies to
    an ABI return word. -/
private def storageGetterBodyTerm (binding : LinkedContractDecl) (method : String)
    (fieldIdent : Ident) (shape? : Option GetterStorageShape) (innerTy : Expr)
    (args : Array Term) (returnTys : Array ValueType) : CommandElabM Term := do
  let fieldLabel := s!"{binding.calleeName}.{method}"
  let fail {α : Type} (why : String) : CommandElabM α := do
    let tyFmt ← liftTermElabM (Lean.Meta.ppExpr innerTy)
    throwError s!"linked_contracts '{binding.name}': '{fieldLabel}' is a storage field of type `StorageSlot ({tyFmt})`; {why}"
  if let some field := binding.calleeFields.find? (fun f => f.name == method) then
    if field.isTransient then
      fail "transient fields have no public getter"
    if field.packedBits.isSome then
      fail "packed storage fields are not supported as getter hop targets"
    match field.ty with
    | .scalar .uint256 | .scalar .address | .mappingAddressToUint256
    | .mappingUintToUint256 | .mapping2AddressToAddressToUint256 => pure ()
    | _ => fail "only Uint256/Address scalars and Uint256-valued Address/Uint256 mappings are supported as getter hop targets"
  let some shape := shape?
    | fail "only Uint256/Address scalars and Uint256-valued Address/Uint256 mappings are supported as getter hop targets"
  let retTy ← match returnTys.toList with
    | [ty] => pure ty
    | _ => fail "a getter hop target must declare exactly one return value"
  let expectArgs (n : Nat) : CommandElabM Unit := do
    unless args.size == n do
      fail s!"its getter takes {n} argument(s), got {args.size}"
  let wordRead (read : Term) : CommandElabM Term := do
    match retTy with
    | .uint256 => pure read
    | .bool =>
        `(term| _root_.Verity.bind $read
            (fun (__verity_getter_word : _root_.Verity.Uint256) =>
              _root_.Verity.pure (__verity_getter_word != 0)))
    | other => fail s!"interface return type {renderValueType other} does not match a Uint256 word getter (expected Uint256 or Bool)"
  match shape with
  | .word =>
      expectArgs 0
      wordRead (← `(term| _root_.Verity.getStorage $fieldIdent))
  | .address =>
      expectArgs 0
      unless retTy == .address do
        fail s!"interface return type {renderValueType retTy} does not match an Address getter"
      `(term| _root_.Verity.getStorageAddr $fieldIdent)
  | .mapAddress =>
      expectArgs 1
      wordRead (← `(term| _root_.Verity.getMapping $fieldIdent $(args[0]!)))
  | .mapUint =>
      expectArgs 1
      wordRead (← `(term| _root_.Verity.getMappingUint $fieldIdent $(args[0]!)))
  | .map2Address =>
      expectArgs 2
      wordRead (← `(term| _root_.Verity.getMapping2 $fieldIdent $(args[0]!) $(args[1]!)))

/-- Method component of a typed external name `"IFace.method"`. -/
private def typedExternalMethodName (extName : String) : String :=
  match extName.splitOn "." with
  | _iface :: m :: _ => m
  | _ => extName

/-- Generated callee constant a bound typed call resolves to
    (`<callee>.<method>`: a `Contract` function or, for G23 getters, a storage
    field constant). -/
private def boundCalleeConstName (binding : LinkedContractDecl) (extName : String) : Name :=
  binding.calleeIdent.getId ++ Name.mkSimple (typedExternalMethodName extName)

/-- Hop body for a bound typed call, and whether it must run as a view hop
    (storage-field getters are always view). -/
private def boundCalleeBodyTerm (binding : LinkedContractDecl) (extName : String)
    (args : Array Term) (adv : Term) (returnTys : Array ValueType := #[])
    (registryMode : Bool := false) : CommandElabM (Term × Bool) := do
  let method := typedExternalMethodName extName
  let publicName := boundCalleeConstName binding extName
  let publicIdent := mkIdent publicName
  -- G23: a Solidity `public` state variable's getter is a storage field
  -- constant (`StorageSlot α`) in the callee, not a `Contract` function.
  -- Getters have no `*_registry` variant; they are pure storage reads.
  if let some (shape?, innerTy) ← storageSlotGetterShape? publicName then
    let body ← storageGetterBodyTerm binding method publicIdent shape? innerTy args returnTys
    return (body, true)
  let registryIdent ← mkSuffixedIdent publicIdent "_registry"
  -- Every generated `*_registry` executable takes `ExecutableCallContext`.
  -- Do not gate on env lookup: the callee may live in another namespace, and
  -- a missed lookup would silently keep the ctx-free public stub path.
  let useRegistry := registryMode
  let fnName := if useRegistry then registryIdent.getId else publicName
  let fnIdent := mkIdent fnName
  let mut app : Term ← `(term| $fnIdent)
  -- Thread the caller's ExecutableCallContext into a bound callee whose
  -- definition takes it (it consults the adversary), and in registry mode into
  -- every `*_registry` executable. Ctx-free public callees stay unchanged so
  -- existing hopCall definitional theorems keep holding.
  if useRegistry || (← constantTakesExecutableCallContext fnName) then
    app ← `(term| $app $adv)
  for arg in args do
    app ← `(term| $app $arg)
  pure (app, false)

private def advTermIsFixedStub (adv : Term) : Bool :=
  adv.raw.isIdent &&
    adv.raw.getId == `Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub

private def hopBoundCallTerm?
    (linked : Array LinkedContractDecl) (target : Term) (targetName : String)
    (extName : String) (args : Array Term) (isView : Bool) (adv : Term)
    (returnTys : Array ValueType := #[]) (registryMode : Bool := false) :
    CommandElabM (Option Term) := do
  let some binding ← lookupLinkedBinding? linked targetName extName | return none
  if binding.isDeferred then
    -- G15: keep the ABI external-call lowering, answered by the threaded
    -- context. The enclosing function takes the context (see
    -- `bodyNeedsLinkedCallContext`); reaching here with the fixed stub is a macro bug.
    if advTermIsFixedStub adv then
      throwError s!"internal error: deferred linked_contracts '{binding.name}' call '{extName}' reached a context-free body; the enclosing function must take the ExecutableCallContext"
    return none
  let (body, forceView) ← boundCalleeBodyTerm binding extName args adv returnTys
    (registryMode := registryMode)
  if isView || forceView then
    some <$> `(term| _root_.Verity.Contract.hopCallView $target $body)
  else
    some <$> `(term| _root_.Verity.Contract.hopCall $target $body)

/-- Does this executable body contain a typed interface call matched (by
    `lookupLinkedBinding?`) to a binding whose lowering consumes the threaded
    `ExecutableCallContext`? Such a function must take the context binder,
    exactly like a function that opens a reentrancy window, so the call is
    answered by the context the proof instantiates instead of the fixed stub.
    Two cases:
    - G15: a `deferred` binding (ABI external call answered by the context);
    - G26: a named binding whose resolved callee constant takes the context
      (`constantTakesExecutableCallContext`, e.g. a callee function that itself
      reaches a `deferred` link or otherwise consults the adversary). The bound hop
      forwards the caller's context into the callee body; a context-free caller
      would forward the fixed stub. Storage-field getters (G23) and ctx-free
      callee functions do not count.
    Scans both source typed dot calls on interface parameters and the
    `__verityTypedCall`/`__verityTypedEffect` forms introduced by
    `rewriteForEachExecutableBody`. -/
private partial def bodyNeedsLinkedCallContext
    (externalDecls : Array ExternalDecl) (params : Array ParamDecl)
    (linked : Array LinkedContractDecl) (stx : Syntax) : CommandElabM Bool := do
  if linked.isEmpty then return false
  let deferredFor (targetName extName : String) : CommandElabM Bool := do
    unless externalDecls.any (fun ext => ext.name == extName) do return false
    match ← lookupLinkedBinding? linked targetName extName with
    | some binding =>
        if binding.isDeferred then
          pure true
        else
          constantTakesExecutableCallContext (boundCalleeConstName binding extName)
    | none => pure false
  let targetNameOf (target : Term) : String :=
    match (stripParens target).raw with
    | .ident _ _ raw _ => toString raw
    | _ => ""
  let rec go (stx : Syntax) : CommandElabM Bool := do
    let term : Term := ⟨stx⟩
    let (head, args) := flattenAppSyntax term
    if head.raw.isIdent then
      let headName := toString head.raw.getId
      if (headName == "__verityTypedCall" || headName == "__verityTypedEffect") && args.size ≥ 2 then
        let extName? : Option String :=
          match args[1]!.raw.isStrLit? with
          | some str => some str
          | none => if args[1]!.raw.isIdent then some (toString args[1]!.raw.getId) else none
        if let some extName := extName? then
          if ← deferredFor (targetNameOf args[0]!) extName then
            return true
    if let some (target, methodName, _) := typedDotCallSyntax? term then
      let targetName := targetNameOf target
      if let some interfaceName := lookupInterfaceName? params #[] targetName then
        if ← deferredFor targetName (interfaceExternalName interfaceName methodName) then
          return true
    stx.getArgs.anyM go
  go stx

/-- Executable form of an ABI-frame typed-interface call (`isAbiFrameTypedInterface`): it
journals `Contracts.abiCallBytes selector args`, the calldata the compiled
`Compiler.Modules.Calls.abiCallModule` sends, and the threaded context answers it. -/
private def abiFrameExecutableCall? (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl) (ext : ExternalDecl) (target : Term) (args : Array Term)
    (adv : Term) : CommandElabM (Option Term) := do
  unless isAbiFrameTypedInterface ext.params ext.returnTys do
    return none
  let methodName := (ext.name.splitOn ".").getLast!
  let selector := Compiler.keccak256_first_4_bytes (interfaceFunctionSignature methodName ext.params)
  let abiArgs ← (args.zip ext.params).mapM fun (arg, ty) => do
    if ty == .bytes then
      match abiEncodeCallSyntax? arg with
      | some (sel, items) =>
          -- A constant selector is the contract constant itself (`Contracts.abiSelectorOfWord`
          -- of its word), as the compilation model reads it from the constant's literal.
          let itemSelector ←
            match stripParens sel with
            | `(term| $n:num) => pure (natTerm n.getNat)
            | _ => `(_root_.Contracts.abiSelectorOfWord (_root_.Contracts.externalArgWord $sel).val)
          let itemTerms ← items.mapM fun item => do
            if isEmptyBytesTerm params item then
              `(_root_.Contracts.AbiCallArg.bytes _root_.Contracts.emptyBytes)
            else
            match directParamNameWithType? params item with
            | some (_, .bytes) => `(_root_.Contracts.AbiCallArg.bytes $item)
            | _ => `(_root_.Contracts.AbiCallArg.word (_root_.Contracts.externalArgWord $item))
          `(_root_.Contracts.AbiCallArg.bytes
              (_root_.Contracts.abiEncodeCall $itemSelector [ $[$itemTerms],* ]))
      | none =>
          if isEmptyBytesTerm params arg then
            `(_root_.Contracts.AbiCallArg.bytes _root_.Contracts.emptyBytes)
          else
            `(_root_.Contracts.AbiCallArg.bytes $arg)
    else
      let tyTerm ← contractValueTypeTerm ty
      `(_root_.Contracts.AbiCallArg.word (_root_.Contracts.externalArgWord ($arg : $tyTerm)))
  let isStaticTerm ← if ext.isView then `(true) else `(false)
  let siteId := natTerm (linkedExternalSiteId externalDecls ext.name)
  let name := strTerm ext.name
  if isBoolBytesReturn ext.returnTys then
    some <$> `(_root_.Contracts.externalCallAbiBoolBytesTo $name $target $(natTerm selector)
      [ $[$abiArgs],* ] $adv $isStaticTerm $siteId)
  else if ext.returnTys.isEmpty then
    some <$> `(_root_.Contracts.externalCallAbiTo (α := Unit) $name $target $(natTerm selector)
      [ $[$abiArgs],* ] $adv $isStaticTerm 0 $siteId)
  else
    let resultTy ← externalReturnTypeTerm ext
    let arity := natTerm (← flattenedExternalArity ext)
    let call ← `(_root_.Contracts.externalCallAbiTo (α := $resultTy) $name $target
      $(natTerm selector) [ $[$abiArgs],* ] $adv $isStaticTerm $arity $siteId)
    some <$> withDeclaredExternalResultDecoder ext resultTy call

private def rewriteTypedInterfaceCall?
    (externalDecls : Array ExternalDecl)
    (params : Array ParamDecl)
    (adv : Term) (stx : Term)
    (linkedContracts : Array LinkedContractDecl := #[])
    (registryMode : Bool := false) : CommandElabM (Option Term) := do
  let some (target, methodName, argTerms) := typedDotCallSyntax? stx | pure none
  let targetName ←
    match stripParens target with
    | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
    | _ => pure ""
  let some interfaceName := lookupInterfaceName? params #[] targetName | pure none
  let extName := interfaceExternalName interfaceName methodName
  let some ext := externalDecls.find? (fun ext => ext.name == extName) | pure none
  let isView := externalDecls.any (fun candidate => candidate.name == extName && candidate.isView)
  match ← hopBoundCallTerm? linkedContracts target targetName extName argTerms isView adv
      (returnTys := ext.returnTys) (registryMode := registryMode) with
  | some hop => return some hop
  | none => pure ()
  if let some call ← abiFrameExecutableCall? externalDecls params ext target argTerms adv then
    return some call
  let siteId := natTerm (linkedExternalSiteId externalDecls extName)
  let arity := natTerm (← flattenedExternalArity ext)
  let rewritten ← argTerms.zip ext.params |>.mapM fun (arg, ty) => do
    let tyTerm ← contractValueTypeTerm ty
    executableLinkedArgWords (← `(($arg : $tyTerm))) ty
  if ext.returnTys.isEmpty then
    if isView then
      some <$> `(term| externalStaticCallEffectWordsTo $(strTerm extName) $target
        (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
    else
      some <$> `(term| externalCallEffectWordsTo $(strTerm extName) $target
        (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
  else
    let resultTy ← externalReturnTypeTerm ext
    let call ← if isView then
      `(term| externalStaticCallContractWordsTo (α := $resultTy) $(strTerm extName) $target
        (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $arity $siteId)
    else
      `(term| externalCallContractWordsTo (α := $resultTy) $(strTerm extName) $target
        (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $arity $siteId)
    some <$> withDeclaredExternalResultDecoder ext resultTy call

/-- `Compiler.Modules.Create2SSTORE2.deployModule`, however it is qualified. -/
private def isCreate2DeployModule (stx : Term) : Bool :=
  match stripParens stx with
  | `(term| $id:ident) =>
      let n := id.getId.toString
      n == "Compiler.Modules.Create2SSTORE2.deployModule" || n.endsWith "Create2SSTORE2.deployModule"
  | _ => false

private def rewriteLinkedCallTerm
    (externalDecls : Array ExternalDecl) (params : Array ParamDecl)
    (adv : Term) (stx : Term)
    (linkedContracts : Array LinkedContractDecl := #[])
    (registryMode : Bool := false) : CommandElabM Term := do
  match stx with
  | `(term| __verityTypedCall $target:term $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let ext ← match externalDecls.find? (fun candidate => candidate.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown interface external '{extName}'"
      let targetName ←
        match stripParens target with
        | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
        | _ => pure ""
      match ← hopBoundCallTerm? linkedContracts target targetName extName args ext.isView adv
          (returnTys := ext.returnTys) (registryMode := registryMode) with
      | some hop => return hop
      | none => pure ()
      if let some call ← abiFrameExecutableCall? externalDecls params ext target args adv then
        return call
      let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
        let tyTerm ← contractValueTypeTerm ty
        executableLinkedArgWords (← `(($arg : $tyTerm))) ty
      let arity := natTerm (← flattenedExternalArity ext)
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let resultTy ← externalReturnTypeTerm ext
      let call ← if ext.isView then
        `(term| externalStaticCallContractWordsTo (α := $resultTy) $name $target
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $arity $siteId)
      else
        `(term| externalCallContractWordsTo (α := $resultTy) $name $target
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $arity $siteId)
      withDeclaredExternalResultDecoder ext resultTy call
  | `(term| __verityTypedEffect $target:term $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let ext ← match externalDecls.find? (fun candidate => candidate.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown interface external '{extName}'"
      let targetName ←
        match stripParens target with
        | `(term| $targetIdent:ident) => pure (toString targetIdent.getId)
        | _ => pure ""
      match ← hopBoundCallTerm? linkedContracts target targetName extName args ext.isView adv
          (returnTys := ext.returnTys) (registryMode := registryMode) with
      | some hop => return hop
      | none => pure ()
      if let some call ← abiFrameExecutableCall? externalDecls params ext target args adv then
        return call
      let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
        let tyTerm ← contractValueTypeTerm ty
        executableLinkedArgWords (← `(($arg : $tyTerm))) ty
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      if ext.isView then
        `(term| externalStaticCallEffectWordsTo $name $target
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
      else
        `(term| externalCallEffectWordsTo $name $target
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
  | `(term| callExternal $name:ident ($[$args:term],*)) =>
      let extName := toString name.getId
      let ext ← match externalDecls.find? (fun ext => ext.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown linked external '{extName}'"
      let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
        let tyTerm ← contractValueTypeTerm ty
        executableLinkedArgWords (← `(($arg : $tyTerm))) ty
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let arity := natTerm (← flattenedExternalArity ext)
      if ext.returnTys.isEmpty then
        `(term| externalCallEffectWordsResolved $(strTerm extName)
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
      else
        let resultTy ← externalReturnTypeTerm ext
        let call ← `(term| externalCallContractWordsResolved (α := $resultTy) $(strTerm extName)
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $arity $siteId)
        withDeclaredExternalResultDecoder ext resultTy call
  | `(term| externalCall $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      match externalDecls.find? (fun ext => ext.name == extName) with
      | some ext =>
          let arity := natTerm (← flattenedExternalArity ext)
          let resultTy ← externalReturnTypeTerm ext
          let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
            let tyTerm ← contractValueTypeTerm ty
            executableLinkedArgWords (← `(($arg : $tyTerm))) ty
          let call ← if ext.isView then
            `(term| externalStaticCallContractWordsResolved (α := $resultTy) $name
                (List.flatten ([ $[$rewritten],* ] : List (List Uint256)))
                $adv $arity $siteId)
          else
            `(term| externalCallContractWordsResolved (α := $resultTy) $name
                (List.flatten ([ $[$rewritten],* ] : List (List Uint256)))
                $adv $arity $siteId)
          withDeclaredExternalResultDecoder ext resultTy call
      | none =>
          `(term| externalCallContractWordsResolved $name
              (List.flatten ([ $[ExternalArg.toWords $args],* ] : List (List Uint256)))
              $adv 1 $siteId)
  | `(term| externalStaticCall $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let ext ← match externalDecls.find? (fun candidate => candidate.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown interface external '{extName}'"
      let arity := natTerm (← flattenedExternalArity ext)
      let resultTy ← externalReturnTypeTerm ext
      let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
        let tyTerm ← contractValueTypeTerm ty
        executableLinkedArgWords (← `(($arg : $tyTerm))) ty
      let call ← `(term| externalStaticCallContractWordsResolved (α := $resultTy) $name
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256)))
          $adv $arity $siteId)
      withDeclaredExternalResultDecoder ext resultTy call
  | `(term| externalStaticCallEffect $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let ext ← match externalDecls.find? (fun candidate => candidate.name == extName) with
        | some ext => pure ext
        | none => throwErrorAt name s!"unknown interface external '{extName}'"
      let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
        let tyTerm ← contractValueTypeTerm ty
        executableLinkedArgWords (← `(($arg : $tyTerm))) ty
      `(term| externalStaticCallEffectWordsResolved $name
          (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
  | `(term| callResult $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let ext? := externalDecls.find? (fun ext => ext.name == extName)
      let arity ← match ext? with | some ext => flattenedExternalArity ext | none => pure 1
      let resultTy ← match ext? with
        | some ext => externalReturnTypeTerm ext
        | none => `(Unit)
      let rewritten ← match ext? with
        | some ext => args.zip ext.params |>.mapM fun (arg, ty) => do
            let tyTerm ← contractValueTypeTerm ty
            executableLinkedArgWords (← `(($arg : $tyTerm))) ty
        | none => args.mapM fun arg => `(ExternalArg.toWords $arg)
      let call ← `(term| callResultWordsResolved (α := $resultTy) $name
        (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $(natTerm arity) $siteId)
      match ext? with
      | some ext => withDeclaredExternalResultDecoder ext resultTy call
      | none => pure call
  | `(term| tryExternalCall $name:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent name
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let ext? := externalDecls.find? (fun ext => ext.name == extName)
      let arity ← match ext? with | some ext => flattenedExternalArity ext | none => pure 1
      let resultTy ← match ext? with
        | some ext => externalReturnTypeTerm ext
        | none => `(Unit)
      let rewritten ← match ext? with
        | some ext => args.zip ext.params |>.mapM fun (arg, ty) => do
            let tyTerm ← contractValueTypeTerm ty
            executableLinkedArgWords (← `(($arg : $tyTerm))) ty
        | none => args.mapM fun arg => `(ExternalArg.toWords $arg)
      let call ← `(term| tryExternalCallWordsResolved (α := $resultTy) $name
        (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $(natTerm arity) $siteId)
      match ext? with
      | some ext => withDeclaredExternalResultDecoder ext resultTy call
      | none => pure call
  | `(term| evmCall($gas, $target, $value, $inOffset, $inSize, $outOffset, $outSize)) =>
      `(term| evmCallWords $adv $gas $target $value $inOffset $inSize $outOffset $outSize)
  | `(term| evmStaticCall($gas, $target, $inOffset, $inSize, $outOffset, $outSize)) =>
      `(term| evmStaticCallWords $adv $gas $target $inOffset $inSize $outOffset $outSize)
  | `(term| call $gas $target $value $inOffset $inSize $outOffset $outSize) =>
      `(term| evmCallWords $adv $gas $target $value $inOffset $inSize $outOffset $outSize)
  | `(term| staticcall $gas $target $inOffset $inSize $outOffset $outSize) =>
      `(term| evmStaticCallWords $adv $gas $target $inOffset $inSize $outOffset $outSize)
  | `(term| delegatecall $gas $target $inOffset $inSize $outOffset $outSize) =>
      `(term| evmDelegateCallWords $adv $gas $target $inOffset $inSize $outOffset $outSize)
  | `(term| returnDataSize()) | `(term| returndataSize) =>
      `(term| returndataSizeLive)
  | `(term| calldatasize) =>
      if registryMode then
        `(term| calldatasizeLive)
      else
        pure stx
  | `(term| calldataload $offset:term) =>
      if registryMode then
        `(term| calldataloadLive $offset)
      else
        pure stx
  | `(term| returnDataCopy($destOffset, $sourceOffset, $size))
    | `(term| returndataCopy $destOffset $sourceOffset $size) =>
      `(term| returndataCopyLive $destOffset $sourceOffset $size)
  | `(term| memoryStore($offset, $value)) =>
      `(term| mstore (externalArgWord $offset) (externalArgWord $value))
  -- Memory reads and hashing act on the modelled word-addressed memory, as the
  -- compiled code does (the pure `mload`/`keccak256` forms are placeholders).
  | `(term| mload $offset:term) =>
      `(term| mloadLive $offset)
  | `(term| keccak256 $offset:term $size:term) =>
      `(term| keccak256Live $offset $size)
  | `(term| calldatacopy $destOffset:term $sourceOffset:term $size:term) =>
      `(term| calldatacopyLive $destOffset $sourceOffset $size)
  | `(term| ecmCall $moduleFactory:term $args:term) =>
      let argList ← expectTermListLiteral args
      -- CREATE2 has an exact model (EIP-1014 address over the hashed initcode).
      if isCreate2DeployModule moduleFactory && argList.size == 4 then
        `(term| create2Live ($(argList[0]!) : Uint256) ($(argList[1]!) : Uint256)
            ($(argList[2]!) : Uint256) ($(argList[3]!) : Uint256))
      else
      let argWords ← argList.mapM (executableEcmArgWords params)
      `(term| ecmCallWords (($moduleFactory) "__verity_ecm_result") $adv
        (List.flatten ([ $[$argWords],* ] : List (List Uint256))))
  | `(term| ecmDo $module:term $args:term) =>
      let argList ← expectTermListLiteral args
      let argWords ← argList.mapM (executableEcmArgWords params)
      `(term| ecmDoWords $module $adv
        (List.flatten ([ $[$argWords],* ] : List (List Uint256))))
  | `(term| externalCallBind ([] : List String) $fnName:term [ $[$args:term],* ]) =>
      let extName ← expectStringOrIdent fnName
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      match externalDecls.find? (fun ext => ext.name == extName) with
      | some ext =>
          let rewritten ← args.zip ext.params |>.mapM fun (arg, ty) => do
            let tyTerm ← contractValueTypeTerm ty
            executableLinkedArgWords (← `(($arg : $tyTerm))) ty
          if ext.isView then
            `(term| externalStaticCallEffectWordsResolved $fnName
                (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
          else
            `(term| externalCallEffectWordsResolved $fnName
                (List.flatten ([ $[$rewritten],* ] : List (List Uint256))) $adv $siteId)
      | none =>
          `(term| externalCallBindResolved ([] : List String) $fnName [ $[$args],* ] $adv $siteId)
  | `(term| externalCallBind $names:term $fnName:term $args:term) =>
      let extName ← expectStringOrIdent fnName
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      `(term| externalCallBindResolved $names $fnName $args $adv $siteId)
  | `(term| tryExternalCallBind $_successVar:term $_names:term $fnName:term $args:term) =>
      let extName ← expectStringOrIdent fnName
      let siteId := natTerm (linkedExternalSiteId externalDecls extName)
      let arity ← match externalDecls.find? (fun ext => ext.name == extName) with
        | some ext => flattenedExternalArity ext
        | none => pure 1
      let argList ← expectTermListLiteral args
      `(term| tryExternalCallWordsResolved $fnName
          (List.flatten ([ $[ExternalArg.toWords $argList],* ] : List (List Uint256))) $adv $(natTerm arity) $siteId)
  | `(term| balanceOf $token:term $owner:term) =>
      `(term| balanceOf $token $owner $adv)
  | `(term| allowance $token:term $owner:term $spender:term) =>
      `(term| allowance $token $owner $spender $adv)
  | `(term| totalSupply $token:term) =>
      `(term| totalSupply $token $adv)
  | `(term| safeTransfer $token:term $toAddr:term $amount:term) =>
      `(term| safeTransfer $token $toAddr $amount $adv)
  | `(term| safeTransferFrom $token:term $fromAddr:term $toAddr:term $amount:term) =>
      `(term| safeTransferFrom $token $fromAddr $toAddr $amount $adv)
  | `(term| safeApprove $token:term $spender:term $amount:term) =>
      `(term| safeApprove $token $spender $amount $adv)
  | `(term| legacyStringSafeTransfer $token:term $toAddr:term $amount:term) =>
      `(term| legacyStringSafeTransfer $token $toAddr $amount $adv)
  | `(term| legacyStringSafeTransferFrom $token:term $fromAddr:term $toAddr:term $amount:term) =>
      `(term| legacyStringSafeTransferFrom $token $fromAddr $toAddr $amount $adv)
  | other =>
      match ← rewriteTypedInterfaceCall? externalDecls params adv
          (linkedContracts := linkedContracts) (registryMode := registryMode) ⟨other.raw⟩ with
      | some rewritten => pure rewritten
      | none => pure other

private def isLiveStateExternalCall (stx : Term) (registryMode : Bool := false) : Bool :=
  match stx with
  | `(term| __verityTypedCall $_ $_ [ $[$_],* ])
  | `(term| __verityTypedEffect $_ $_ [ $[$_],* ])
  | `(term| callExternal $_ ($[$_],*))
  | `(term| externalCall $_ [ $[$_],* ])
  | `(term| callResult $_ [ $[$_],* ])
  | `(term| tryExternalCall $_ [ $[$_],* ])
  | `(term| evmCall($[$_],*))
  | `(term| evmStaticCall($[$_],*))
  | `(term| call $_ $_ $_ $_ $_ $_ $_)
  | `(term| staticcall $_ $_ $_ $_ $_ $_)
  | `(term| delegatecall $_ $_ $_ $_ $_ $_)
  | `(term| returnDataSize())
  | `(term| returndataSize)
  | `(term| returnDataCopy($_, $_, $_))
  | `(term| returndataCopy $_ $_ $_)
  | `(term| memoryStore($_, $_))
  | `(term| mload $_)
  | `(term| keccak256 $_ $_)
  | `(term| calldatacopy $_ $_ $_)
  | `(term| ecmCall $_ $_)
  | `(term| ecmDo $_ $_)
  | `(term| externalCallBind $_ $_ $_)
  | `(term| tryExternalCallBind $_ $_ $_ $_)
  | `(term| balanceOf $_ $_)
  | `(term| allowance $_ $_ $_)
  | `(term| totalSupply $_)
  | `(term| safeTransfer $_ $_ $_)
  | `(term| safeTransferFrom $_ $_ $_ $_)
  | `(term| safeApprove $_ $_ $_)
  | `(term| legacyStringSafeTransfer $_ $_ $_)
  | `(term| legacyStringSafeTransferFrom $_ $_ $_ $_) => true
  | `(term| calldatasize) | `(term| calldataload $_) => registryMode
  | _ => false

/-- Restore the source language's word-like coercions after a live external
call has been hoisted into a concretely typed Lean temporary. -/
private def adaptHoistedWordContext (stx : Term) : CommandElabM Term := do
  match stx with
  | `(term| rawLog [ $[$topics:term],* ] $dataOffset:term $dataSize:term) =>
      `(term| rawLog [ $[externalArgWord $topics],* ]
        (externalArgWord $dataOffset) (externalArgWord $dataSize))
  | `(term| linkedWordPassthrough $value:term) =>
      `(term| linkedWordPassthrough (externalArgWord $value))
  | `(term| memoryLoad($offset:term)) =>
      `(term| memoryLoad(externalArgWord $offset))
  | `(term| arrayElement $values:term $index:term) =>
      `(term| arrayElement $values (externalArgWord $index))
  | `(term| arrayElementChecked $values:term $index:term) =>
      `(term| arrayElementChecked $values (externalArgWord $index))
  | `(term| getMappingUint $field:term $key:term) =>
      `(term| getMappingUint $field (externalArgWord $key))
  | `(term| balanceOf $token:term $owner:term) =>
      `(term| balanceOf (externalArgAddress $token) (externalArgAddress $owner))
  | `(term| allowance $token:term $owner:term $spender:term) =>
      `(term| allowance (externalArgAddress $token) (externalArgAddress $owner)
        (externalArgAddress $spender))
  | `(term| totalSupply $token:term) =>
      `(term| totalSupply (externalArgAddress $token))
  | _ => pure stx

/-- Whether `rhs` applies one of this contract's own internal helpers, matching
    both the callee name and the arity. Helpers lower to `Contract`-valued Lean
    `def`s, so a `let` whose right-hand side is such a call has to run the
    helper before its result can be bound. -/
private def rhsIsLocalHelperCall (helpers : Array FunctionDecl) (rhs : Term) : Bool :=
  match SSADesugar.helperAppSyntaxParts? rhs with
  | some (fn, args) =>
      let rawName := toString fn.getId
      let args := SSADesugar.normalizeZeroArgHelperArgs helpers rawName args
      helpers.any fun helper =>
        (helper.name == rawName || helper.ident.getId == fn.getId) &&
          helper.params.size == args.size
  | none => false

private partial def threadAdversaryThroughExecutableSyntax
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (helpers : Array FunctionDecl)
    (adversarialHelpers : Array FunctionDecl)
    (registryOnlyHelpers : Array FunctionDecl)
    (params : Array ParamDecl)
    (locals : Array TypedLocal)
    (adv : Term) (stx : Syntax)
    (linkedContracts : Array LinkedContractDecl := #[])
    (registryMode : Bool := false) : CommandElabM Syntax := do
  let go := threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
    externalDecls helpers adversarialHelpers registryOnlyHelpers params locals adv
    (linkedContracts := linkedContracts) (registryMode := registryMode)
  let recurseChildren : CommandElabM Syntax := do
    match stx with
    | .node info kind args =>
        pure (.node info kind (← args.mapM go))
    | _ => pure stx
  let rewriteTerm (t : Term) : CommandElabM Term := do
    rewriteLinkedCallTerm externalDecls params adv t
      (linkedContracts := linkedContracts) (registryMode := registryMode)
  let freshExternalIdent (origin : Term) : CommandElabM Ident :=
    Lean.Elab.Term.mkFreshIdent
      (mkIdentFrom origin.raw (Name.mkSimple "__verity_ext")).raw
  let extendLocals (scope : Array TypedLocal) (elem : TSyntax `doElem) : CommandElabM (Array TypedLocal) := do
    let infer (name : Ident) (rhs : Term) := do
      try
        let ty ←
          match ← resolveLocalFunctionApp? fields constDecls immutableDecls externalDecls
              helpers params scope rhs with
          | some (helper, _) => pure helper.returnTy
          | none => inferPureExprType fields constDecls immutableDecls externalDecls params scope rhs
        pure (scope.push (mkTypedLocal (toString name.getId) ty))
      catch _ =>
        pure (scope.push (mkTypedLocal (toString name.getId) .uint256))
    let fallbackTupleLocals (names : Array (Option String)) : Array TypedLocal :=
      names.filterMap fun name? => name?.map (fun name => mkTypedLocal name .uint256)
    let inferTuple (origin : Syntax) (names : Array (Option String)) (rhs : Term) := do
      try
        match ← resolveQualifiedFunctionApp? fields constDecls immutableDecls externalDecls
            params scope rhs with
        | some (qualifiedName, _) =>
            let typedNames ← qualifiedTupleBindTypedLocals origin qualifiedName names
            pure (scope ++ typedNames)
        | none =>
            match ← inferTupleSourceTypes? fields constDecls immutableDecls externalDecls
                helpers params scope rhs with
            | some valueTys =>
                if names.size != valueTys.size then
                  pure (scope ++ fallbackTupleLocals names)
                else
                  let typedNames := (names.zip valueTys).filterMap fun (name?, ty) =>
                    name?.map (fun name => mkTypedLocal name ty)
                  pure (scope ++ typedNames)
            | none => pure (scope ++ fallbackTupleLocals names)
      catch _ => pure (scope ++ fallbackTupleLocals names)
    let tupleScope? ← do
      let stx := elem.raw
      if stx.getKind == `Lean.Parser.Term.doLet then
        let patDecl := stx[3][0]
        match tupleBinderNames? patDecl[0] with
        | some names => pure (some (← inferTuple patDecl names ⟨patDecl[4]⟩))
        | none => pure none
      else if stx.getKind == `Lean.Parser.Term.doLetArrow then
        let patDecl := stx[3]
        match tupleBinderNames? patDecl[0] with
        | some names => pure (some (← inferTuple patDecl names ⟨patDecl[3][0]⟩))
        | none => pure none
      else
        pure none
    match tupleScope? with
    | some tupleScope => pure tupleScope
    | none => match elem with
      | `(doElem| let $name:ident : Uint256 := $_rhs:term) =>
          pure (scope.push (mkTypedLocal (toString name.getId) .uint256))
      | `(doElem| let $name:ident : $_ty:term := $rhs:term) => infer name rhs
      | `(doElem| let mut $name:ident : $_ty:term := $rhs:term) => infer name rhs
      | `(doElem| let $name:ident := $rhs:term) => infer name rhs
      | `(doElem| let mut $name:ident := $rhs:term) => infer name rhs
      | `(doElem| let $name:ident : $_ty:term ← $rhs:term)
      | `(doElem| let mut $name:ident : $_ty:term ← $rhs:term)
      | `(doElem| let mut $name:ident ← $rhs:term)
      | `(doElem| let $name:ident ← $rhs:term) =>
          try
            let ty ← inferBindSourceType fields constDecls immutableDecls externalDecls
              helpers params scope rhs
            pure (scope.push (mkTypedLocal (toString name.getId) ty))
          catch _ =>
            pure (scope.push (mkTypedLocal (toString name.getId) .uint256))
      | `(doElem| ecmBind $names:term $_module:term $_args:term) =>
          let ns ← (try expectStringList names catch _ => pure #[])
          pure (scope ++ ns.map (fun n => mkTypedLocal n .uint256))
      | `(doElem| $stmt:term) =>
          match stripParens stmt with
          | `(term| externalCallBind $names:term $_fnName:term $_args:term) =>
              let ns ← (try expectStringList names catch _ => pure #[])
              pure (scope ++ ns.map (fun n => mkTypedLocal n .uint256))
          | `(term| tryExternalCallBind $successVar:term $names:term $_fnName:term $_args:term) =>
              let s ← (try pure #[← expectStringOrIdent successVar] catch _ => pure #[])
              let ns ← (try expectStringList names catch _ => pure #[])
              pure (scope ++ s.map (fun n => mkTypedLocal n .bool) ++ ns.map (fun n => mkTypedLocal n .uint256))
          | _ => pure scope
      | _ => pure scope
  let rec hoistNested (bindSelf : Bool) (t : Term) :
      CommandElabM (Array (Ident × Term) × Term) := do
    let bindCall (binds : Array (Ident × Term)) (call : Term) :
        CommandElabM (Array (Ident × Term) × Term) := do
      let rewritten ← rewriteTerm call
      if bindSelf then
        let tmp ← freshExternalIdent t
        pure (binds.push (tmp, rewritten), ⟨tmp.raw⟩)
      else
        pure (binds, rewritten)
    let branchContract (binds : Array (Ident × Term)) (value : Term) : CommandElabM Term := do
      let mut body ← `(term| pure $value)
      for (tmp, call) in binds.reverse do
        body ← `(term| _root_.Verity.bind $call (fun $tmp => $body))
      pure body
    if let some (fn, args) := (← selfCallCallee? t) then
      let original := args
      let mut binds : Array (Ident × Term) := #[]
      let mut hoisted : Array Term := #[]
      for arg in args do
        let (inner, rewritten) ← hoistNested true arg
        binds := binds ++ inner
        hoisted := hoisted.push rewritten
      match ← threadHelperApp? fields constDecls immutableDecls externalDecls
          helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
          (originalArgsForOverload := original) (keepPublicGuard := true) with
      | some app =>
          return (binds, ← `(term| _root_.Verity.Contract.selfCall $app))
      | none =>
          let inner ←
            if hoisted.isEmpty then
              `(term| $fn:ident())
            else
              helperCall fn hoisted
          return (binds, ← `(term| _root_.Verity.Contract.selfCall $inner))
    match t with
    | `(term| fun $name:ident => $body:term) =>
        let bodyScope := locals.push (mkTypedLocal (toString name.getId) .uint256)
        let bodyRaw : Syntax ← threadAdversaryThroughExecutableSyntax fields constDecls
          immutableDecls externalDecls helpers adversarialHelpers registryOnlyHelpers params
          bodyScope adv body.raw (linkedContracts := linkedContracts) (registryMode := registryMode)
        let rewrittenBody : Term := ⟨bodyRaw⟩
        pure (#[], ← `(term| fun $name => $rewrittenBody))
    | `(term| do $body:doSeq) =>
        let bodyRaw : Syntax ← go body.raw
        let rewrittenBody : TSyntax ``Lean.Parser.Term.doSeq := ⟨bodyRaw⟩
        pure (#[], ← `(term| do $rewrittenBody))
    | `(term| $name:ident($[$args:term],*)) =>
        let original := args.map fun a => (⟨a.raw⟩ : Term)
        -- Resolve overloads using original source arguments so mangled helper.idents
        -- for non-guarded adversarial overloads are selected before hoisting rewrites the args.
        match ← threadHelperApp? fields constDecls immutableDecls externalDecls
            helpers adversarialHelpers registryOnlyHelpers params locals name original adv with
        | some _selectedApp =>
            -- Now hoist nested external-call arguments (or type generated locals soundly),
            -- then thread the selected helper using the hoisted arguments.
            let mut binds : Array (Ident × Term) := #[]
            let mut hoisted : Array Term := #[]
            for arg in args do
              let (inner, rewritten) ← hoistNested true arg
              binds := binds ++ inner
              hoisted := hoisted.push rewritten
            match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                helpers adversarialHelpers registryOnlyHelpers params locals name hoisted adv
                (originalArgsForOverload := original) with
            | some app => pure (binds, app)
            | none =>
                let mut app : Term := ⟨name.raw⟩
                for h in hoisted do
                  app ← `(term| $app $h)
                pure (binds, app)
        | none =>
            let fnName := toString name.getId
            if fnName == "__verityTypedCall" || fnName == "__verityTypedEffect" ||
                isLiveStateExternalCall t registryMode then
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for arg in args do
                let (inner, rewritten) ← hoistNested true arg
                binds := binds ++ inner
                hoisted := hoisted.push rewritten
              let rebuilt ← adaptHoistedWordContext (← `($name:ident($[$hoisted:term],*)))
              if isLiveStateExternalCall rebuilt registryMode then
                bindCall binds rebuilt
              else
                match ← rewriteTypedInterfaceCall? externalDecls params adv
                    (linkedContracts := linkedContracts) (registryMode := registryMode) rebuilt with
                | some rewritten =>
                    if bindSelf then
                      let tmp ← freshExternalIdent t
                      pure (binds.push (tmp, rewritten), ⟨tmp.raw⟩)
                    else
                      pure (binds, rewritten)
                | none => pure (binds, rebuilt)
            else
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for arg in args do
                let (inner, rewritten) ← hoistNested true arg
                binds := binds ++ inner
                hoisted := hoisted.push rewritten
              let mut app : Term := ⟨name.raw⟩
              for h in hoisted do
                app ← `(term| $app $h)
              pure (binds, app)
    | `(term| $name:ident $args:term*) =>
        let original := args.map fun a => (⟨a.raw⟩ : Term)
        let fnName := toString name.getId
        if original.isEmpty || fnName == "__verityTypedCall" || fnName == "__verityTypedEffect" ||
            isLiveStateExternalCall t registryMode then
          match t.raw with
          | .node info kind rawArgs =>
              let mut binds : Array (Ident × Term) := #[]
              let mut newArgs := rawArgs
              for i in [:rawArgs.size] do
                let (inner, nt) ← hoistNested true ⟨rawArgs[i]!⟩
                binds := binds ++ inner
                newArgs := newArgs.set! i nt.raw
              let rebuilt ← adaptHoistedWordContext ⟨Syntax.node info kind newArgs⟩
              if isLiveStateExternalCall rebuilt registryMode then
                bindCall binds rebuilt
              else
                match ← rewriteTypedInterfaceCall? externalDecls params adv
                    (linkedContracts := linkedContracts) (registryMode := registryMode) rebuilt with
                | some rewritten =>
                    if bindSelf then
                      let tmp ← freshExternalIdent t
                      pure (binds.push (tmp, rewritten), ⟨tmp.raw⟩)
                    else
                      pure (binds, rewritten)
                | none => pure (binds, rebuilt)
          | _ =>
              if isLiveStateExternalCall t registryMode then
                bindCall #[] t
              else
                match ← rewriteTypedInterfaceCall? externalDecls params adv
                    (linkedContracts := linkedContracts) (registryMode := registryMode) t with
                | some rewritten =>
                    if bindSelf then
                      let tmp ← freshExternalIdent t
                      pure (#[(tmp, rewritten)], ⟨tmp.raw⟩)
                    else
                      pure (#[], rewritten)
                | none => pure (#[], t)
        else
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals name original adv with
          | some _ =>
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for arg in args do
                let (inner, rewritten) ← hoistNested true arg
                binds := binds ++ inner
                hoisted := hoisted.push rewritten
              match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                  helpers adversarialHelpers registryOnlyHelpers params locals name hoisted adv
                  (originalArgsForOverload := original) with
              | some app => pure (binds, app)
              | none =>
                  let mut app : Term := ⟨name.raw⟩
                  for h in hoisted do
                    app ← `(term| $app $h)
                  pure (binds, app)
          | none =>
              match t.raw with
              | .node info kind rawArgs =>
                  let mut binds : Array (Ident × Term) := #[]
                  let mut newArgs := rawArgs
                  for i in [:rawArgs.size] do
                    let (inner, nt) ← hoistNested true ⟨rawArgs[i]!⟩
                    binds := binds ++ inner
                    newArgs := newArgs.set! i nt.raw
                  let rebuilt ← adaptHoistedWordContext ⟨Syntax.node info kind newArgs⟩
                  match ← rewriteTypedInterfaceCall? externalDecls params adv
                      (linkedContracts := linkedContracts) (registryMode := registryMode) rebuilt with
                  | some rewritten =>
                      if bindSelf then
                        let tmp ← freshExternalIdent t
                        pure (binds.push (tmp, rewritten), ⟨tmp.raw⟩)
                      else
                        pure (binds, rewritten)
                  | none =>
                      if isLiveStateExternalCall rebuilt registryMode then
                        bindCall binds rebuilt
                      else
                        pure (binds, rebuilt)
              | _ => pure (#[], t)
    | `(term| if $cond:term then $thenValue:term else $elseValue:term) =>
        let (condBinds, rewrittenCond) ← hoistNested true cond
        let (thenBinds, rewrittenThen) ← hoistNested true thenValue
        let (elseBinds, rewrittenElse) ← hoistNested true elseValue
        if thenBinds.isEmpty && elseBinds.isEmpty then
          pure (condBinds, ← `(term| if $rewrittenCond then $rewrittenThen else $rewrittenElse))
        else
          let thenContract ← branchContract thenBinds rewrittenThen
          let elseContract ← branchContract elseBinds rewrittenElse
          let conditional ← `(term| if $rewrittenCond then $thenContract else $elseContract)
          let tmp ← freshExternalIdent t
          pure (condBinds.push (tmp, conditional), ⟨tmp.raw⟩)
    | _ => match t.raw with
      | .node info kind args =>
        let mut binds : Array (Ident × Term) := #[]
        let mut newArgs := args
        for i in [:args.size] do
          let (inner, nt) ← hoistNested true ⟨args[i]!⟩
          binds := binds ++ inner
          newArgs := newArgs.set! i nt.raw
        let rebuilt ← adaptHoistedWordContext ⟨Syntax.node info kind newArgs⟩
        if isLiveStateExternalCall rebuilt registryMode then
          bindCall binds rebuilt
        else
          match ← rewriteTypedInterfaceCall? externalDecls params adv
              (linkedContracts := linkedContracts) (registryMode := registryMode) rebuilt with
          | some rewritten =>
              if bindSelf then
                let tmp ← freshExternalIdent t
                pure (binds.push (tmp, rewritten), ⟨tmp.raw⟩)
              else
                pure (binds, rewritten)
          | none => pure (binds, rebuilt)
      | _ =>
        if isLiveStateExternalCall t registryMode then
          bindCall #[] t
        else
          match ← rewriteTypedInterfaceCall? externalDecls params adv
              (linkedContracts := linkedContracts) (registryMode := registryMode) t with
          | some rewritten =>
              if bindSelf then
                let tmp ← freshExternalIdent t
                pure (#[(tmp, rewritten)], ⟨tmp.raw⟩)
              else
                pure (#[], rewritten)
          | none => pure (#[], t)
  let wrapBinds (binds : Array (Ident × Term)) (body : TSyntax `doElem) :
      CommandElabM (TSyntax `doElem) := do
    let mut acc := body
    for (tmp, call) in binds.reverse do
      acc ← `(doElem| do
        let $tmp ← $call:term
        $acc:doElem)
    pure acc
  let hoistLive (bindSelf : Bool) (rhs : Term)
      (cont : Term → CommandElabM (TSyntax `doElem)) : CommandElabM Syntax := do
    let (binds, rewritten) ← hoistNested bindSelf rhs
    let rest ← cont rewritten
    wrapBinds binds rest
  let hoistBound (rhs : Term)
      (monadic pureBinding : Term → CommandElabM (TSyntax `doElem)) : CommandElabM Syntax := do
    let (binds, rewritten) ← hoistNested true rhs
    let rewrittenIdent? : Option Name :=
      match stripParens rewritten with
      | `(term| $tmp:ident) => some tmp.getId
      | `(term| ($tmp:ident : $_ty:term)) => some tmp.getId
      | _ => none
    let outerWasBound := rewrittenIdent?.any fun rewrittenName =>
      binds.any fun (tmp, _) => tmp.getId == rewrittenName
    let pureValue : Term :=
      match stripParens rewritten with
      | `(term| ($tmp:ident : $_ty:term)) => ⟨tmp.raw⟩
      | stripped => stripped
    let rest ← if outerWasBound then pureBinding pureValue else monadic rewritten
    wrapBinds binds rest
  if let some (fn, args) := (← selfCallCallee? ⟨stx⟩) then
    let original := args
    let mut binds : Array (Ident × Term) := #[]
    let mut hoisted : Array Term := #[]
    for arg in args do
      let (inner, rewritten) ← hoistNested true arg
      binds := binds ++ inner
      hoisted := hoisted.push rewritten
    match ← threadHelperApp? fields constDecls immutableDecls externalDecls
        helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
        (originalArgsForOverload := original) (keepPublicGuard := true) with
    | some app =>
        return (← wrapBinds binds (← `(doElem| _root_.Verity.Contract.selfCall $app))).raw
    | none =>
        let inner ←
          if hoisted.isEmpty then
            `(term| $fn:ident())
          else
            helperCall fn hoisted
        return (← wrapBinds binds (← `(doElem| _root_.Verity.Contract.selfCall $inner))).raw
  match stx with
  | `(doSeq| $[$elems:doElem]*) =>
      let mut scope := locals
      let mut rewritten : Array (TSyntax `doElem) := #[]
      for elem in elems do
        let raw ← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
          externalDecls helpers adversarialHelpers registryOnlyHelpers params scope adv elem.raw
          (linkedContracts := linkedContracts) (registryMode := registryMode)
        rewritten := rewritten ++ SSADesugar.flattenHoistedDoElem ⟨raw⟩
        scope ← extendLocals scope elem
      `(doSeq| $[$rewritten:doElem]*)
  | `(doElem| let $pat:term ← tryExternalCall $name:term [ $[$args:term],* ]) =>
      let mut binds : Array (Ident × Term) := #[]
      let mut rewrittenArgs : Array Term := #[]
      for arg in args do
        let (inner, rewritten) ← hoistNested true arg
        binds := binds ++ inner
        rewrittenArgs := rewrittenArgs.push rewritten
      let call ← `(term| tryExternalCall $name [ $[$rewrittenArgs],* ])
      let rewritten ← rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) call
      wrapBinds binds (← `(doElem| let $pat:term ← $rewritten:term))
  | `(doElem| let $pat:term ← callResult $name:term [ $[$args:term],* ]) =>
      let mut binds : Array (Ident × Term) := #[]
      let mut rewrittenArgs : Array Term := #[]
      for arg in args do
        let (inner, rewritten) ← hoistNested true arg
        binds := binds ++ inner
        rewrittenArgs := rewrittenArgs.push rewritten
      let call ← `(term| callResult $name [ $[$rewrittenArgs],* ])
      let rewritten ← rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) call
      wrapBinds binds (← `(doElem| let $pat:term ← $rewritten:term))
  | `(doElem| let $pat:term ← callExternal $name:ident ($[$args:term],*)) =>
      let mut binds : Array (Ident × Term) := #[]
      let mut rewrittenArgs : Array Term := #[]
      for arg in args do
        let (inner, rewritten) ← hoistNested true arg
        binds := binds ++ inner
        rewrittenArgs := rewrittenArgs.push rewritten
      let call ← `(term| callExternal $name ($[$rewrittenArgs],*))
      let rewritten ← rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) call
      wrapBinds binds (← `(doElem| let $pat:term ← $rewritten:term))
  | `(doElem| let $pat:term ← balanceOf $token:term $owner:term) =>
      let (tokenBinds, rewrittenToken) ← hoistNested true token
      let (ownerBinds, rewrittenOwner) ← hoistNested true owner
      wrapBinds (tokenBinds ++ ownerBinds)
        (← `(doElem| let $pat:term ← (balanceOf
          (externalArgAddress $rewrittenToken) (externalArgAddress $rewrittenOwner) $adv)))
  | `(doElem| let $pat:term ← allowance $token:term $owner:term $spender:term) =>
      let (tokenBinds, rewrittenToken) ← hoistNested true token
      let (ownerBinds, rewrittenOwner) ← hoistNested true owner
      let (spenderBinds, rewrittenSpender) ← hoistNested true spender
      wrapBinds (tokenBinds ++ ownerBinds ++ spenderBinds)
        (← `(doElem| let $pat:term ← (allowance
          (externalArgAddress $rewrittenToken) (externalArgAddress $rewrittenOwner)
          (externalArgAddress $rewrittenSpender) $adv)))
  | `(doElem| let $pat:term ← totalSupply $token:term) =>
      let (binds, rewrittenToken) ← hoistNested true token
      wrapBinds binds
        (← `(doElem| let $pat:term ← (totalSupply
          (externalArgAddress $rewrittenToken) $adv)))
  | `(doElem| let $name:ident ← $fn:ident($[$args:term],*)) =>
      let original := args.map fun a => (⟨a.raw⟩ : Term)
      -- Resolve overload using original source args (r3956459377), hoist after selection (r3956459383)
      match ← threadHelperApp? fields constDecls immutableDecls externalDecls
          helpers adversarialHelpers registryOnlyHelpers params locals fn original adv with
      | some _ =>
          let mut binds : Array (Ident × Term) := #[]
          let mut hoisted : Array Term := #[]
          for a in args do
            let (inner, h) ← hoistNested true a
            binds := binds ++ inner
            hoisted := hoisted.push h
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
              (originalArgsForOverload := original) with
          | some app => wrapBinds binds (← `(doElem| let $name ← $app:term))
          | none => recurseChildren
      | none => recurseChildren
  | `(doElem| let $name:ident ← $fn:ident $args:term*) =>
      let original := args.map fun arg => (⟨arg.raw⟩ : Term)
      let fnName := toString fn.getId
      if fnName == "balanceOf" && original.size == 2 then
        let (tokenBinds, token) ← hoistNested true original[0]!
        let (ownerBinds, owner) ← hoistNested true original[1]!
        wrapBinds (tokenBinds ++ ownerBinds)
          (← `(doElem| let $name ← (balanceOf
            (externalArgAddress $token) (externalArgAddress $owner) $adv)))
      else if fnName == "allowance" && original.size == 3 then
        let (tokenBinds, token) ← hoistNested true original[0]!
        let (ownerBinds, owner) ← hoistNested true original[1]!
        let (spenderBinds, spender) ← hoistNested true original[2]!
        wrapBinds (tokenBinds ++ ownerBinds ++ spenderBinds)
          (← `(doElem| let $name ← (allowance
            (externalArgAddress $token) (externalArgAddress $owner)
            (externalArgAddress $spender) $adv)))
      else if fnName == "totalSupply" && original.size == 1 then
        let (binds, token) ← hoistNested true original[0]!
        wrapBinds binds
          (← `(doElem| let $name ← (totalSupply (externalArgAddress $token) $adv)))
      else
        match ← threadHelperApp? fields constDecls immutableDecls externalDecls
            helpers adversarialHelpers registryOnlyHelpers params locals fn original adv with
        | some _ =>
            let mut binds : Array (Ident × Term) := #[]
            let mut hoisted : Array Term := #[]
            for a in original do
              let (inner, h) ← hoistNested true a
              binds := binds ++ inner
              hoisted := hoisted.push h
            match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                (originalArgsForOverload := original) with
            | some app => wrapBinds binds (← `(doElem| let $name ← $app:term))
            | none =>
                let rhs ← helperCall fn hoisted
                wrapBinds binds (← `(doElem| let $name ← $rhs:term))
        | none =>
          if fnName == "__verityTypedCall" then
            match stx with
            | `(doElem| let $_ ← $rhs:term) =>
                let rewritten ← rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) rhs
                `(doElem| let $name ← $rewritten:term)
            | _ => recurseChildren
          else if fnName == "tryExternalCall" || fnName == "callResult" || fnName == "callExternal"
              || fnName == "externalCall" || fnName == "externalCallBind" then
            match stx with
            | `(doElem| let $_ ← $rhs:term) =>
                hoistBound rhs
                  (fun rewritten => `(doElem| let $name ← $rewritten:term))
                  (fun rewritten => `(doElem| let $name := $rewritten:term))
            | _ => recurseChildren
          else
            let mut rhs : Term := ⟨fn.raw⟩
            for arg in original do
              rhs ← `(term| $rhs $arg)
            hoistLive false rhs fun rewritten => `(doElem| let $name ← $rewritten:term)
  | `(doElem| let $name:ident ← $rhs:term) =>
      match SSADesugar.helperAppSyntaxParts? rhs with
      | some (fn, args) =>
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals fn args adv with
          | some _ =>
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for a in args do
                let (inner, h) ← hoistNested true a
                binds := binds ++ inner
                hoisted := hoisted.push h
              match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                  helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                  (originalArgsForOverload := args) with
              | some app => wrapBinds binds (← `(doElem| let $name ← $app:term))
              | none =>
                  hoistBound rhs
                    (fun rewritten => `(doElem| let $name ← $rewritten:term))
                    (fun rewritten => `(doElem| let $name := $rewritten:term))
          | none =>
              hoistBound rhs
                (fun rewritten => `(doElem| let $name ← $rewritten:term))
                (fun rewritten => `(doElem| let $name := $rewritten:term))
      | none =>
          hoistBound rhs
            (fun rewritten => `(doElem| let $name ← $rewritten:term))
            (fun rewritten => `(doElem| let $name := $rewritten:term))
  | `(doElem| let $pat:term ← $rhs:term) =>
      -- A destructuring bind of an internal helper that takes the call context
      -- (`let (a, b) ← helper x y`) threads the context like the single-name
      -- form above; everything else keeps the generic hoisting path.
      match SSADesugar.helperAppSyntaxParts? rhs with
      | some (fn, args) =>
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals fn args adv with
          | some _ =>
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for a in args do
                let (inner, h) ← hoistNested true a
                binds := binds ++ inner
                hoisted := hoisted.push h
              match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                  helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                  (originalArgsForOverload := args) with
              | some app => wrapBinds binds (← `(doElem| let $pat:term ← $app:term))
              | none =>
                  hoistBound rhs
                    (fun rewritten => `(doElem| let $pat:term ← $rewritten:term))
                    (fun rewritten => `(doElem| let $pat:term := $rewritten:term))
          | none =>
              hoistBound rhs
                (fun rewritten => `(doElem| let $pat:term ← $rewritten:term))
                (fun rewritten => `(doElem| let $pat:term := $rewritten:term))
      | none =>
          hoistBound rhs
            (fun rewritten => `(doElem| let $pat:term ← $rewritten:term))
            (fun rewritten => `(doElem| let $pat:term := $rewritten:term))
  | `(doElem| let mut $name:ident := $rhs:term) =>
      hoistLive true rhs fun rewritten =>
        `(doElem| let mut $name := $rewritten:term)
  | `(doElem| let mut $name:ident : $_ty:term := $rhs:term) =>
      hoistLive true rhs fun rewritten =>
        `(doElem| let mut $name := $rewritten:term)
  | `(doElem| let mut $name:ident : $_ty:term ← $rhs:term)
  | `(doElem| let mut $name:ident ← $rhs:term) =>
      match SSADesugar.helperAppSyntaxParts? rhs with
      | some (fn, args) =>
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals fn args adv with
          | some _ =>
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for a in args do
                let (inner, h) ← hoistNested true a
                binds := binds ++ inner
                hoisted := hoisted.push h
              match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                  helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                  (originalArgsForOverload := args) with
              | some app => wrapBinds binds (← `(doElem| let mut $name ← $app:term))
              | none =>
                  hoistBound rhs
                    (fun rewritten => `(doElem| let mut $name ← $rewritten:term))
                    (fun rewritten => `(doElem| let mut $name := $rewritten:term))
          | none =>
              hoistBound rhs
                (fun rewritten => `(doElem| let mut $name ← $rewritten:term))
                (fun rewritten => `(doElem| let mut $name := $rewritten:term))
      | none =>
          hoistBound rhs
            (fun rewritten => `(doElem| let mut $name ← $rewritten:term))
            (fun rewritten => `(doElem| let mut $name := $rewritten:term))
  | `(doElem| let $name:ident := $rhs:term) =>
      hoistLive true rhs fun rewritten =>
        `(doElem| let $name := $rewritten:term)
  | `(doElem| let $pat:term := $rhs:term) =>
      -- Destructuring an internal helper call with a pure `let`
      -- (`let (a, b) := helper x`) is a monadic bind: the helper returns
      -- `Contract (α × β)`, so it has to run before the pattern can match its
      -- result. Lean's `do` elaborator inserts that bind implicitly only while
      -- the call stays a syntactically flat application; once this traversal
      -- rewrites the callee (`helper_registry adv x`, or a namespace-qualified
      -- callee for a shadowed binder) the implicit lift no longer fires and the
      -- pattern is matched against `Contract (α × β)` instead. Emit the bind
      -- explicitly and reuse the `←` path, which already threads the call.
      if (tupleBinderNames? pat.raw).isSome && rhsIsLocalHelperCall helpers rhs then
        go (← `(doElem| let $pat:term ← $rhs:term)).raw
      else
        hoistLive true rhs fun rewritten =>
          `(doElem| let $pat:term := $rewritten:term)
  | `(doElem| $name:ident := $rhs:term) =>
      hoistLive true rhs fun rewritten =>
        `(doElem| $name:ident := $rewritten:term)
  | `(doElem| $name:ident ← $rhs:term) =>
      match SSADesugar.helperAppSyntaxParts? rhs with
      | some (fn, args) =>
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals fn args adv with
          | some _ =>
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for a in args do
                let (inner, h) ← hoistNested true a
                binds := binds ++ inner
                hoisted := hoisted.push h
              match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                  helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                  (originalArgsForOverload := args) with
              | some app => wrapBinds binds (← `(doElem| $name:ident ← $app:term))
              | none =>
                  hoistBound rhs
                    (fun rewritten => `(doElem| $name:ident ← $rewritten:term))
                    (fun rewritten => `(doElem| $name:ident := $rewritten:term))
          | none =>
              hoistBound rhs
                (fun rewritten => `(doElem| $name:ident ← $rewritten:term))
                (fun rewritten => `(doElem| $name:ident := $rewritten:term))
      | none =>
          hoistBound rhs
            (fun rewritten => `(doElem| $name:ident ← $rewritten:term))
            (fun rewritten => `(doElem| $name:ident := $rewritten:term))
  | `(doElem| if $cond:term then $thenBranch:doSeq else $elseBranch:doSeq) =>
      let rewrittenThen := ⟨← go thenBranch.raw⟩
      let rewrittenElse := ⟨← go elseBranch.raw⟩
      hoistLive true cond fun rewritten =>
        `(doElem| if $rewritten:term then $rewrittenThen:doSeq else $rewrittenElse:doSeq)
  | `(doElem| if $cond:term then $thenBranch:doSeq) =>
      let rewrittenThen := ⟨← go thenBranch.raw⟩
      hoistLive true cond fun rewritten =>
        `(doElem| if $rewritten:term then $rewrittenThen:doSeq else pure ())
  | `(doElem| requireError $cond:term $errorName:ident($args,*)) =>
      let (condBinds, rewrittenCond) ← hoistNested true cond
      let mut argBinds : Array (Ident × Term) := #[]
      let mut rewrittenArgs : Array Term := #[]
      for arg in args.getElems do
        let (inner, rewritten) ← hoistNested true arg
        argBinds := argBinds ++ inner
        rewrittenArgs := rewrittenArgs.push rewritten
      let failure ← wrapBinds argBinds
        (← `(doElem| revertError $errorName:ident($[$rewrittenArgs],*)))
      wrapBinds condBinds
        (← `(doElem| if $rewrittenCond then pure () else do $failure:doElem))
  | `(doElem| revert $errorName:ident($args,*)) =>
      let mut binds : Array (Ident × Term) := #[]
      let mut rewrittenArgs : Array Term := #[]
      for arg in args.getElems do
        let (inner, rewritten) ← hoistNested true arg
        binds := binds ++ inner
        rewrittenArgs := rewrittenArgs.push rewritten
      wrapBinds binds (← `(doElem| revert $errorName:ident($[$rewrittenArgs],*)))
  | `(doElem| revertError $errorName:ident($args,*)) =>
      let mut binds : Array (Ident × Term) := #[]
      let mut rewrittenArgs : Array Term := #[]
      for arg in args.getElems do
        let (inner, rewritten) ← hoistNested true arg
        binds := binds ++ inner
        rewrittenArgs := rewrittenArgs.push rewritten
      wrapBinds binds (← `(doElem| revertError $errorName:ident($[$rewrittenArgs],*)))
  | `(doElem| panic($code:term)) =>
      hoistLive true code fun rewritten => `(doElem| panic($rewritten))
  | `(doElem| return $value:term) =>
      hoistLive true value fun rewritten => `(doElem| return $rewritten:term)
  | `(doElem| ecmBind $names:term $module:term $args:term) =>
      let argList ← expectTermListLiteral args
      let argWords ← argList.mapM (executableEcmArgWords params)
      let resultNames ← expectStringList names
      let ids := resultNames.map (mkIdent ∘ Name.mkSimple)
      if ids.size == 1 then
        let id := ids[0]!
        `(doElem| let $id ← (ecmCallWords $module $adv
          (List.flatten ([ $[$argWords],* ] : List (List Uint256)))))
      else if ids.size == 2 then
        let left := ids[0]!
        let right := ids[1]!
        `(doElem| let ($left, $right) ← (ecmCallPairWords $module $adv
          (List.flatten ([ $[$argWords],* ] : List (List Uint256)))))
      else if ids.isEmpty then
        `(doElem| ecmDoWords $module $adv
          (List.flatten ([ $[$argWords],* ] : List (List Uint256))))
      else
        let idTerms := ids.map (fun id => (⟨id.raw⟩ : Term))
        let rec nestedTuple (terms : List Term) : CommandElabM Term := do
          match terms with
          | [left, right] => `(term| ($left, $right))
          | head :: tail =>
              let rest ← nestedTuple tail
              `(term| ($head, $rest))
          | _ => throwErrorAt names "ECM tuple binding requires at least two results"
        let tuplePattern ← nestedTuple idTerms.toList
        let uintTy ← `(term| Uint256)
        let rec nestedTupleType (terms : List Term) : CommandElabM Term := do
          match terms with
          | [left, right] => `(term| $left × $right)
          | head :: tail =>
              let rest ← nestedTupleType tail
              `(term| $head × $rest)
          | _ => throwErrorAt names "ECM tuple type requires at least two results"
        let tupleType ← nestedTupleType (ids.toList.map (fun _ => uintTy))
        `(doElem| let $tuplePattern:term ← (ecmCallTypedWords (α := $tupleType)
          $module $adv
          (List.flatten ([ $[$argWords],* ] : List (List Uint256)))))
  | `(doElem| $fn:ident $args:term*) =>
      let original := args.map fun arg => (⟨arg.raw⟩ : Term)
      if toString fn.getId == "__verityTypedEffect" then
        match stx with
        | `(doElem| $rhs:term) =>
            let rewritten ← rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) rhs
            `(doElem| $rewritten:term)
        | _ => recurseChildren
      else
        match ← threadHelperApp? fields constDecls immutableDecls externalDecls
          helpers adversarialHelpers registryOnlyHelpers params locals fn original adv with
        | some _ =>
            let mut binds : Array (Ident × Term) := #[]
            let mut hoisted : Array Term := #[]
            for a in original do
              let (inner, h) ← hoistNested true a
              binds := binds ++ inner
              hoisted := hoisted.push h
            match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                (originalArgsForOverload := original) with
            | some app => wrapBinds binds (← `(doElem| $app:term))
            | none =>
                match stx with
                | `(doElem| $stmt:term) =>
                    hoistLive false stmt fun rewritten => `(doElem| $rewritten:term)
                | _ => recurseChildren
        | none =>
            match stx with
            | `(doElem| $stmt:term) =>
                hoistLive false stmt fun rewritten => `(doElem| $rewritten:term)
            | _ => recurseChildren
  | `(doElem| $stmt:term) =>
      match SSADesugar.helperAppSyntaxParts? stmt with
      | some (fn, args) =>
          match ← threadHelperApp? fields constDecls immutableDecls externalDecls
              helpers adversarialHelpers registryOnlyHelpers params locals fn args adv with
          | some _ =>
              let mut binds : Array (Ident × Term) := #[]
              let mut hoisted : Array Term := #[]
              for a in args do
                let (inner, h) ← hoistNested true a
                binds := binds ++ inner
                hoisted := hoisted.push h
              match ← threadHelperApp? fields constDecls immutableDecls externalDecls
                  helpers adversarialHelpers registryOnlyHelpers params locals fn hoisted adv
                  (originalArgsForOverload := args) with
              | some app => wrapBinds binds (← `(doElem| $app:term))
              | none =>
                  hoistLive false stmt fun rewritten => `(doElem| $rewritten:term)
          | none =>
              hoistLive false stmt fun rewritten => `(doElem| $rewritten:term)
      | none =>
          hoistLive false stmt fun rewritten => `(doElem| $rewritten:term)
  | `(term| fun $name:ident => $body:term) =>
      let bodyScope := locals.push (mkTypedLocal (toString name.getId) .uint256)
      let bodyRaw : Syntax ← threadAdversaryThroughExecutableSyntax fields constDecls
        immutableDecls externalDecls helpers adversarialHelpers registryOnlyHelpers params
        bodyScope adv body.raw (linkedContracts := linkedContracts) (registryMode := registryMode)
      let rewrittenBody : Term := ⟨bodyRaw⟩
      (·.raw) <$> `(term| fun $name => $rewrittenBody)
  | `(term| $name:ident $args:term*) =>
      let original := args.map fun arg => (⟨arg.raw⟩ : Term)
      match ← threadHelperApp? fields constDecls immutableDecls externalDecls
          helpers adversarialHelpers registryOnlyHelpers params locals name original adv with
      | some app => pure app.raw
      | none =>
          if isLiveStateExternalCall ⟨stx⟩ registryMode then
            (·.raw) <$> rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) ⟨stx⟩
          else
            recurseChildren
  | _ =>
      let asTerm : Term := ⟨stx⟩
      if isLiveStateExternalCall asTerm registryMode then
        (·.raw) <$> rewriteLinkedCallTerm externalDecls params adv (linkedContracts := linkedContracts) (registryMode := registryMode) asTerm
      else
        recurseChildren

private def mkModelParamsTerm (params : Array ParamDecl) : CommandElabM Term := do
  let xs ← params.mapM fun p => do
    let tyTerm ← match p.ty with
      -- Function/constructor enum inputs keep the uint8 ABI spelling but load
      -- the full word so the injected enum guard observes non-canonical data.
      | .enum _ _ =>
          `(Compiler.CompilationModel.ParamType.newtypeOf "__verity_enum" Compiler.CompilationModel.ParamType.uint256)
      | ty => modelParamTypeTerm ty
    `(Compiler.CompilationModel.Param.mk $(strTerm p.name) $tyTerm)
  `([ $[$xs],* ])

private def storageSlotInnerTypeTerm (ty : StorageType) : CommandElabM Term := do
  let rec mkStorageMappingTy (keys : List MappingKeyType) : CommandElabM Term := do
    match keys with
    | [] => `(Uint256)
    | keyTy :: rest =>
        `(($(← storageKeyTypeContractTerm keyTy) → $(← mkStorageMappingTy rest)))
  match ty with
    | .scalar .uint256 => `(Uint256)
    | .scalar .int256 => `(Uint256)
    | .scalar .uint8 => `(Uint256)
    | .scalar .uint16 => `(Uint256)
    | .scalar (.uintN _) => `(Uint256)
    | .scalar (.intN _) => throwError "narrow integer storage is tracked separately in #2060"
    | .scalar (.bytesN _) => throwError "fixed-bytes storage is tracked separately in #2060"
    | .scalar .address => `(Address)
    | .scalar .bytes32 => throwError "storage field cannot be Bytes32; use Uint256 encoding"
    -- Bool fields store a 0/1 word; executable reads decode `word != 0` (#3104).
    | .scalar .bool => `(Uint256)
    | .scalar .string => throwError "storage field cannot be String; use Uint256 encoding"
    | .scalar .bytes => throwError "storage field cannot be Bytes; use Uint256 encoding"
    | .scalar (.array _) => throwError "storage field cannot be Array; use mapping encodings"
    | .scalar (.fixedArray (.uintN 128) _) => `(List Uint128)
    | .scalar (.fixedArray _ _) => throwError "storage fixed arrays currently support only Uint128 elements"
    | .scalar (.tuple _) => throwError "storage field cannot be Tuple; use mapping encodings"
    | .scalar (.struct _ _) => throwError "storage field cannot be named struct; use mapping encodings"
    | .scalar .unit => throwError "storage field cannot be Unit"
    | .scalar (.newtype _ baseType) =>
        -- Newtypes erased to base type for storage (#1727 Step 3b)
        match baseType with
        | .uint256 => `(Uint256)
        | .address => `(Address)
        | _ => throwError "storage field with newtype base type not supported; use Uint256 or Address"
    | .scalar (.enum _ _) => `(Uint256)
    | .scalar (.adt _ _) => `(Uint256)  -- ADTs stored as tag value in storage (#1727 Step 5b)
    | .dynamicArray .uint256 => `(List Uint256)
    | .dynamicArray .address => `(List Address)
    | .dynamicArray .bool => `(List Bool)
    | .dynamicArray .uint8 => throwError "storage dynamic arrays currently support only Uint256 elements on the macro path"
    | .dynamicArray .bytes32 => `(List Uint256)
    | .mappingAddressToUint256 => `(Address → Uint256)
    | .mappingAddressToEnum _ _ => `(Address → Uint256)
    | .mapping2AddressToAddressToUint256 => `(Address → Address → Uint256)
    | .mapping2AddressToAddressToEnum _ _ => `(Address → Address → Uint256)
    | .mappingUintToUint256 => `(Uint256 → Uint256)
    | .mappingUintToEnum _ _ => `(Uint256 → Uint256)
    | .mappingChain keyTypes => mkStorageMappingTy keyTypes
    | .mappingChainEnum keyTypes _ _ => mkStorageMappingTy keyTypes
    | .mappingStruct keyType _ => `(($(← storageKeyTypeContractTerm keyType) → Uint256))
    | .mappingStruct2 outerKey innerKey _ =>
        `(($(← storageKeyTypeContractTerm outerKey) → $(← storageKeyTypeContractTerm innerKey) → Uint256))

private def mkStorageDefCommand (field : StorageFieldDecl) : CommandElabM Cmd := do
  let storageTy ← storageSlotInnerTypeTerm field.ty
  let fid := field.ident
  `(command| def $fid : _root_.Verity.StorageSlot $storageTy := ⟨$(natTerm field.slotNum)⟩)

private def storageAccessorTypeName (parts : List String) : Ident :=
  mkIdent (Name.mkSimple (String.intercalate "_" parts ++ "_StorageSlots"))

private partial def storageAccessorTreeName : StorageAccessorTree → String
  | .leaf name .. => name
  | .node name _ => name

private partial def storageAccessorTypeCommands
    (path : List String) : StorageAccessorTree → CommandElabM (Array Cmd)
  | .leaf .. => pure #[]
  | .node _ children => do
      let mut cmds : Array Cmd := #[]
      for child in children do
        cmds := cmds ++ (← storageAccessorTypeCommands (path ++ [storageAccessorTreeName child]) child)
      let typeId := storageAccessorTypeName path
      let mut fieldIds : Array Ident := #[]
      let mut fieldTypes : Array Term := #[]
      for child in children do
        fieldIds := fieldIds.push (mkIdent (Name.mkSimple (storageAccessorTreeName child)))
        match child with
        | .leaf _ ty _ =>
            fieldTypes := fieldTypes.push (← `(_root_.Verity.StorageSlot $(← storageSlotInnerTypeTerm ty)))
        | .node name _ =>
            fieldTypes := fieldTypes.push (storageAccessorTypeName (path ++ [name]))
      cmds := cmds.push (← `(command| structure $typeId where
          $[$fieldIds:ident : $fieldTypes:term]*))
      pure cmds

private partial def storageAccessorValueTerm : StorageAccessorTree → CommandElabM Term
  | .leaf _ ty slotNum => do
      `((⟨$(natTerm slotNum)⟩ : _root_.Verity.StorageSlot $(← storageSlotInnerTypeTerm ty)))
  | .node _ children => do
      let fieldIds := children.map (fun child => mkIdent (Name.mkSimple (storageAccessorTreeName child)))
      let values ← children.mapM storageAccessorValueTerm
      `({ $[$fieldIds:ident := $values:term],* })

def mkStorageStructAccessorCommandsPublic
    (accessor : StorageStructAccessorDecl) : CommandElabM (Array Cmd) := do
  let typeCmds ← storageAccessorTypeCommands [accessor.name] accessor.tree
  let rootType := storageAccessorTypeName [accessor.name]
  let rootValue ← storageAccessorValueTerm accessor.tree
  let rootCmd ← `(command| def $(accessor.ident) : $rootType := $rootValue)
  pure (typeCmds.push rootCmd)

private def packedOptionTerm (packed : Option (Nat × Nat)) : CommandElabM Term := do
  match packed with
  | none => `(none)
  | some (offset, width) => `(some ($(natTerm offset), $(natTerm width)))

private def mkStructMemberReadBranches
    (fields : Array StorageFieldDecl)
    (nested : Bool)
    (fallbackTerm : Term) : CommandElabM Term := do
  let mut acc := fallbackTerm
  for field in fields.reverse do
    match nested, field.ty with
    | false, .mappingStruct _ members =>
        for member in members.reverse do
          let packedTerm ← packedOptionTerm member.packed
          acc ← `(if field == $(strTerm field.name) && member == $(strTerm member.name) then
              _root_.Contracts.structMemberAt $(natTerm field.slotNum) $(natTerm member.wordOffset)
                $packedTerm key
            else
              $acc)
    | true, .mappingStruct2 _ _ members =>
        for member in members.reverse do
          let packedTerm ← packedOptionTerm member.packed
          acc ← `(if field == $(strTerm field.name) && member == $(strTerm member.name) then
              _root_.Contracts.structMember2At $(natTerm field.slotNum) $(natTerm member.wordOffset)
                $packedTerm key1 key2
            else
              $acc)
    | _, _ => pure ()
  pure acc

private def mkStructMemberWriteBranches
    (fields : Array StorageFieldDecl)
    (nested : Bool)
    (fallbackTerm : Term) : CommandElabM Term := do
  let mut acc := fallbackTerm
  for field in fields.reverse do
    match nested, field.ty with
    | false, .mappingStruct _ members =>
        for member in members.reverse do
          let packedTerm ← packedOptionTerm member.packed
          acc ← `(if field == $(strTerm field.name) && member == $(strTerm member.name) then
              _root_.Contracts.setStructMemberAt $(natTerm field.slotNum) $(natTerm member.wordOffset)
                $packedTerm key value
            else
              $acc)
    | true, .mappingStruct2 _ _ members =>
        for member in members.reverse do
          let packedTerm ← packedOptionTerm member.packed
          acc ← `(if field == $(strTerm field.name) && member == $(strTerm member.name) then
              _root_.Contracts.setStructMember2At $(natTerm field.slotNum) $(natTerm member.wordOffset)
                $packedTerm key1 key2 value
            else
              $acc)
    | _, _ => pure ()
  pure acc

private def hasStructMapping (fields : Array StorageFieldDecl) : Bool :=
  fields.any fun field =>
    match field.ty with
    | .mappingStruct _ _ => true
    | _ => false

private def hasStructMapping2 (fields : Array StorageFieldDecl) : Bool :=
  fields.any fun field =>
    match field.ty with
    | .mappingStruct2 _ _ _ => true
    | _ => false

def mkExecutableStructMappingCommandsPublic (fields : Array StorageFieldDecl) :
    CommandElabM (Array Cmd) := do
  let mut cmds : Array Cmd := #[]
  if hasStructMapping fields then
    let readFallback : Term ← `(pure default)
    let writeFallback : Term ← `(pure ())
    let readBranches ← mkStructMemberReadBranches fields false readFallback
    let writeBranches ← mkStructMemberWriteBranches fields false writeFallback
    cmds := cmds.push (← `(command|
      def structMember {κ α : Type} [Inhabited α] [_root_.Contracts.StorageKey κ]
          [_root_.Contracts.StorageWord α] (field : String) (key : κ) (member : String) :
          Verity.Contract α :=
        $readBranches))
    cmds := cmds.push (← `(command|
      def setStructMember {κ α : Type} [_root_.Contracts.StorageKey κ]
          [_root_.Contracts.StorageWord α] (field : String) (key : κ) (member : String)
          (value : α) : Verity.Contract Unit :=
        $writeBranches))
  if hasStructMapping2 fields then
    let readFallback : Term ← `(pure default)
    let writeFallback : Term ← `(pure ())
    let readBranches ← mkStructMemberReadBranches fields true readFallback
    let writeBranches ← mkStructMemberWriteBranches fields true writeFallback
    cmds := cmds.push (← `(command|
      def structMember2 {κ₁ κ₂ α : Type} [Inhabited α] [_root_.Contracts.StorageKey κ₁]
          [_root_.Contracts.StorageKey κ₂] [_root_.Contracts.StorageWord α] (field : String)
          (key1 : κ₁) (key2 : κ₂) (member : String) : Verity.Contract α :=
        $readBranches))
    cmds := cmds.push (← `(command|
      def setStructMember2 {κ₁ κ₂ α : Type} [_root_.Contracts.StorageKey κ₁]
          [_root_.Contracts.StorageKey κ₂] [_root_.Contracts.StorageWord α] (field : String)
          (key1 : κ₁) (key2 : κ₂) (member : String) (value : α) : Verity.Contract Unit :=
        $writeBranches))
  pure cmds

private def mkModelFieldTerm (field : StorageFieldDecl) : CommandElabM Term := do
  let packedTerm ←
    match field.packedBits with
    | none => `(none)
    | some (offset, width) =>
        `(some { offset := $(natTerm offset), width := $(natTerm width) })
  let transientTerm ← if field.isTransient then `(true) else `(false)
  `(Compiler.CompilationModel.Field.mk
      $(strTerm field.name)
      $(← modelFieldTypeTerm field.ty)
      $transientTerm
      (some $(natTerm field.slotNum))
      $packedTerm
      [])

private def mkModelErrorTerm (err : ErrorDecl) : CommandElabM Term := do
  let paramTerms ← err.params.mapM modelParamTypeTerm
  `(Compiler.CompilationModel.ErrorDef.mk
      $(strTerm err.name)
      [ $[$paramTerms],* ])

private def mkModelEventParamTerm (param : EventParamDecl) : CommandElabM Term := do
  let tyTerm ← modelParamTypeTerm param.ty
  let kindTerm ←
    if param.isIndexed then
      `(Compiler.CompilationModel.EventParamKind.indexed)
    else
      `(Compiler.CompilationModel.EventParamKind.unindexed)
  `(Compiler.CompilationModel.EventParam.mk
      $(strTerm param.name)
      $tyTerm
      $kindTerm)

private def mkModelEventTerm (ev : EventDecl) : CommandElabM Term := do
  let paramTerms ← ev.params.mapM mkModelEventParamTerm
  `(Compiler.CompilationModel.EventDef.mk
      $(strTerm ev.name)
      [ $[$paramTerms],* ])

private def mkModelExternalTerm (ext : ExternalDecl) : CommandElabM Term := do
  let paramTerms ← ext.params.mapM modelParamTypeTerm
  let returnTerms ← ext.returnTys.mapM modelParamTypeTerm
  let returnTypeTerm ←
    match ext.returnTys.toList with
    | [] => `(none)
    | [retTy] => `(some $(← modelParamTypeTerm retTy))
    | _ => `(none)
  let linkModeTerm ←
    match ext.linkMode with
    | .external => `(Compiler.CompilationModel.ForeignLinkMode.external)
    | .objectLinked => `(Compiler.CompilationModel.ForeignLinkMode.objectLinked)
    | .inline => `(Compiler.CompilationModel.ForeignLinkMode.inline)
    | .compilerRuntime => `(Compiler.CompilationModel.ForeignLinkMode.compilerRuntime)
  `( ({
      name := $(strTerm ext.name)
      params := [ $[$paramTerms],* ]
      returnType := $returnTypeTerm
      «returns» := [ $[$returnTerms],* ]
      proofStatus := Compiler.ProofStatus.assumed
      axiomNames := []
      linkMode := $linkModeTerm
    } : Compiler.CompilationModel.ExternalFunction) )

private def mkModelLocalObligationTerm (obligation : LocalObligationDecl) : CommandElabM Term := do
  let proofStatusTerm ←
    match obligation.proofStatus with
    | .proved => `(Compiler.ProofStatus.proved)
    | .assumed => `(Compiler.ProofStatus.assumed)
    | .unchecked => `(Compiler.ProofStatus.unchecked)
  `(Compiler.CompilationModel.LocalObligation.mk
      $(strTerm obligation.name)
      $(strTerm obligation.obligation)
      $proofStatusTerm)

private def termSource (term : Term) : String :=
  (term.raw.reprint.getD (toString term.raw)).trimAscii.toString

private def isIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

private def sanitizeObligationPart (s : String) : String :=
  let chars := s.toList.map fun c => if isIdentChar c then c else '_'
  let collapsed := chars.foldl
    (fun acc c =>
      match acc.getLast? with
      | some '_' => if c == '_' then acc else acc ++ [c]
      | _ => acc ++ [c])
    []
  let trimmed := (collapsed.dropWhile (· == '_')).reverse.dropWhile (· == '_') |>.reverse
  let rendered := String.ofList trimmed
  if rendered.isEmpty then "expr" else rendered

private def checkedArithmeticApp? (term : Term) : Option (String × String × Term × Term) :=
  match stripParens term with
  | `(term| safeAdd $a:term $b:term) =>
      some ("add_no_overflow", "Verity.Proofs.Stdlib.Math.CheckedArithmetic.AddNoOverflow", a, b)
  | `(term| safeSub $a:term $b:term) =>
      some ("sub_no_underflow", "Verity.Proofs.Stdlib.Math.CheckedArithmetic.SubNoUnderflow", a, b)
  | `(term| safeMul $a:term $b:term) =>
      some ("mul_no_overflow", "Verity.Proofs.Stdlib.Math.CheckedArithmetic.MulNoOverflow", a, b)
  | `(term| addPanic $a:term $b:term) =>
      some ("add_no_overflow", "Verity.Proofs.Stdlib.Math.CheckedArithmetic.AddNoOverflow", a, b)
  | `(term| subPanic $a:term $b:term) =>
      some ("sub_no_underflow", "Verity.Proofs.Stdlib.Math.CheckedArithmetic.SubNoUnderflow", a, b)
  | `(term| mulPanic $a:term $b:term) =>
      some ("mul_no_overflow", "Verity.Proofs.Stdlib.Math.CheckedArithmetic.MulNoOverflow", a, b)
  | _ => none

private partial def collectCheckedArithmeticApps (stx : Syntax) : Array (String × String × Term × Term) :=
  let here :=
    match checkedArithmeticApp? ⟨stx⟩ with
    | some app => #[app]
    | none => #[]
  stx.getArgs.foldl
    (fun acc child => acc ++ collectCheckedArithmeticApps child)
    here

private def generatedArithmeticObligationsFromSyntax
    (owner : String)
    (bodies : Array Syntax) : Array LocalObligationDecl :=
  let apps := bodies.foldl
    (fun acc body => acc ++ collectCheckedArithmeticApps body)
    #[]
  let apps := apps.foldl
    (fun acc app =>
      let (kind, pred, lhs, rhs) := app
      let duplicate := acc.any fun prev =>
        let (prevKind, prevPred, prevLhs, prevRhs) := prev
        prevKind == kind && prevPred == pred &&
          termSource prevLhs == termSource lhs &&
          termSource prevRhs == termSource rhs
      if duplicate then acc else acc.push app)
    #[]
  apps.mapIdx fun idx (kind, pred, lhs, rhs) =>
    let name :=
      s!"checked_arithmetic_{sanitizeObligationPart owner}_{idx + 1}_{kind}"
    let obligation :=
      s!"Prove `{pred} ({termSource lhs}) ({termSource rhs})` for the checked arithmetic operation emitted at this entrypoint."
    { ident := mkIdent (Name.mkSimple name)
      name := name
      obligation := obligation
      proofStatus := .assumed }

private def generatedArithmeticObligations
    (owner : String)
    (body : Term) : Array LocalObligationDecl :=
  generatedArithmeticObligationsFromSyntax owner #[body.raw]

private def mergeGeneratedLocalObligations
    (declared generated : Array LocalObligationDecl) : Array LocalObligationDecl :=
  generated.foldl
    (fun acc obligation =>
      if acc.any (fun prev => prev.name == obligation.name) then acc else acc.push obligation)
    declared

private def functionLocalObligationsWithArithmetic (fn : FunctionDecl) : Array LocalObligationDecl :=
  mergeGeneratedLocalObligations fn.localObligations (generatedArithmeticObligations fn.name fn.body)

private def immutableInitArithmeticBodies (immutableDecls : Array ImmutableDecl) : Array Syntax :=
  immutableDecls.map (fun imm => imm.body.raw)

private def constructorLocalObligationsWithArithmetic
    (ctor : ConstructorDecl)
    (immutableDecls : Array ImmutableDecl) : Array LocalObligationDecl :=
  let bodies := immutableInitArithmeticBodies immutableDecls |>.push ctor.body.raw
  mergeGeneratedLocalObligations ctor.localObligations
    (generatedArithmeticObligationsFromSyntax "constructor" bodies)

private def synthesizedConstructorLocalObligationsWithArithmetic
    (immutableDecls : Array ImmutableDecl) : Array LocalObligationDecl :=
  generatedArithmeticObligationsFromSyntax "constructor"
    (immutableInitArithmeticBodies immutableDecls)

private def mkAdtVariantTerm (variant : AdtVariantDecl) (tag : Nat) : CommandElabM Term := do
  let fieldTerms ← variant.fields.mapM fun p => do
    let tyTerm ← modelParamTypeTerm p.ty
    `(Compiler.CompilationModel.Param.mk $(strTerm p.name) $tyTerm)
  `(Compiler.CompilationModel.AdtVariant.mk
      $(strTerm variant.name)
      $(natTerm tag)
      [ $[$fieldTerms],* ])

private def mkAdtTypeDefTerm (adtDecl : AdtDecl) : CommandElabM Term := do
  let mut variantTerms : Array Term := #[]
  for (variant, idx) in adtDecl.variants.zipIdx do
    variantTerms := variantTerms.push (← mkAdtVariantTerm variant idx)
  `(Compiler.CompilationModel.AdtTypeDef.mk
      $(strTerm adtDecl.name)
      [ $[$variantTerms],* ])

private partial def collectQualifiedFunctionAppsFromSyntax (interfaceParamNames : Array String) (stx : Syntax) : Array Name :=
  let fromChildren : Array Name :=
    match stx with
    | .node _ _ args =>
        args.foldl (fun acc child => acc ++ collectQualifiedFunctionAppsFromSyntax interfaceParamNames child) #[]
    | _ => #[]
  match stx with
  | .node _ `Lean.Parser.Term.app args =>
      match args.getD 0 Syntax.missing with
      | .ident _ _ raw _ =>
          let components := nameComponents raw
          if isQualifiedFunctionName raw && (nameComponents raw).head? != some "Verity" &&
              !interfaceParamNames.contains (components.headD "") &&
              !startsWithLowercaseAscii (components.headD "") &&
              !raw.toString.endsWith ".mk" then
            fromChildren.push raw
          else
            fromChildren
      | _ => fromChildren
  | _ => fromChildren

private def uniqueNames (names : Array Name) : Array Name :=
  names.foldl
    (fun acc name => if acc.any (· == name) then acc else acc.push name)
    #[]

private def collectQualifiedFunctionAppsFromFunction (fn : FunctionDecl) : Array Name :=
  collectQualifiedFunctionAppsFromSyntax
    (fn.params.filterMap fun p => p.interfaceName?.map (fun _ => p.name))
    fn.body.raw

private def collectQualifiedFunctionAppsFromConstructor (ctor : ConstructorDecl) : Array Name :=
  collectQualifiedFunctionAppsFromSyntax #[] ctor.body.raw

private def mkQualifiedInternalFunctionTerm
    (usedNames : List String)
    (name : Name) : CommandElabM Term := do
  let modelIdent : Ident := mkIdent (qualifiedFunctionModelName name)
  `(({ $modelIdent with
        name := $(strTerm (qualifiedInternalHelperNameFromUsed usedNames name))
        isInternal := true } : Compiler.CompilationModel.FunctionSpec))

private def mkSpecCommand
    (contractName : String)
    (fields : Array StorageFieldDecl)
    (roleDecls : Array RoleDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (ctor : Option ConstructorDecl)
    (modifiers : Array ModifierDecl)
    (functions : Array FunctionDecl)
    (adtDecls : Array AdtDecl)
    (storageNamespace : Option Nat)
    (specIdent : Ident := mkIdent (Name.mkSimple "spec"))
    (translationFields : Array StorageFieldDecl := fields)
    (translationErrorDecls : Array ErrorDecl := errorDecls)
    (translationConstDecls : Array ConstantDecl := constDecls)
    (translationImmutableDecls : Array ImmutableDecl := immutableDecls)
    (translationExternalDecls : Array ExternalDecl := externalDecls)
    (translationFunctions : Array FunctionDecl := functions)
    (constructorImmutableDecls : Array ImmutableDecl := immutableDecls)
    (strictCalls : Bool := false) : CommandElabM Cmd := do
  let immutableTerms ← immutableDecls.mapM fun imm => do
    let tyTerm ← modelParamTypeTerm imm.ty
    let initTerm ← translatePureExpr fields constDecls #[] (ctor.map (·.params) |>.getD #[]) #[] imm.body
    `(({ name := $(strTerm imm.name), ty := $tyTerm, init := $initTerm } :
        Compiler.CompilationModel.ImmutableSpec))
  let fieldTerms ← fields.mapM mkModelFieldTerm
  let roleTerms ← roleDecls.mapM fun role => do
    let kindTerm ← match role.kind with
      | .scalarAddress => `(Compiler.CompilationModel.RoleKind.scalarAddress)
      | .mappingAddressToUint256 => `(Compiler.CompilationModel.RoleKind.mappingAddressToUint256)
    `(({ name := $(strTerm role.name), field := $(strTerm role.fieldName), kind := $kindTerm } :
        Compiler.CompilationModel.RoleDecl))
  let errorTerms ← errorDecls.mapM mkModelErrorTerm
  let eventTerms ← eventDecls.mapM mkModelEventTerm
  let externalTerms ← externalDecls.mapM mkModelExternalTerm
  let constructorTerm ←
    match ctor, constructorImmutableDecls.isEmpty with
    | none, true => `(none)
    | some ctor, _ =>
        let ctorParams ← mkModelParamsTerm ctor.params
        let ctorPayable ← if ctor.isPayable then `(true) else `(false)
        let ctorLocalObligationTerms ←
          (constructorLocalObligationsWithArithmetic ctor constructorImmutableDecls).mapM mkModelLocalObligationTerm
        let immutableInitTerms ← immutableInitStmtTerms
          translationFields translationConstDecls constructorImmutableDecls ctor.params
        let ctorBodyTerms ← translateConstructorBodyToStmtTerms
          translationFields translationErrorDecls translationConstDecls
          translationImmutableDecls translationExternalDecls translationFunctions ctor
        let enumGuardCount := ctor.params.countP fun param =>
          match param.ty with | .enum _ _ => true | _ => false
        let ctorAllTerms := ctorBodyTerms.take enumGuardCount ++ immutableInitTerms ++
          ctorBodyTerms.drop enumGuardCount
        `(some {
          params := $ctorParams
          isPayable := $ctorPayable
          localObligations := [ $[$ctorLocalObligationTerms],* ]
          body := [ $[$ctorAllTerms],* ]
        })
    | none, false =>
        let immutableInitTerms ← immutableInitStmtTerms
          translationFields translationConstDecls constructorImmutableDecls #[]
        let ctorLocalObligationTerms ←
          (synthesizedConstructorLocalObligationsWithArithmetic constructorImmutableDecls).mapM mkModelLocalObligationTerm
        `(some {
          params := []
          isPayable := false
          localObligations := [ $[$ctorLocalObligationTerms],* ]
          body := [ $[$immutableInitTerms],* ]
        })
  let publicFunctions := functions.filter (fun fn => !fn.isInternal)
  let functionModelIds ← publicFunctions.mapM fun fn => mkSuffixedIdent fn.ident "_model"
  let internalFunctionTerms ← functions.filterMapM fun fn => do
    if supportsInternalHelperSpec fn then
      let modelBodyName ← mkSuffixedIdent fn.ident "_modelBody"
      let modelParams ← mkModelParamsTerm fn.params
      let localObligationTerms ← (functionLocalObligationsWithArithmetic fn).mapM mkModelLocalObligationTerm
      let payableTerm ← if fn.isPayable then `(true) else `(false)
      let viewTerm ← if fn.isView then `(true) else `(false)
      let pureTerm ← if fn.isPure then `(true) else `(false)
      let noExternalCallsTerm ← if fn.noExternalCalls then `(true) else `(false)
      -- The internal helper shadow runs *inside* an already-guarded call
      -- chain (the transient-storage reentrancy guard is attached at the
      -- external dispatch boundary via `attachNonReentrantGuard`, #1893),
      -- so it must drop `nonReentrantLock` to avoid double-guarding /
      -- false "internal nonreentrant" rejection at the
      -- compilation-model boundary. We propagate the CEI exemption that
      -- the public spec would have got from `nonReentrantLock` onto the
      -- shadow as `allowPostInteractionWrites := true` instead, so the
      -- shared body — which may legitimately contain post-external-call
      -- state writes once the public path has a guard — still validates
      -- through the shadow.
      let shadowAllowPostInteractionWritesTerm ←
        if fn.nonReentrantLock.isSome || fn.allowPostInteractionWrites then
          `(true)
        else
          `(false)
      let ceiSafeTerm ← if fn.ceiSafe then `(true) else `(false)
      -- The internal helper shadow drops `nonReentrantLock` (the transient guard
      -- only runs at the external dispatch boundary), so the cross-function
      -- reentrancy gate would reject any external call it makes. The public entry
      -- is already protected — by its `nonreentrant` guard or its own
      -- `reentrancy_trusted` assertion — so propagate a `reentrancyTrusted` flag
      -- onto the shadow to record that its external calls run under that
      -- protection. When the public function carried neither, the public spec
      -- itself fails the gate first, so this never masks an unguarded entry.
      -- For a *lock-only* function (`nonReentrantLock` set, no
      -- `reentrancy_trusted`) the lock protection is local to the guarded entry
      -- and does NOT survive on the lock-free shadow, so the shadow is rendered
      -- unreachable: `ensureCallableAsInternalHelper` rejects any internal call
      -- to such a function at lowering. The `reentrancyTrusted` flag below is
      -- therefore only ever consumed for functions the author globally asserted
      -- `reentrancy_trusted`, where the lock-free internal path is sound.
      let shadowReentrancyTrustedTerm ←
        if fn.nonReentrantLock.isSome || fn.reentrancyTrusted then
          `(true)
        else
          `(false)
      let requiresRoleTerm ← match fn.requiresRole with
        | some roleIdent => `(some $(strTerm (toString roleIdent.getId)))
        | none => `(none)
      let internalModifiesTerms : Array Term := fn.modifies.map fun ident => strTerm (toString ident.getId)
      let returnTypeTerm ← modelReturnTypeTerm fn.returnTy
      let returnsTerm ← modelReturnsTerm fn.returnTy
      -- Internal helper shadow specs (for calls via `internalCall`) inherit most
      -- metadata from the public function. For `nonreentrant` functions the lock
      -- annotation is cleared on the shadow (the transient guard is only injected
      -- at the external dispatch boundary via `attachNonReentrantGuard` in
      -- Dispatch); CEI exemption is instead carried via `allowPostInteractionWrites`.
      -- This allows legitimate intra-contract / same-function calls through the
      -- shadow while the public entry remains protected against external reentrancy.
      -- (Addresses "Shadow guard blocks same-function calls" follow-up to #1893.)
      pure <| some (← `( ({
        name := $(strTerm (internalHelperSpecNameFor fn))
        params := $modelParams
        returnType := $returnTypeTerm
        «returns» := $returnsTerm
        isPayable := $payableTerm
        isView := $viewTerm
        isPure := $pureTerm
        noExternalCalls := $noExternalCallsTerm
        allowPostInteractionWrites := $shadowAllowPostInteractionWritesTerm
        nonReentrantLock := none
        ceiSafe := $ceiSafeTerm
        reentrancyTrusted := $shadowReentrancyTrustedTerm
        requiresRole := $requiresRoleTerm
        modifies := [ $[$internalModifiesTerms],* ]
        localObligations := [ $[$localObligationTerms],* ]
        body := $modelBodyName
        isInternal := true
      } : Compiler.CompilationModel.FunctionSpec) ))
    else
      pure none
  let modifierFunctionTerms ← modifiers.mapM fun modDecl => do
    let bodyTerms ←
      match modDecl.body with
      | `(term| do $[$elems:doElem]*) =>
          pure (← (translateDoElems translationFields translationConstDecls
            translationImmutableDecls translationExternalDecls
            translationErrorDecls translationFunctions .unit #[] #[] #[] elems)).1
      | _ => throwErrorAt modDecl.body "modifier body must be a do block"
    let bodyTerms := bodyTerms.push (← `(Compiler.CompilationModel.Stmt.stop))
    `( ({
        name := $(strTerm (modifierInternalName modDecl.name))
        params := []
        returnType := none
        «returns» := []
        isPayable := false
        isView := false
        isPure := false
        noExternalCalls := false
        allowPostInteractionWrites := false
        nonReentrantLock := none
        ceiSafe := false
        requiresRole := none
        modifies := []
        localObligations := []
        body := [ $[$bodyTerms],* ]
        isInternal := true
      } : Compiler.CompilationModel.FunctionSpec) )
  let qualifiedFunctionNames :=
    uniqueNames <|
      (functions.foldl (fun acc fn => acc ++ collectQualifiedFunctionAppsFromFunction fn) #[]) ++
      (match ctor with
      | some ctorDecl => collectQualifiedFunctionAppsFromConstructor ctorDecl
      | none => #[])
  let localInternalFunctionNames := (functions.map internalHelperSpecNameFor).toList
  let qualifiedInternalFunctionTerms ←
    qualifiedFunctionNames.mapM (mkQualifiedInternalFunctionTerm localInternalFunctionNames)
  let adtTypeTerms ← adtDecls.mapM mkAdtTypeDefTerm
  let functionModelTerms : Array Term := functionModelIds.map fun id => ⟨id.raw⟩
  let allFunctionTerms := functionModelTerms ++ internalFunctionTerms ++ modifierFunctionTerms ++ qualifiedInternalFunctionTerms
  let namespaceTerm ← match storageNamespace with
    | some ns => `(some $(natTerm ns))
    | none => `(none)
  let strictCallsTerm ← if strictCalls then `(true) else `(false)
  `(command| def $specIdent : Compiler.CompilationModel.CompilationModel := {
    name := $(strTerm contractName)
    fields := [ $[$fieldTerms],* ]
    «immutables» := [ $[$immutableTerms],* ]
    «roles» := [ $[$roleTerms],* ]
    «errors» := [ $[$errorTerms],* ]
    «events» := [ $[$eventTerms],* ]
    «constructor» := $constructorTerm
    functions := [ $[$allFunctionTerms],* ]
    «externals» := [ $[$externalTerms],* ]
    adtTypes := [ $[$adtTypeTerms],* ]
    storageNamespace := $namespaceTerm
    strictCalls := $strictCallsTerm
  })

private def mkFindIdxFieldSimpCommands
    (contractIdent : Ident)
    (fields : Array StorageFieldDecl) : CommandElabM (Array Cmd) := do
  let contractName := toString contractIdent.getId
  let fieldTerms ← fields.mapM mkModelFieldTerm
  let fieldListTerm : Term ← `(([ $[$fieldTerms],* ] : List Compiler.CompilationModel.Field))
  let mut cmds : Array Cmd := #[]
  let mut idx := 0
  for field in fields do
    let baseName := s!"findIdx_{field.name}_{contractName}"
    let theoremName := mkIdent (Name.mkSimple baseName)
    let theoremNameDecide := mkIdent (Name.mkSimple (baseName ++ "_decide"))
    let idxTerm := natTerm idx
    let fieldNameTerm := strTerm field.name

    let eqCmd : Cmd ← `(command|
      @[simp] theorem $theoremName :
          List.findIdx? (fun x : Compiler.CompilationModel.Field => x.name == $fieldNameTerm)
            $fieldListTerm = some $idxTerm := by
        decide)
    cmds := cmds.push eqCmd

    let decideCmd : Cmd ← `(command|
      @[simp] theorem $theoremNameDecide :
          List.findIdx? (fun x : Compiler.CompilationModel.Field => decide (x.name = $fieldNameTerm))
            $fieldListTerm = some $idxTerm := by
        decide)
    cmds := cmds.push decideCmd
    idx := idx + 1
  pure cmds

private def mkFindIdxParamSimpCommandsForScope
    (contractName : String)
    (scopeName : String)
    (params : Array ParamDecl) : CommandElabM (Array Cmd) := do
  let paramNameTerms : Array Term := params.map (fun p => strTerm p.name)
  let paramListTerm : Term ← `(([ $[$paramNameTerms],* ] : List String))
  let mut cmds : Array Cmd := #[]
  let mut idx := 0
  for param in params do
    let baseName := s!"findIdx_param_{param.name}_{scopeName}_{contractName}"
    let theoremName := mkIdent (Name.mkSimple baseName)
    let theoremNameDecide := mkIdent (Name.mkSimple (baseName ++ "_decide"))
    let idxTerm := natTerm idx
    let paramNameTerm := strTerm param.name

    let eqCmd : Cmd ← `(command|
      @[simp] theorem $theoremName :
          List.findIdx? (fun x => x == $paramNameTerm)
            $paramListTerm = some $idxTerm := by
        decide)
    cmds := cmds.push eqCmd

    let decideCmd : Cmd ← `(command|
      @[simp] theorem $theoremNameDecide :
          List.findIdx? (fun x => decide (x = $paramNameTerm))
            $paramListTerm = some $idxTerm := by
        decide)
    cmds := cmds.push decideCmd
    idx := idx + 1
  pure cmds

private def mkFindIdxParamSimpCommands
    (contractIdent : Ident)
    (ctor : Option ConstructorDecl)
    (functions : Array FunctionDecl) : CommandElabM (Array Cmd) := do
  let contractName := toString contractIdent.getId
  let mut cmds : Array Cmd := #[]
  match ctor with
  | some ctorDecl =>
      let ctorCmds ← mkFindIdxParamSimpCommandsForScope contractName "constructor" ctorDecl.params
      cmds := cmds ++ ctorCmds
  | none => pure ()
  for fn in functions do
    let fnCmds ← mkFindIdxParamSimpCommandsForScope contractName (toString fn.ident.getId) fn.params
    cmds := cmds ++ fnCmds
  pure cmds

/-- Compute the storage namespace for a contract.
    `storageNamespace("Foo") = keccak256("Foo.storage.v0")` as a 256-bit Nat.
    The result can be used as a base offset so different contracts never collide
    in the shared 2^256 storage address space.
    (#1730, Axis 4 Step 4a) -/
def computeStorageNamespace (contractName : String) : Nat :=
  KeccakEngine.keccak256_str_nat s!"{contractName}.storage.v0"

/-- Compute a storage namespace from an explicit user-provided namespace key. -/
def computeStorageNamespaceKey (key : String) : Nat :=
  KeccakEngine.keccak256_str_nat key

private def natToBytes32BE (n : Nat) : ByteArray :=
  let bytes := (List.range 32).map fun idx =>
    UInt8.ofNat ((n / (256 ^ (31 - idx))) % 256)
  ⟨bytes.toArray⟩

/-- Compute an ERC-7201 namespace root:
    `keccak256(abi.encode(uint256(keccak256(key)) - 1)) & ~bytes32(uint256(0xff))`. -/
def computeERC7201StorageNamespaceKey (key : String) : Nat :=
  let keyHash := KeccakEngine.keccak256_str_nat key
  let encoded := natToBytes32BE (keyHash - 1)
  let slotHash := KeccakEngine.byteArrayToNatBE (KeccakEngine.keccak256 encoded)
  (slotHash / 256) * 256

private def defaultStorageNamespaceEnabled : CommandElabM Bool := do
  pure (verity.storageNamespace.default.get (← getOptions))

private def namespaceOffsetFromSpec
    (contractName : Ident) (spec : TSyntax `verityNamespaceSpec) : CommandElabM (Option Nat) := do
  match spec with
  | `(verityNamespaceSpec| storage_namespace erc7201 $customKey:str) =>
      match customKey.raw.isStrLit? with
      | some key => pure (some (computeERC7201StorageNamespaceKey key))
      | none => throwErrorAt customKey "expected storage namespace string literal"
  | `(verityNamespaceSpec| storage_namespace $customKey:str) =>
      match customKey.raw.isStrLit? with
      | some key => pure (some (computeStorageNamespaceKey key))
      | none => throwErrorAt customKey "expected storage namespace string literal"
  | `(verityNamespaceSpec| storage_namespace legacy) =>
      pure none
  | `(verityNamespaceSpec| storage_namespace) =>
      pure (some (computeStorageNamespace (toString contractName.getId)))
  | _ =>
      throwErrorAt spec "unsupported storage namespace syntax"

private def namespaceOffsetFromStorageItem?
    (contractName : Ident) (item : TSyntax `verityStorageItem) : CommandElabM (Option Nat) := do
  match item with
  | `(verityStorageItem| storage_namespace erc7201 $customKey:str) =>
      match customKey.raw.isStrLit? with
      | some key => pure (some (computeERC7201StorageNamespaceKey key))
      | none => throwErrorAt customKey "expected storage namespace string literal"
  | `(verityStorageItem| storage_namespace $customKey:str) =>
      match customKey.raw.isStrLit? with
      | some key => pure (some (computeStorageNamespaceKey key))
      | none => throwErrorAt customKey "expected storage namespace string literal"
  | `(verityStorageItem| storage_namespace) =>
      pure (some (computeStorageNamespace (toString contractName.getId)))
  | _ => pure none

private def storageFieldFromItem?
    (item : TSyntax `verityStorageItem) : CommandElabM (Option (TSyntax `verityStorageField)) := do
  match item with
  | `(verityStorageItem| $name:ident : $ty:term := slot $slotNum:num) =>
      pure (some (← `(verityStorageField| $name:ident : $ty:term := slot $slotNum:num)))
  | _ => pure none

private partial def offsetStorageAccessorTree (offset : Nat) : StorageAccessorTree → StorageAccessorTree
  | .leaf name ty slotNum => .leaf name ty (slotNum + offset)
  | .node name children => .node name (children.map (offsetStorageAccessorTree offset))

structure ParsedContractSyntax where
  contractName : Ident
  parentName? : Option Ident := none
  /-- Direct `is` parents, left to right. -/
  parentNames : Array Ident := #[]
  /-- Fully-qualified ancestor names including this contract. Used to reject
      diamonds under multi-parent `is`. -/
  flattenedAncestors : Array Name := #[]
  newtypeDecls : Array NewtypeDecl
  structDecls : Array StructDecl
  adtDecls : Array AdtDecl
  fields : Array StorageFieldDecl
  roleDecls : Array RoleDecl
  storageStructAccessors : Array StorageStructAccessorDecl
  errorDecls : Array ErrorDecl
  eventDecls : Array EventDecl
  constDecls : Array ConstantDecl
  immutableDecls : Array ImmutableDecl
  interfaceDecls : Array InterfaceDecl
  linkedContracts : Array LinkedContractDecl := #[]
  externalDecls : Array ExternalDecl
  ctor : Option ConstructorDecl
  modifiers : Array ModifierDecl
  functions : Array FunctionDecl
  storageNamespace : Option Nat
  /-- `strict_calls`: no callee failure may be swallowed. Inherited: a contract is
      strict when it or any `is` ancestor declares it. -/
  strictCalls : Bool := false
  isMixin : Bool := false
  includes : Array Ident := #[]
  resolvedIncludes : Array Name := #[]

abbrev ContractSyntaxRegistry := List (Name × ParsedContractSyntax)

private def addContractSyntaxEntry
    (state : ContractSyntaxRegistry) (entry : Name × ParsedContractSyntax) : ContractSyntaxRegistry :=
  entry :: state.filter (fun prior => prior.1 != entry.1)

initialize contractSyntaxExt : SimplePersistentEnvExtension
    (Name × ParsedContractSyntax) ContractSyntaxRegistry ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addContractSyntaxEntry
    addImportedFn := fun entries =>
      mkStateFromImportedEntries addContractSyntaxEntry [] entries
  }

def registerContractSyntax (name : Name) (parsed : ParsedContractSyntax) : CommandElabM Unit :=
  modifyEnv fun env => contractSyntaxExt.addEntry env (name, parsed)

private def lookupContractSyntax (name : Name) : CommandElabM (Option ParsedContractSyntax) := do
  pure (contractSyntaxExt.getState (← getEnv)
    |>.find? (fun entry => entry.1 == name) |>.map (·.2))

def lookupContractSyntaxPublic (name : Name) : CommandElabM (Option ParsedContractSyntax) :=
  lookupContractSyntax name

private def doElems (body : Term) : CommandElabM (Array (TSyntax `doElem)) := do
  match body with
  | `(term| do $[$elems:doElem]*) => pure elems
  | _ => throwErrorAt body "constructor body must be a do block"

private partial def localBinderNames (stx : Syntax) : CommandElabM (Array String) := do
  let here ←
    if stx.getKind == `Lean.Parser.Term.doLet then
      let binder := stx[3][0][0]
      match binder with
      | .ident _ raw _ _ => pure #[raw.toString]
      | .node _ `Lean.Parser.Term.letId #[.ident _ raw _ _] => pure #[raw.toString]
      | _ => pure <| (tupleBinderNames? binder).getD #[] |>.filterMap id
    else if stx.getKind == `Lean.Parser.Term.doLetArrow then
      let binder := stx[3][0]
      match binder with
      | .ident _ raw _ _ => pure #[raw.toString]
      | .node _ `Lean.Parser.Term.letId #[.ident _ raw _ _] => pure #[raw.toString]
      | _ => pure <| (tupleBinderNames? binder).getD #[] |>.filterMap id
    else
      match (⟨stx⟩ : TSyntax `doElem) with
      | `(doElem| forEach $name:term $_count:term $_body:term) =>
          pure #[← expectStringOrIdent name]
      | `(doElem| forEachSetBit $name:term $_bitmap:term $_body:term) =>
          pure #[← expectStringOrIdent name]
      | `(doElem| ecmBind $names:term $_module:term $_args:term) =>
          expectStringList names
      | _ => pure #[]
  let nested ← stx.getArgs.mapM localBinderNames
  pure (nested.foldl (· ++ ·) here)

private partial def substitutePureInitializerParamSyntax
    (bindings : Array (String × Syntax)) (node : Syntax) : Syntax :=
    match node with
    | .ident _ _ name _ =>
        bindings.find? (fun binding => binding.1 == name.toString)
          |>.map (·.2) |>.getD node
    | _ =>
        let args := node.getArgs
        if node.getKind == `Lean.Parser.Term.app && !args.isEmpty then
          -- The application head names a helper/constant, not a constructor
          -- parameter reference.  Rebind only its argument expressions.
          node.setArgs (args.mapIdx fun idx arg =>
            if idx == 0 then arg else substitutePureInitializerParamSyntax bindings arg)
        else
          node.setArgs (args.map (substitutePureInitializerParamSyntax bindings))

private def substitutePureInitializerParams
    (bindings : Array (String × Syntax)) (body : Term) : Term :=
  ⟨substitutePureInitializerParamSyntax bindings body.raw⟩

/-- Rebind direct dynamic parent-constructor parameters to the child ABI
    parameter that supplies them. Dynamic values cannot be materialized as
    model locals: their offsets remain meaningful only as parameter
    references. Storage helper field operands are declarations, rather than
    value references, so they must remain untouched when a field and parent
    parameter intentionally share a name. -/
private partial def substituteDynamicParentParamSyntax
    (bindings : Array (String × Syntax)) (node : Syntax) : Syntax :=
  match node with
  | .ident _ _ name _ =>
      bindings.find? (fun binding => declaredNameMatches name.toString binding.1)
        |>.map (·.2) |>.getD node
  | _ =>
      let args := node.getArgs
      if node.getKind == `Lean.Parser.Term.app && !args.isEmpty then
        let headName? := match args[0]? with
          | some (.ident _ _ name _) => some name.toString
          | _ => none
        let fieldOperandIsDeclaration := headName?.any fun head =>
          #["getStorage", "getStorageAddr", "getStorageArrayLength",
            "getStorageArrayElement", "setStorage", "setStorageAddr",
            "setStorageArrayElement", "getMapping", "getMappingAddr",
            "getMappingUint", "getMappingUintAddr", "getMappingWord",
            "getMapping2", "getMappingN", "setMapping", "setMappingAddr",
            "setMappingUint", "setMappingUintAddr", "setMappingWord",
            "setMapping2", "setMappingN", "tload", "tstore"].contains head
        node.setArgs (args.mapIdx fun idx arg =>
          if idx == 0 || (idx == 1 && fieldOperandIsDeclaration) then arg
          else substituteDynamicParentParamSyntax bindings arg)
      else
        node.setArgs (args.map (substituteDynamicParentParamSyntax bindings))

private def substituteDynamicParentParams
    (bindings : Array (String × Syntax)) (body : Term) : Term :=
  ⟨substituteDynamicParentParamSyntax bindings body.raw⟩

private partial def normalizeParentConstructorArg
    (paramTy : ValueType) (arg : Term) : CommandElabM Term := do
  match paramTy with
  | .uintN bits => `(narrowUInt $(natTerm bits) $arg)
  | .intN bits => `(narrowInt $(natTerm bits) $arg)
  | .bytesN bytes => `(narrowBytes $(natTerm bytes) $arg)
  | .int256 => `(toInt256 $arg)
  | .newtype _ baseType => normalizeParentConstructorArg baseType arg
  | _ => pure arg

private def composeConstructors
    (parentName : Ident) (parentContract childContract : ParsedContractSyntax) :
    CommandElabM (Option ConstructorDecl) := do
  match parentContract.ctor, childContract.ctor with
  | none, none => pure none
  | none, some child =>
      if child.parentName?.isSome then
        throwErrorAt child.parentName?.get! "parent constructor call supplied, but the parent has no constructor"
      pure (some child)
  | some parent, none =>
      if !parent.params.isEmpty then
        throwErrorAt parentName s!"parent constructor '{toString parentName.getId}' expects {parent.params.size} argument(s); add an explicit parent constructor call"
      -- An omitted child constructor is an implicit nonpayable constructor.
      -- Running a payable parent initializer must not widen that external ABI.
      pure (some { parent with isPayable := false, parentName? := none, parentArgs := #[] })
  | some parent, some child =>
      let calledParent ← match child.parentName? with
        | some called => pure called
        | none => throwErrorAt parentName s!"constructor must call parent constructor '{toString parentName.getId}'"
      if calledParent.getId != parentName.getId then
        throwErrorAt calledParent s!"constructor calls '{calledParent.getId}', expected direct parent '{parentName.getId}'"
      if child.parentArgs.size != parent.params.size then
        throwErrorAt calledParent s!"parent constructor '{parentName.getId}' expects {parent.params.size} argument(s), got {child.parentArgs.size}"
      for (param, arg) in parent.params.zip child.parentArgs do
        let argTy ← inferPureExprType
          (parentContract.fields ++ childContract.fields)
          (parentContract.constDecls ++ childContract.constDecls)
          (parentContract.immutableDecls ++ childContract.immutableDecls)
          (parentContract.externalDecls ++ childContract.externalDecls)
          child.params #[] arg
        unless argumentTypeMatchesParam arg argTy param.ty do
          throwErrorAt arg
            s!"parent constructor parameter '{param.name}' expects {renderValueType param.ty}, got {renderValueType argTy}"
      let inheritedBinderNames := parent.boundParentParamNames ++ (← localBinderNames parent.body.raw)
      if let some captured := inheritedBinderNames.find? (fun name =>
          child.params.any (fun childParam => paramReservesName childParam name)) then
        throwErrorAt calledParent s!"ancestor constructor binding '{captured}' conflicts with a child constructor parameter; rename the child parameter"
      -- Bind parent arguments in a nested lexical scope instead of rewriting
      -- identifier syntax.  The latter is not hygienic: a parameter named
      -- `owner` must not rewrite the storage-field operand in
      -- `setStorageAddr owner owner` (nor a nested local binder).
      let mut parentBindings : Array (TSyntax `doElem) := #[]
      let mut dynamicParamBindings : Array (String × Syntax) := #[]
      let mut boundParentParamNames := inheritedBinderNames
      for (param, arg) in parent.params.zip child.parentArgs do
        -- Reuse an identically named child parameter directly.  Introducing
        -- a redundant `let x := x` would be rejected as parameter shadowing.
        let directChildParam? := match stripParens arg with
          | `(term| $name:ident) =>
              child.params.find? (fun (childParam : ParamDecl) =>
                declaredNameMatches (toString name.getId) childParam.name)
          | _ => child.params.find? (fun childParam =>
              (stripParens arg).raw.reprint.getD "" == childParam.name)
        let isIdentityArg := directChildParam?.any (fun childParam => childParam.name == param.name)
        if !isIdentityArg then
          if child.params.any (fun childParam => paramReservesName childParam param.name) then
            throwErrorAt arg s!"parent constructor parameter '{param.name}' conflicts with a child constructor parameter; rename the child parameter"
          if valueTypeUsesDynamicData param.ty && directChildParam?.isSome then
            -- Keep ABI-dynamic data attached to its actual child parameter;
            -- a `let parent := child` would turn it into an unsupported (and
            -- semantically incorrect) local value.
            dynamicParamBindings := dynamicParamBindings.push (param.name, arg.raw)
          else
            -- Parent arguments have already been checked against `param.ty`,
            -- but Lean and the model typer otherwise infer literals at their
            -- default type. Normalize width-sensitive values before binding so
            -- inherited bodies retain the parent's declared semantics.
            let normalizedArg ← normalizeParentConstructorArg param.ty arg
            let binding ← `(doElem| let $param.ident := $normalizedArg)
            parentBindings := parentBindings.push binding
            boundParentParamNames := boundParentParamNames.push param.name
      let parentBody := substituteDynamicParentParams dynamicParamBindings parent.body
      let parentElems ← doElems parentBody
      let scopedParent ← `(doElem| if true then
        $[$parentBindings:doElem]*
        $[$parentElems:doElem]*
        else
          pure ())
      let childElems ← doElems child.body
      let combinedBody ← `(do $scopedParent:doElem $[$childElems:doElem]*)
      pure (some {
        child with
        -- The child constructor is the externally visible constructor.  A
        -- payable parent initializer must not widen its mutability.
        isPayable := child.isPayable
        localObligations := parent.localObligations ++ child.localObligations
        boundParentParamNames := boundParentParamNames
        parentName? := none
        parentArgs := #[]
        body := combinedBody
      })

/-- Bind one inherited constructor's arguments and wrap its body in a nested
    lexical scope. Shared by multi-parent flattening. -/
private def scopedInheritedConstructor
    (_parentName : Ident)
    (parentContract : ParsedContractSyntax)
    (parentCtor : ConstructorDecl)
    (childContract : ParsedContractSyntax)
    (childParams : Array ParamDecl)
    (args : Array Term)
    (calledAt : Syntax)
    : CommandElabM (Array String × TSyntax `doElem) := do
  for (param, arg) in parentCtor.params.zip args do
    let argTy ← inferPureExprType
      (parentContract.fields ++ childContract.fields)
      (parentContract.constDecls ++ childContract.constDecls)
      (parentContract.immutableDecls ++ childContract.immutableDecls)
      (parentContract.externalDecls ++ childContract.externalDecls)
      childParams #[] arg
    unless argumentTypeMatchesParam arg argTy param.ty do
      throwErrorAt arg
        s!"parent constructor parameter '{param.name}' expects {renderValueType param.ty}, got {renderValueType argTy}"
  let inheritedBinderNames := parentCtor.boundParentParamNames ++ (← localBinderNames parentCtor.body.raw)
  if let some captured := inheritedBinderNames.find? (fun name =>
      childParams.any (fun childParam => paramReservesName childParam name)) then
    throwErrorAt calledAt s!"ancestor constructor binding '{captured}' conflicts with a child constructor parameter; rename the child parameter"
  let mut parentBindings : Array (TSyntax `doElem) := #[]
  let mut dynamicParamBindings : Array (String × Syntax) := #[]
  let mut boundParentParamNames := inheritedBinderNames
  for (param, arg) in parentCtor.params.zip args do
    let directChildParam? := match stripParens arg with
      | `(term| $name:ident) =>
          childParams.find? (fun (childParam : ParamDecl) =>
            declaredNameMatches (toString name.getId) childParam.name)
      | _ => childParams.find? (fun childParam =>
          (stripParens arg).raw.reprint.getD "" == childParam.name)
    let isIdentityArg := directChildParam?.any (fun childParam => childParam.name == param.name)
    if !isIdentityArg then
      if childParams.any (fun childParam => paramReservesName childParam param.name) then
        throwErrorAt arg s!"parent constructor parameter '{param.name}' conflicts with a child constructor parameter; rename the child parameter"
      if valueTypeUsesDynamicData param.ty && directChildParam?.isSome then
        dynamicParamBindings := dynamicParamBindings.push (param.name, arg.raw)
      else
        let normalizedArg ← normalizeParentConstructorArg param.ty arg
        let binding ← `(doElem| let $param.ident := $normalizedArg)
        parentBindings := parentBindings.push binding
        boundParentParamNames := boundParentParamNames.push param.name
  let parentBody := substituteDynamicParentParams dynamicParamBindings parentCtor.body
  let parentElems ← doElems parentBody
  let scopedParent ← `(doElem| if true then
    $[$parentBindings:doElem]*
    $[$parentElems:doElem]*
    else
      pure ())
  pure (boundParentParamNames, scopedParent)

/-- Compose every direct parent's constructor, left to right, then the child
    body. Named inits must match `is A, B, C` order. -/
private def composeMultiParentConstructors
    (parents : Array (Ident × Name × ParsedContractSyntax))
    (child : ParsedContractSyntax)
    : CommandElabM (Option ConstructorDecl) := do
  let inits := child.ctor.map (·.mixinInits) |>.getD #[]
  let childParams := child.ctor.map (·.params) |>.getD #[]
  let mut initIdx : Nat := 0
  let mut prelude : Array (TSyntax `doElem) := #[]
  let mut boundNames : Array String := #[]
  let mut extraObligations : Array LocalObligationDecl := #[]
  for (parentIdent, _, parentContract) in parents do
    let parentLabel := toString parentIdent.getId
    let nextInit? : Option (Ident × Array Term) := inits[initIdx]?
    match parentContract.ctor with
    | none =>
        if let some (id, _) := nextInit? then
          if id.getId == parentIdent.getId then
            throwErrorAt id "parent constructor call supplied, but the parent has no constructor"
    | some parentCtor =>
        let (calledAt, args) ← match nextInit? with
          | some (id, namedArgs) =>
              if id.getId == parentIdent.getId then
                initIdx := initIdx + 1
                if namedArgs.size != parentCtor.params.size then
                  throwErrorAt id
                    s!"parent constructor '{parentLabel}' expects {parentCtor.params.size} argument(s), got {namedArgs.size}"
                pure (id.raw, namedArgs)
              else if let some (laterId, _) :=
                  inits.find? (fun (named, _) => named.getId == parentIdent.getId) then
                throwErrorAt laterId
                  s!"constructor calls parent '{parentLabel}' out of `is` order"
              else if child.ctor.isNone && parentCtor.params.isEmpty then
                pure (parentIdent.raw, #[])
              else
                throwErrorAt parentIdent
                  s!"constructor must call parent constructor '{parentLabel}'"
          | none =>
              if child.ctor.isNone && parentCtor.params.isEmpty then
                pure (parentIdent.raw, #[])
              else if child.ctor.isNone then
                throwErrorAt parentIdent
                  s!"parent constructor '{parentLabel}' expects {parentCtor.params.size} argument(s); add an explicit parent constructor call"
              else
                throwErrorAt parentIdent
                  s!"constructor must call parent constructor '{parentLabel}'"
        let (names, scopedElem) ← scopedInheritedConstructor
          parentIdent parentContract parentCtor child childParams args calledAt
        prelude := prelude.push scopedElem
        boundNames := boundNames ++ names
        extraObligations := extraObligations ++ parentCtor.localObligations
  if let some (id, _) := inits[initIdx]? then
    throwErrorAt id s!"constructor calls '{id.getId}', which is not a direct `is` parent"
  match child.ctor with
  | none =>
      if prelude.isEmpty then
        pure none
      else
        let combinedBody ← `(term| do $[$prelude:doElem]*)
        pure (some {
          params := #[]
          isPayable := false
          localObligations := extraObligations
          boundParentParamNames := boundNames
          parentName? := none
          parentArgs := #[]
          mixinInits := #[]
          body := combinedBody
        })
  | some childCtor =>
      let childElems ← doElems childCtor.body
      let combinedBody ← `(term| do $[$prelude:doElem]* $[$childElems:doElem]*)
      pure (some {
        childCtor with
        isPayable := childCtor.isPayable
        localObligations := extraObligations ++ childCtor.localObligations
        boundParentParamNames := boundNames ++ childCtor.boundParentParamNames
        parentName? := none
        parentArgs := #[]
        mixinInits := #[]
        body := combinedBody
      })

private def flattenSingleInheritance
    (parentName : Ident) (parent child : ParsedContractSyntax) : CommandElabM ParsedContractSyntax := do
  let duplicateFields := child.fields.filter fun field => parent.fields.any (fun inherited => inherited.name == field.name)
  if let some field := duplicateFields[0]? then
    throwErrorAt field.ident s!"storage field '{field.name}' duplicates an inherited field"
  let duplicateModifiers := child.modifiers.filter fun modDecl =>
    parent.modifiers.any (fun inherited => inherited.name == modDecl.name)
  if let some modDecl := duplicateModifiers[0]? then
    throwErrorAt modDecl.ident s!"modifier '{modDecl.name}' duplicates an inherited modifier"
  let duplicateRoles := child.roleDecls.filter fun roleDecl =>
    parent.roleDecls.any (fun inherited => inherited.name == roleDecl.name)
  if let some roleDecl := duplicateRoles[0]? then
    throwErrorAt roleDecl.ident s!"role '{roleDecl.name}' duplicates an inherited role"
  let mut functions := parent.functions
  for fn in child.functions do
    let inherited? := functions.find? (fun inherited => functionSignatureKey inherited == functionSignatureKey fn)
    match fn.isOverride, inherited? with
    | true, none =>
        throwErrorAt fn.ident s!"function '{fn.name}' is marked override, but no inherited function has the same signature"
    | true, some inherited =>
        if !inherited.isVirtual then
          throwErrorAt fn.ident s!"function '{fn.name}' overrides a non-virtual inherited function"
        if !inherited.isPayable && fn.isPayable then
          throwErrorAt fn.ident s!"function '{fn.name}' cannot widen a nonpayable inherited function to payable"
        if inherited.isPayable && !fn.isPayable then
          throwErrorAt fn.ident s!"function '{fn.name}' cannot change an inherited payable function to nonpayable"
        if inherited.isPure && !fn.isPure then
          throwErrorAt fn.ident s!"function '{fn.name}' cannot weaken an inherited pure function"
        if inherited.isView && !fn.isView && !fn.isPure then
          throwErrorAt fn.ident s!"function '{fn.name}' cannot weaken an inherited view function to state-mutating"
        if inherited.isInternal != fn.isInternal then
          throwErrorAt fn.ident s!"function '{fn.name}' must preserve inherited internal/external visibility"
        if inherited.returnTy != fn.returnTy then
          throwErrorAt fn.ident s!"function '{fn.name}' must preserve the inherited return type"
        functions := functions.map fun candidate =>
          if functionSignatureKey candidate == functionSignatureKey fn then
            { fn with isOverride := false }
          else
            candidate
    | false, some _ =>
        throwErrorAt fn.ident s!"function '{fn.name}' has the same signature as an inherited function; add override (the inherited function must be virtual)"
    | false, none =>
        functions := functions.push fn
  let inheritedImmutables :=
    match parent.ctor, child.ctor with
    | some parentCtor, some childCtor =>
        let bindings := parentCtor.params.zip childCtor.parentArgs |>.map fun (param, arg) =>
          (param.name, arg.raw)
        parent.immutableDecls.map fun imm =>
          { imm with body := substitutePureInitializerParams bindings imm.body }
    | _, _ => parent.immutableDecls
  let ctor ← composeConstructors parentName parent child
  pure {
    child with
    parentName? := some parentName
    newtypeDecls := parent.newtypeDecls ++ child.newtypeDecls
    structDecls := parent.structDecls ++ child.structDecls
    adtDecls := parent.adtDecls ++ child.adtDecls
    fields := parent.fields ++ child.fields
    roleDecls := parent.roleDecls ++ child.roleDecls
    storageStructAccessors := parent.storageStructAccessors ++ child.storageStructAccessors
    errorDecls := parent.errorDecls ++ child.errorDecls
    eventDecls := parent.eventDecls ++ child.eventDecls
    constDecls := parent.constDecls ++ child.constDecls
    immutableDecls := inheritedImmutables ++ child.immutableDecls
    interfaceDecls := parent.interfaceDecls ++ child.interfaceDecls
    linkedContracts := parent.linkedContracts ++ child.linkedContracts
    externalDecls := parent.externalDecls ++ child.externalDecls
    ctor := ctor
    modifiers := parent.modifiers ++ child.modifiers
    -- Parent and child overload identifiers were assigned independently.
    -- Reassign them across the flattened set so cross-boundary overloads are
    -- collision-free as well.
    functions := assignOverloadInternalIdents functions
    -- Flattening emits parent fields first, so report the namespace belonging
    -- to whichever contract contributes the first field in the final layout.
    storageNamespace :=
      if !parent.fields.isEmpty then parent.storageNamespace
      else if !child.fields.isEmpty then child.storageNamespace
      else child.storageNamespace.orElse (fun _ => parent.storageNamespace)
    strictCalls := parent.strictCalls || child.strictCalls
  }

private def inlineModifierPrefixes
    (modifiers : Array ModifierDecl) (functions : Array FunctionDecl) : CommandElabM (Array FunctionDecl) :=
  functions.mapM fun fn => do
    if fn.modifiers.isEmpty then
      pure fn
    else
      let mut prelude : Array (TSyntax `doElem) := #[]
      for modifierIdent in fn.modifiers do
        let modifierName := toString modifierIdent.getId
        let some modDecl := modifiers.find? (fun candidate => candidate.name == modifierName)
          | throwErrorAt modifierIdent s!"function '{fn.name}' references unknown modifier '{modifierName}'"
        let modifierElems ← doElems modDecl.body
        let modifierLocals ← localBinderNames modDecl.body.raw
        if let some captured := modifierLocals.find? (fun name =>
            fn.params.any (fun param => paramReservesName param name)) then
          throwErrorAt modifierIdent s!"modifier '{modifierName}' local '{captured}' conflicts with a function parameter; rename one of them"
        -- A modifier's locals have their own lexical scope in Solidity.  An
        -- always-taken branch preserves that scope in the flattened EDSL IR,
        -- so modifier-local names may be reused by later modifiers or by the
        -- function body.
        let scopedElem ← `(doElem| if true then $[$modifierElems:doElem]* else
          require false "unreachable modifier scope")
        prelude := prelude.push scopedElem
      let bodyElems ← doElems fn.body
      let inlined ← `(do $[$prelude:doElem]* $[$bodyElems:doElem]*)
      pure { fn with modifiers := #[], body := inlined }

private partial def modifierSyntaxTerminates (stx : Syntax) : Bool :=
  stx.getKind == ``Lean.Parser.Term.doReturn ||
    (match stx with
    | .ident _ _ name _ =>
        #["returnValues", "returnArray", "returnBytes", "returnStorageWords", "returnCodeData"]
          |>.contains name.toString
    | _ => stx.getArgs.any modifierSyntaxTerminates)

private partial def containsEnumValueType : ValueType → Bool
  | .enum _ _ => true
  | .array elemTy | .fixedArray elemTy _ => containsEnumValueType elemTy
  | .tuple elemTys => elemTys.any containsEnumValueType
  | .struct _ fields => fields.any (fun field => containsEnumValueType field.snd)
  | .newtype _ baseTy => containsEnumValueType baseTy
  | _ => false

private def enumParamGuards (params : Array ParamDecl) : CommandElabM (Array (TSyntax `doElem)) :=
  params.filterMapM fun param => do
    match param.ty with
    | .enum _ memberCount =>
        let bound := natTerm memberCount
        pure (some (← `(doElem|
          if toUint256 $(param.ident) < $bound then
            pure ()
          else
            panic(0x21))))
    | ty =>
        if containsEnumValueType ty then
          throwErrorAt param.ident
            "enum values nested in Array, FixedArray, Tuple, Struct, or newtype parameters are not yet supported; pass enum values as direct parameters so range validation remains explicit"
        pure none

private def prependEnumGuards
    (params : Array ParamDecl) (body : Term) : CommandElabM Term := do
  let guards ← enumParamGuards params
  if guards.isEmpty then
    pure body
  else
    match body with
    | `(term| do $[$elems:doElem]*) =>
        `(term| do $[$guards:doElem]* $[$elems:doElem]*)
    | _ => throwErrorAt body "function or constructor body must be a do block"

private def guardEnumParams (fn : FunctionDecl) : CommandElabM FunctionDecl := do
  pure { fn with body := ← prependEnumGuards fn.params fn.body }

private def guardEnumConstructor (ctor : ConstructorDecl) : CommandElabM ConstructorDecl := do
  pure { ctor with body := ← prependEnumGuards ctor.params ctor.body }

private def roleKindOfStorageField? (field : StorageFieldDecl) : Option RoleKind :=
  match field.ty with
  | .scalar .address | .scalar (.newtype _ .address) => some .scalarAddress
  | .mappingAddressToUint256 => some .mappingAddressToUint256
  | _ => none

private def parseRoleDecl
    (fields : Array StorageFieldDecl) (roleStx : TSyntax `verityRoleDecl)
    : CommandElabM RoleDecl := do
  match roleStx with
  | `(verityRoleDecl| $roleName:ident := $fieldName:ident) =>
      let backingName := toString fieldName.getId
      match fields.find? (fun field => field.name == backingName) with
      | none =>
          throwErrorAt fieldName s!"role '{toString roleName.getId}' references unknown storage field '{backingName}'; known fields: {(fields.map (·.name)).toList}"
      | some field =>
          match roleKindOfStorageField? field with
          | some kind =>
              pure {
                ident := roleName
                name := toString roleName.getId
                fieldIdent := fieldName
                fieldName := backingName
                kind := kind
              }
          | none =>
              throwErrorAt fieldName s!"role '{toString roleName.getId}' uses unsupported backing field '{backingName}'; roles require an Address scalar field or Address→Uint256 mapping"
  | _ => throwErrorAt roleStx "invalid role declaration"

private def mixinShortName (mixinName : Name) : String :=
  match mixinName with
  | .str _ s => s
  | _ => toString mixinName

private def namesMixin (n : String) (mixinName : Name) : Bool :=
  n == mixinShortName mixinName || n == toString mixinName

/-- Expand host constructor mixin inits into scoped do-elems so the
    CompilationModel constructor references host arguments (or expressions),
    not the mixin's original parameter names. Executable lowering still
    calls the mixin `constructor` Lean def. -/
private def expandMixinConstructorForModel
    (hostFields : Array StorageFieldDecl)
    (hostConsts : Array ConstantDecl)
    (hostImmutables : Array ImmutableDecl)
    (hostExternals : Array ExternalDecl)
    (host : ConstructorDecl)
    (mixins : Array (Name × ParsedContractSyntax)) : CommandElabM ConstructorDecl := do
  if host.mixinInits.isEmpty then
    return host
  let mut preludeElems : Array (TSyntax `doElem) := #[]
  let mut extraObligations : Array LocalObligationDecl := #[]
  for (mixinIdent, args) in host.mixinInits do
    let n := toString mixinIdent.getId
    let some (mixinName, mixin) :=
        mixins.find? (fun (mixinName, mixin) =>
          mixin.ctor.isSome && namesMixin n mixinName)
      | throwErrorAt mixinIdent s!"constructor init '{n}' does not name an included mixin that has a constructor"
    let some mixinCtor := mixin.ctor
      | throwErrorAt mixinIdent s!"constructor init '{n}' names a mixin without a constructor"
    if args.size != mixinCtor.params.size then
      throwErrorAt mixinIdent
        s!"mixin constructor '{mixinShortName mixinName}' expects {mixinCtor.params.size} argument(s), got {args.size}"
    extraObligations := extraObligations ++ mixinCtor.localObligations
    for (param, arg) in mixinCtor.params.zip args do
      let argTy ← inferPureExprType
        (mixin.fields ++ hostFields) (mixin.constDecls ++ hostConsts)
        (mixin.immutableDecls ++ hostImmutables)
        (mixin.externalDecls ++ hostExternals)
        host.params #[] arg
      unless argumentTypeMatchesParam arg argTy param.ty do
        throwErrorAt arg
          s!"mixin constructor parameter '{param.name}' expects {renderValueType param.ty}, got {renderValueType argTy}"
    let mut mixinBindings : Array (TSyntax `doElem) := #[]
    let mut dynamicParamBindings : Array (String × Syntax) := #[]
    for (param, arg) in mixinCtor.params.zip args do
      let directHostParam? := match stripParens arg with
        | `(term| $name:ident) =>
            host.params.find? (fun (hostParam : ParamDecl) =>
              declaredNameMatches (toString name.getId) hostParam.name)
        | _ => host.params.find? (fun hostParam =>
            (stripParens arg).raw.reprint.getD "" == hostParam.name)
      let isIdentityArg := directHostParam?.any (fun hostParam => hostParam.name == param.name)
      if !isIdentityArg then
        if host.params.any (fun hostParam => paramReservesName hostParam param.name) then
          throwErrorAt arg
            s!"mixin constructor parameter '{param.name}' conflicts with a host constructor parameter; rename the host parameter"
        if valueTypeUsesDynamicData param.ty && directHostParam?.isSome then
          dynamicParamBindings := dynamicParamBindings.push (param.name, arg.raw)
        else
          let normalizedArg ← normalizeParentConstructorArg param.ty arg
          mixinBindings := mixinBindings.push (← `(doElem| let $param.ident := $normalizedArg))
    let mixinBody := substituteDynamicParentParams dynamicParamBindings mixinCtor.body
    let mixinElems ← doElems mixinBody
    let scopedElem ← `(doElem| if true then
      $[$mixinBindings:doElem]*
      $[$mixinElems:doElem]*
      else
        pure ())
    preludeElems := preludeElems.push scopedElem
  let hostElems ← doElems host.body
  let combined ← `(term| do $[$preludeElems:doElem]* $[$hostElems:doElem]*)
  pure {
    host with
    localObligations := extraObligations ++ host.localObligations
    mixinInits := #[]
    body := combined
  }

def expandMixinConstructorForModelPublic
    (hostFields : Array StorageFieldDecl)
    (hostConsts : Array ConstantDecl)
    (hostImmutables : Array ImmutableDecl)
    (hostExternals : Array ExternalDecl)
    (host : ConstructorDecl)
    (mixins : Array (Name × ParsedContractSyntax)) : CommandElabM ConstructorDecl :=
  expandMixinConstructorForModel hostFields hostConsts hostImmutables hostExternals host mixins

/-- Mixin immutable initializers, with constructor-parameter references
    rewritten to the host init expressions. The host CompilationModel must
    emit `setImmutable` for these; merge keeps `host.constructor` only. -/
private def includedMixinImmutablesForHost
    (hostCtor : Option ConstructorDecl)
    (mixins : Array (Name × ParsedContractSyntax)) : Array ImmutableDecl :=
  let inits := hostCtor.map (·.mixinInits) |>.getD #[]
  mixins.flatMap fun (mixinName, mixin) =>
    let bindings : Array (String × Syntax) :=
      match mixin.ctor with
      | none => #[]
      | some mixinCtor =>
          match inits.find? (fun (id, _) => namesMixin (toString id.getId) mixinName) with
          | none => #[]
          | some (_, args) =>
              mixinCtor.params.zip args |>.map fun (param, arg) => (param.name, arg.raw)
    mixin.immutableDecls.map fun imm =>
      { imm with body := substitutePureInitializerParams bindings imm.body }

def includedMixinImmutablesForHostPublic
    (hostCtor : Option ConstructorDecl)
    (mixins : Array (Name × ParsedContractSyntax)) : Array ImmutableDecl :=
  includedMixinImmutablesForHost hostCtor mixins

private def resolveIncludedMixin (currentNs : Name) (id : Ident) :
    CommandElabM (Name × ParsedContractSyntax) := do
  let candidates := [currentNs ++ id.getId, id.getId]
  let mut found : Option (Name × ParsedContractSyntax) := none
  for candidate in candidates do
    if found.isNone then
      match (← lookupContractSyntax candidate) with
      | some parsed =>
          if parsed.isMixin then
            found := some (candidate, parsed)
          else
            throwErrorAt id s!"include '{id.getId}' names a contract, not a verity_mixin"
      | none => pure ()
  match found with
  | some result => pure result
  | none =>
      throwErrorAt id s!"unknown mixin '{id.getId}'; import or declare the mixin before the host"

private def fieldOccupiedSlots (field : StorageFieldDecl) : Array Nat :=
  let extra :=
    match field.adtInfo? with
    | some (_, maxFields) => maxFields
    | none =>
        match field.ty with
        | .scalar (.adt _ maxFields) => maxFields
        | _ => 0
  ((List.range (extra + 1)).map (fun i => field.slotNum + i)).toArray

private def fieldDeclaredNames (field : StorageFieldDecl) : Array String :=
  #[field.name] ++ field.aliases.toArray

private def ancestorsOf (resolvedName : Name) (parsed : ParsedContractSyntax) : Array Name :=
  if parsed.flattenedAncestors.isEmpty then #[resolvedName]
  else parsed.flattenedAncestors

private def checkDiamond
    (parents : Array (Ident × Name × ParsedContractSyntax)) : CommandElabM Unit := do
  let mut seen : Array (Name × Ident) := #[]
  for (parentIdent, resolvedName, parsed) in parents do
    for anc in ancestorsOf resolvedName parsed do
      if let some (_, viaIdent) := seen.find? (fun (n, _) => n == anc) then
        throwErrorAt parentIdent
          s!"diamond inheritance: ancestor '{anc}' is reached twice (via '{viaIdent.getId}' and '{parentIdent.getId}')"
      seen := seen.push (anc, parentIdent)

/-- Left-to-right sibling merge of `is A, B, C` parents. Collisions fail closed
    with both parent names; no override between siblings. -/
private def mergeSiblingParents
    (parents : Array (Ident × Name × ParsedContractSyntax)) :
    CommandElabM ParsedContractSyntax := do
  let some (firstIdent, _firstResolved, firstParsed) := parents[0]?
    | throwError "internal error: mergeSiblingParents requires at least one parent"
  checkDiamond parents
  let firstLabel := toString firstIdent.getId
  let mut acc := firstParsed
  let mut fieldOwner : Array (String × String) :=
    (firstParsed.fields.flatMap fieldDeclaredNames).map fun n => (n, firstLabel)
  let mut persistOwner : Array (Nat × String × String) :=
    (firstParsed.fields.filter (fun f => !f.isTransient)).flatMap fun field =>
      (fieldOccupiedSlots field).map fun sl => (sl, firstLabel, field.name)
  let mut transientOwner : Array (Nat × String × String) :=
    (firstParsed.fields.filter (·.isTransient)).flatMap fun field =>
      (fieldOccupiedSlots field).map fun sl => (sl, firstLabel, field.name)
  let mut modOwner : Array (String × String) :=
    firstParsed.modifiers.map fun m => (m.name, firstLabel)
  let mut roleOwner : Array (String × String) :=
    firstParsed.roleDecls.map fun r => (r.name, firstLabel)
  let mut fnOwner : Array (String × String) :=
    firstParsed.functions.map fun fn => (functionSignatureKey fn, firstLabel)
  let mut errorOwner : Array (String × String) :=
    firstParsed.errorDecls.map fun e => (e.name, firstLabel)
  let mut eventOwner : Array (String × String) :=
    firstParsed.eventDecls.map fun e => (e.name, firstLabel)
  let mut constOwner : Array (String × String) :=
    firstParsed.constDecls.map fun c => (c.name, firstLabel)
  let mut immOwner : Array (String × String) :=
    firstParsed.immutableDecls.map fun i => (i.name, firstLabel)
  let mut typeOwner : Array (String × String) :=
    (firstParsed.newtypeDecls.map fun d => (localDeclName d.name, firstLabel)) ++
    (firstParsed.structDecls.map fun d => (localDeclName d.name, firstLabel)) ++
    (firstParsed.adtDecls.map fun d => (localDeclName d.name, firstLabel))
  let mut ifaceOwner : Array (String × String) :=
    firstParsed.interfaceDecls.map fun d => (localDeclName d.name, firstLabel)
  let mut linkedOwner : Array (String × String) :=
    firstParsed.linkedContracts.map fun d => (d.name, firstLabel)
  for i in [1:parents.size] do
    let some (parentIdent, _resolvedName, parsed) := parents[i]?
      | throwError "internal error: missing parent in mergeSiblingParents"
    let label := toString parentIdent.getId
    for field in parsed.fields do
      for n in fieldDeclaredNames field do
        if let some via := (fieldOwner.find? (fun (name, _) => name == n)).map (·.2) then
          throwErrorAt field.ident
            s!"storage field '{n}' from parent '{label}' duplicates a field from parent '{via}'"
        fieldOwner := fieldOwner.push (n, label)
      let occupied := fieldOccupiedSlots field
      if field.isTransient then
        for sl in occupied do
          if let some (_, via, viaField) := transientOwner.find? (fun (s, _, _) => s == sl) then
            throwErrorAt field.ident
              s!"duplicate storage slot {sl} from parent '{label}' field '{field.name}' overlaps parent '{via}' field '{viaField}'"
          transientOwner := transientOwner.push (sl, label, field.name)
      else
        for sl in occupied do
          if let some (_, via, viaField) := persistOwner.find? (fun (s, _, _) => s == sl) then
            throwErrorAt field.ident
              s!"duplicate storage slot {sl} from parent '{label}' field '{field.name}' overlaps parent '{via}' field '{viaField}'"
          persistOwner := persistOwner.push (sl, label, field.name)
    for modDecl in parsed.modifiers do
      if let some via := (modOwner.find? (fun (n, _) => n == modDecl.name)).map (·.2) then
        throwErrorAt modDecl.ident
          s!"modifier '{modDecl.name}' from parent '{label}' duplicates a modifier from parent '{via}'"
      modOwner := modOwner.push (modDecl.name, label)
    for roleDecl in parsed.roleDecls do
      if let some via := (roleOwner.find? (fun (n, _) => n == roleDecl.name)).map (·.2) then
        throwErrorAt roleDecl.ident
          s!"role '{roleDecl.name}' from parent '{label}' duplicates a role from parent '{via}'"
      roleOwner := roleOwner.push (roleDecl.name, label)
    for fn in parsed.functions do
      let key := functionSignatureKey fn
      if let some via := (fnOwner.find? (fun (k, _) => k == key)).map (·.2) then
        throwErrorAt fn.ident
          s!"function '{fn.name}' from parent '{label}' duplicates a function from parent '{via}'"
      fnOwner := fnOwner.push (key, label)
    for err in parsed.errorDecls do
      if let some via := (errorOwner.find? (fun (n, _) => n == err.name)).map (·.2) then
        throwErrorAt err.ident
          s!"error '{err.name}' from parent '{label}' duplicates an error from parent '{via}'"
      errorOwner := errorOwner.push (err.name, label)
    for ev in parsed.eventDecls do
      if let some via := (eventOwner.find? (fun (n, _) => n == ev.name)).map (·.2) then
        throwErrorAt ev.ident
          s!"event '{ev.name}' from parent '{label}' duplicates an event from parent '{via}'"
      eventOwner := eventOwner.push (ev.name, label)
    for c in parsed.constDecls do
      if let some via := (constOwner.find? (fun (n, _) => n == c.name)).map (·.2) then
        throwErrorAt c.ident
          s!"constant '{c.name}' from parent '{label}' duplicates a constant from parent '{via}'"
      constOwner := constOwner.push (c.name, label)
    for imm in parsed.immutableDecls do
      if let some via := (immOwner.find? (fun (n, _) => n == imm.name)).map (·.2) then
        throwErrorAt imm.ident
          s!"immutable '{imm.name}' from parent '{label}' duplicates an immutable from parent '{via}'"
      immOwner := immOwner.push (imm.name, label)
    let typeNames :=
      (parsed.newtypeDecls.map fun d => (d.ident, localDeclName d.name)) ++
      (parsed.structDecls.map fun d => (d.ident, localDeclName d.name)) ++
      (parsed.adtDecls.map fun d => (d.ident, localDeclName d.name))
    for (id, n) in typeNames do
      if let some via := (typeOwner.find? (fun (name, _) => name == n)).map (·.2) then
        throwErrorAt id
          s!"type '{n}' from parent '{label}' duplicates a type from parent '{via}'"
      typeOwner := typeOwner.push (n, label)
    for iface in parsed.interfaceDecls do
      let n := localDeclName iface.name
      if let some via := (ifaceOwner.find? (fun (name, _) => name == n)).map (·.2) then
        throwErrorAt iface.ident
          s!"interface '{n}' from parent '{label}' duplicates an interface from parent '{via}'"
      ifaceOwner := ifaceOwner.push (n, label)
    for binding in parsed.linkedContracts do
      if let some via := (linkedOwner.find? (fun (n, _) => n == binding.name)).map (·.2) then
        throwErrorAt binding.ident
          s!"linked_contracts '{binding.name}' from parent '{label}' duplicates a binding from parent '{via}'"
      linkedOwner := linkedOwner.push (binding.name, label)
    acc := {
      acc with
      newtypeDecls := acc.newtypeDecls ++ parsed.newtypeDecls
      structDecls := acc.structDecls ++ parsed.structDecls
      adtDecls := acc.adtDecls ++ parsed.adtDecls
      fields := acc.fields ++ parsed.fields
      roleDecls := acc.roleDecls ++ parsed.roleDecls
      storageStructAccessors := acc.storageStructAccessors ++ parsed.storageStructAccessors
      errorDecls := acc.errorDecls ++ parsed.errorDecls
      eventDecls := acc.eventDecls ++ parsed.eventDecls
      constDecls := acc.constDecls ++ parsed.constDecls
      immutableDecls := acc.immutableDecls ++ parsed.immutableDecls
      interfaceDecls := acc.interfaceDecls ++ parsed.interfaceDecls
      linkedContracts := acc.linkedContracts ++ parsed.linkedContracts
      externalDecls := acc.externalDecls ++ parsed.externalDecls
      modifiers := acc.modifiers ++ parsed.modifiers
      functions := acc.functions ++ parsed.functions
      storageNamespace :=
        if !acc.fields.isEmpty then acc.storageNamespace
        else parsed.storageNamespace
      strictCalls := acc.strictCalls || parsed.strictCalls
    }
  pure {
    acc with
    functions := assignOverloadInternalIdents acc.functions
    flattenedAncestors := parents.flatMap fun (_, n, p) => ancestorsOf n p
    parentNames := parents.map (·.1)
  }

/-- Flatten `is A, B, C` onto the child: sibling-merge parents left to right,
    compose constructors in `is` order, then reuse single-parent flatten so
    the child can override inherited virtuals. -/
private def applyMultiParentFlatten
    (parents : Array (Ident × Name × ParsedContractSyntax))
    (merged : ParsedContractSyntax)
    (child : ParsedContractSyntax)
    : CommandElabM ParsedContractSyntax := do
  let some (firstIdent, _, _) := parents[0]?
    | throwError "internal error: applyMultiParentFlatten requires at least one parent"
  let composedCtor ← composeMultiParentConstructors parents child
  let substitutedImmutables : Array ImmutableDecl :=
    parents.flatMap fun (parentIdent, _, parent) =>
      match parent.ctor, child.ctor with
      | some parentCtor, some childCtor =>
          let args :=
            match childCtor.mixinInits.find? (fun (id, _) => id.getId == parentIdent.getId) with
            | some (_, as) => as
            | none => #[]
          let bindings := parentCtor.params.zip args |>.map fun (param, arg) =>
            (param.name, arg.raw)
          parent.immutableDecls.map fun imm =>
            { imm with body := substitutePureInitializerParams bindings imm.body }
      | _, _ => parent.immutableDecls
  for field in child.fields do
    for sl in fieldOccupiedSlots field do
      for inherited in merged.fields do
        if inherited.isTransient == field.isTransient then
          if (fieldOccupiedSlots inherited).contains sl then
            throwErrorAt field.ident
              s!"duplicate storage slot {sl} overlaps inherited field '{inherited.name}' from a parent"
  let merged := { merged with ctor := none, immutableDecls := substitutedImmutables }
  let own := { child with ctor := composedCtor }
  flattenSingleInheritance firstIdent merged own

private def pushUniqueIncludeName
    (kind : String) (mixinName : Name) (name : String) (seen : Array String) :
    CommandElabM (Array String) := do
  if seen.contains name then
    throwError
      ("include clash: " ++ kind ++ " '" ++ name ++ "' from mixin '" ++
        toString mixinName ++ "' duplicates a host or earlier mixin " ++ kind)
  pure (seen.push name)

private def checkIncludeClashes
    (host : ParsedContractSyntax)
    (mixins : Array (Name × ParsedContractSyntax)) : CommandElabM Unit := do
  let hostImmFields :=
    host.immutableDecls.zipIdx.map fun (imm, idx) =>
      immutableStorageFieldDecl host.fields imm idx
  let mut seenFieldNames : Array String :=
    host.fields.flatMap fieldDeclaredNames ++ hostImmFields.flatMap fieldDeclaredNames
  -- Persistent and transient storage are distinct EVM spaces.
  -- Executable immutables occupy hidden persistent slots after the
  -- declaring contract's user fields.
  let mut seenPersistSlots : Array Nat :=
    (host.fields.filter (fun f => !f.isTransient)).flatMap fieldOccupiedSlots ++
      hostImmFields.flatMap fieldOccupiedSlots
  let mut seenTransientSlots : Array Nat :=
    (host.fields.filter (·.isTransient)).flatMap fieldOccupiedSlots
  let mut seenModNames : Array String := host.modifiers.map (·.name)
  let mut seenRoleNames : Array String := host.roleDecls.map (·.name)
  -- Internal helpers share the Yul/CompilationModel name key with entrypoints.
  let mut seenFnNames : Array String := host.functions.map (·.name)
  let mut seenErrorNames : Array String := host.errorDecls.map (·.name)
  let mut seenEventNames : Array String := host.eventDecls.map (·.name)
  let mut seenConstNames : Array String := host.constDecls.map (·.name)
  let mut seenImmutableNames : Array String := host.immutableDecls.map (·.name)
  let mut seenExternalNames : Array String := host.externalDecls.map (·.name)
  let mut seenAdtNames : Array String := host.adtDecls.map (·.name)
  for (mixinName, mixin) in mixins do
    for field in mixin.fields do
      for n in fieldDeclaredNames field do
        if seenFieldNames.contains n then
          throwError s!"include clash: field '{n}' from mixin '{mixinName}' duplicates a host or earlier mixin field"
        seenFieldNames := seenFieldNames.push n
      let occupied := fieldOccupiedSlots field
      if field.isTransient then
        for sl in occupied do
          if seenTransientSlots.contains sl then
            throwError s!"include clash: transient slot {sl} from mixin '{mixinName}' field '{field.name}' overlaps a host or earlier mixin slot"
          seenTransientSlots := seenTransientSlots.push sl
      else
        for sl in occupied do
          if seenPersistSlots.contains sl then
            throwError s!"include clash: slot {sl} from mixin '{mixinName}' field '{field.name}' overlaps a host or earlier mixin slot"
          seenPersistSlots := seenPersistSlots.push sl
    for modDecl in mixin.modifiers do
      seenModNames ← pushUniqueIncludeName "modifier" mixinName modDecl.name seenModNames
    for role in mixin.roleDecls do
      seenRoleNames ← pushUniqueIncludeName "role" mixinName role.name seenRoleNames
    for fn in mixin.functions do
      seenFnNames ← pushUniqueIncludeName "function" mixinName fn.name seenFnNames
    for err in mixin.errorDecls do
      seenErrorNames ← pushUniqueIncludeName "error" mixinName err.name seenErrorNames
    for ev in mixin.eventDecls do
      seenEventNames ← pushUniqueIncludeName "event" mixinName ev.name seenEventNames
    for c in mixin.constDecls do
      seenConstNames ← pushUniqueIncludeName "constant" mixinName c.name seenConstNames
    for (imm, idx) in mixin.immutableDecls.zipIdx do
      seenImmutableNames ← pushUniqueIncludeName "immutable" mixinName imm.name seenImmutableNames
      let immField := immutableStorageFieldDecl mixin.fields imm idx
      for n in fieldDeclaredNames immField do
        if seenFieldNames.contains n then
          throwError
            ("include clash: field '" ++ n ++ "' from mixin '" ++ toString mixinName ++
              "' immutable '" ++ imm.name ++ "' duplicates a host or earlier mixin field")
        seenFieldNames := seenFieldNames.push n
      for sl in fieldOccupiedSlots immField do
        if seenPersistSlots.contains sl then
          throwError
            ("include clash: slot " ++ toString sl ++ " from mixin '" ++
              toString mixinName ++ "' immutable '" ++ imm.name ++
              "' overlaps a host or earlier mixin slot")
        seenPersistSlots := seenPersistSlots.push sl
    for extDecl in mixin.externalDecls do
      seenExternalNames ← pushUniqueIncludeName "external" mixinName extDecl.name seenExternalNames
    for adtDecl in mixin.adtDecls do
      seenAdtNames ← pushUniqueIncludeName "ADT" mixinName adtDecl.name seenAdtNames

private def checkMixinConstructorInits
    (host : ParsedContractSyntax)
    (mixins : Array (Name × ParsedContractSyntax)) : CommandElabM Unit := do
  let inits :=
    match host.ctor with
    | some ctor => ctor.mixinInits
    | none => #[]
  let mut seenInitMixins : Array Name := #[]
  for (id, args) in inits do
    let n := toString id.getId
    let some (mixinName, mixin) :=
        mixins.find? (fun (mixinName, mixin) =>
          mixin.ctor.isSome && namesMixin n mixinName)
      | throwErrorAt id s!"constructor init '{n}' does not name an included mixin that has a constructor"
    if seenInitMixins.any (fun prev => namesMixin (mixinShortName prev) mixinName) then
      throwErrorAt id
        s!"duplicate mixin constructor call for '{mixinShortName mixinName}'; each included mixin may be initialized once"
    seenInitMixins := seenInitMixins.push mixinName
    match mixin.ctor with
    | some mixinCtor =>
        if args.size != mixinCtor.params.size then
          throwErrorAt id
            s!"mixin constructor '{mixinShortName mixinName}' expects {mixinCtor.params.size} argument(s), got {args.size}"
    | none => pure ()
  for (mixinName, mixin) in mixins do
    if mixin.ctor.isSome then
      let shortName := mixinShortName mixinName
      unless inits.any (fun (id, _) => namesMixin (toString id.getId) mixinName) do
        throwError
          s!"missing mixin constructor call for '{shortName}'; add `{shortName}(...)` to the host constructor"

private def mixinModifierNames (mixins : Array (Name × ParsedContractSyntax)) : Array String :=
  mixins.flatMap fun (_, mixin) => mixin.modifiers.map (·.name)

private def finishIncludeContract
    (currentNs : Name) (includeIdents : Array Ident) (own : ParsedContractSyntax) :
    CommandElabM ParsedContractSyntax := do
  let mixins ← includeIdents.mapM (resolveIncludedMixin currentNs)
  checkIncludeClashes own mixins
  checkMixinConstructorInits own mixins
  let mixinFnNames := mixins.flatMap fun (_, mixin) => mixin.functions.map (·.name)
  for fn in own.functions do
    if mixinFnNames.contains fn.name then
      throwErrorAt fn.ident
        s!"include clash: function '{fn.name}' collides with an included mixin function"
  let mixinModNames := mixinModifierNames mixins
  let localModifiers := own.modifiers.filter fun m => !mixinModNames.contains m.name
  -- Keep the declared modifier sequence. Locals and mixin modifiers are
  -- applied in that order later (executable calls mixin defs; the model
  -- inlines every modifier body). Splitting the list would prefix mixin
  -- guards around already-inlined locals and reverse source order.
  for fn in own.functions do
    for id in fn.modifiers do
      let n := toString id.getId
      unless localModifiers.any (fun m => m.name == n) || mixinModNames.contains n do
        throwErrorAt id s!"function '{fn.name}' references unknown modifier '{n}'"
  pure {
    own with
    includes := includeIdents
    resolvedIncludes := mixins.map (·.1)
  }

private def attachAncestry
    (currentNs : Name) (contractName : Ident)
    (parents : Array (Ident × Name × ParsedContractSyntax))
    (parsed : ParsedContractSyntax) : ParsedContractSyntax :=
  let selfName := currentNs ++ contractName.getId
  let parentAncs := parents.flatMap fun (_, n, p) => ancestorsOf n p
  { parsed with
    parentNames := parents.map (·.1)
    flattenedAncestors := parentAncs ++ #[selfName]
  }

partial def parseContractSyntax
    (stx : Syntax)
    : CommandElabM ParsedContractSyntax := do
  match stx with
  | `(command| verity_contract $contractName:ident $[is $[$parentNames:ident],*]? $[include $[$includeNames:ident],*]? where $[strict_calls%$strictTk]? $[types $[$newtypeDecls:verityNewtype]*]? $[enums $[$enumDecls:verityEnumDecl]*]? $[inductive $[$adtDecls:verityAdtDecl]*]? $[$nsSpec:verityNamespaceSpec]? storage $[$storageItems:verityStorageItem]* $[roles $[$roleDecls:verityRoleDecl]*]? $[$structDecls:verityStructDecl]* $[errors $[$errorDecls:verityError]*]? $[event_defs $[$eventDecls:verityEvent]*]? $[constants $[$constantDecls:verityConstant]*]? $[immutables $[$immutableDecls:verityImmutable]*]? $[interfaces $[$interfaceDecls:verityInterface]*]? $[linked_contracts $[$linkedDecls:verityLinkedContract]*]? $[linked_externals $[$externalDecls:verityExternal]*]? $[$ctor:verityConstructor]? $[$entrypoints:veritySpecialEntrypoint]* $[$modifierDecls:verityModifier]* $[$functions:verityFunction]*) =>
      let includeIdents : Array Ident :=
        match includeNames with
        | some ids => ids
        | none => #[]
      let parentIdents : Array Ident :=
        match parentNames with
        | some ids => ids
        | none => #[]
      if !parentIdents.isEmpty && !includeIdents.isEmpty then
        throwErrorAt stx "cannot combine `is` inheritance with `include` mixins"

      -- Resolve inheritance before parsing the child: inherited user-defined
      -- types are valid in every child declaration and function signature.
      let currentNs ← getCurrNamespace
      let mut resolvedParents : Array (Ident × Name × ParsedContractSyntax) := #[]
      for parentIdent in parentIdents do
        let candidates := [currentNs ++ parentIdent.getId, parentIdent.getId]
        let mut found : Option (Name × ParsedContractSyntax) := none
        for candidate in candidates do
          if found.isNone then
            match (← lookupContractSyntax candidate) with
            | some parsed => found := some (candidate, parsed)
            | none => pure ()
        match found with
        | none =>
            throwErrorAt parentIdent
              s!"unknown parent contract '{parentIdent.getId}'; import or declare the parent before the child"
        | some (resolvedParentName, parsed) =>
            if resolvedParentName.getPrefix != currentNs then
              throwErrorAt parentIdent
                "cross-namespace inheritance is not supported because inherited bodies must retain the parent's lexical namespace; declare the child in the parent's namespace"
            resolvedParents := resolvedParents.push (parentIdent, resolvedParentName, parsed)
      let parent? : Option ParsedContractSyntax ←
        match resolvedParents.size with
        | 0 => pure none
        | 1 =>
            let some (_, _, parsed) := resolvedParents[0]?
              | pure none
            pure (some parsed)
        | _ => some <$> mergeSiblingParents resolvedParents
      -- Parse newtypes first — they are needed by all downstream type resolution
      let parsedNewtypes ←
        match newtypeDecls with
        | some decls => decls.mapM parseNewtype
        | none => pure #[]
      let parsedEnums ←
        match enumDecls with
        | some decls => decls.mapM parseEnumDecl
        | none => pure #[]
      let parsedNewtypes := parsedNewtypes ++ parsedEnums.map (fun e => {
        ident := e.ident, name := e.name, baseType := .uint8, enumMembers := e.members })
      let typeNewtypes := parent?.map (fun p => p.newtypeDecls ++ parsedNewtypes) |>.getD parsedNewtypes
      -- Validate: no duplicate type names
      let inheritedTypeNames := parent?.map (fun p =>
        (p.newtypeDecls.map (fun decl => localDeclName decl.name)) ++
        (p.structDecls.map (fun decl => localDeclName decl.name)) ++
        (p.adtDecls.map (fun decl => localDeclName decl.name))) |>.getD #[]
      let mut seenNames : Array String := inheritedTypeNames
      for nt in parsedNewtypes do
        let ntLocalName := localDeclName nt.name
        if seenNames.contains ntLocalName then
          throwErrorAt nt.ident s!"duplicate type name '{nt.name}'"
        seenNames := seenNames.push ntLocalName
      -- Validate: type names don't shadow built-in types
      let builtinTypeNames := #["Uint256", "Int256", "Uint8", "Address", "Bytes32", "Bool", "String", "Bytes", "Unit", "Array", "Tuple"]
      for nt in parsedNewtypes do
        if builtinTypeNames.contains nt.name then
          throwErrorAt nt.ident s!"type name '{nt.name}' shadows a built-in type"
      let mut parsedStructs : Array StructDecl := #[]
      for structStx in structDecls do
        let inheritedStructs := parent?.map (fun p => p.structDecls) |>.getD #[]
        let parsedStruct ← parseStructDecl typeNewtypes (inheritedStructs ++ parsedStructs) structStx
        let structLocalName := localDeclName parsedStruct.name
        if seenNames.contains structLocalName then
          throwErrorAt parsedStruct.ident s!"duplicate type name '{parsedStruct.name}'"
        if builtinTypeNames.contains parsedStruct.name then
          throwErrorAt parsedStruct.ident s!"struct name '{parsedStruct.name}' shadows a built-in type"
        seenNames := seenNames.push structLocalName
        parsedStructs := parsedStructs.push parsedStruct
      -- Parse ADT declarations (#1727, Axis 1 Step 5a)
      let parsedAdts ←
        match adtDecls with
        | some decls => decls.mapM (parseAdtDecl typeNewtypes)
        | none => pure #[]
      let typeStructs := parent?.map (fun p => p.structDecls ++ parsedStructs) |>.getD parsedStructs
      let typeAdts := parent?.map (fun p => p.adtDecls ++ parsedAdts) |>.getD parsedAdts
      -- Validate: no duplicate ADT names
      for adtDecl in parsedAdts do
        let adtLocalName := localDeclName adtDecl.name
        if seenNames.contains adtLocalName then
          throwErrorAt adtDecl.ident s!"duplicate type name '{adtDecl.name}'"
        seenNames := seenNames.push adtLocalName
      -- Validate: ADT names don't shadow built-in types
      for adtDecl in parsedAdts do
        if builtinTypeNames.contains adtDecl.name then
          throwErrorAt adtDecl.ident s!"ADT name '{adtDecl.name}' shadows a built-in type"
      -- Compute the initial namespace offset (#1730, #1896).
      -- Explicit `storage_namespace` syntax wins. Otherwise
      -- `set_option verity.storageNamespace.default true` applies the stable
      -- contract-name namespace to all following fields until overridden by an
      -- in-storage `storage_namespace` item. Contract-level
      -- `storage_namespace legacy` opts out of the automatic policy.
      --
      -- `namespaceFromContractSpec` records whether the seed namespace came
      -- from a contract-level `storage_namespace` directive (authoritative)
      -- or from the opt-in auto-default policy (overridable by the first
      -- in-storage `storage_namespace` item encountered). The distinction
      -- matters for `spec.storageNamespace` / layout & trust reports: an
      -- in-storage ERC-7201 root that comes before any field should be the
      -- reported root, not the auto-default contract-name root.
      let namespaceOpt : Option Nat ←
        match nsSpec with
        | some spec => namespaceOffsetFromSpec contractName spec
        | none =>
            if (← defaultStorageNamespaceEnabled) then
              pure (some (computeStorageNamespace (toString contractName.getId)))
            else
              pure none
      let namespaceFromContractSpec : Bool := nsSpec.isSome
      let parsedErrors ←
        match errorDecls with
        | some decls => decls.mapM (parseError typeNewtypes typeStructs typeAdts)
        | none => pure #[]
      let parsedEvents ←
        match eventDecls with
        | some decls => decls.mapM (parseEvent typeNewtypes typeStructs typeAdts)
        | none => pure #[]
      let parsedConstants ←
        match constantDecls with
        | some decls => decls.mapM (parseConstant typeNewtypes)
        | none => pure #[]
      let enumConstants : Array ConstantDecl := parsedEnums.flatMap fun enumDecl =>
        enumDecl.members.mapIdx fun ordinal member => {
          ident := mkIdentFrom member <|
            Name.str (Name.mkSimple enumDecl.name) (toString member.getId)
          name := s!"{enumDecl.name}.{toString member.getId}"
          ty := .enum enumDecl.name enumDecl.members.size
          body := natTerm ordinal
        }
      let parsedConstants := enumConstants ++ parsedConstants
      let parsedImmutables ←
        match immutableDecls with
        | some decls => decls.mapM (parseImmutable typeNewtypes)
        | none => pure #[]
      let parsedInterfaces ←
        match interfaceDecls with
        | some decls => decls.mapM (parseInterface typeNewtypes typeStructs typeAdts)
        | none => pure #[]
      let seenTypeLocalNames := seenNames
      let mut seenInterfaceNames : Array String := parent?.map (fun p =>
        p.interfaceDecls.map (fun iface => localDeclName iface.name)) |>.getD #[]
      for iface in parsedInterfaces do
        let ifaceLocalName := localDeclName iface.name
        if seenTypeLocalNames.contains ifaceLocalName then
          throwErrorAt iface.ident s!"interface name '{ifaceLocalName}' conflicts with an existing type name"
        if builtinTypeNames.contains ifaceLocalName then
          throwErrorAt iface.ident s!"interface name '{ifaceLocalName}' shadows a built-in type"
        if seenInterfaceNames.contains ifaceLocalName then
          throwErrorAt iface.ident s!"duplicate interface name '{ifaceLocalName}'"
        seenInterfaceNames := seenInterfaceNames.push ifaceLocalName
      let parsedLinkedContracts ←
        match linkedDecls with
        | some decls => decls.mapM parseLinkedContract
        | none => pure #[]
      let availableInterfaceNames := seenInterfaceNames
      let mut seenLinkedNames : Array String := parent?.map (fun p =>
        p.linkedContracts.map (·.name)) |>.getD #[]
      let mut resolvedLinkedContracts : Array LinkedContractDecl := #[]
      for binding in parsedLinkedContracts do
        if seenLinkedNames.contains binding.name then
          throwErrorAt binding.ident s!"duplicate linked_contracts name '{binding.name}'"
        unless availableInterfaceNames.contains binding.interfaceName ||
            availableInterfaceNames.contains (localDeclName binding.interfaceName) do
          throwErrorAt binding.interfaceIdent
            s!"linked_contracts '{binding.name}' refers to unknown interface '{binding.interfaceName}'"
        seenLinkedNames := seenLinkedNames.push binding.name
        -- `deferred` bindings have no callee to resolve (cyclic G15 bindings).
        if binding.isDeferred then
          resolvedLinkedContracts := resolvedLinkedContracts.push binding
          continue
        let calleeCandidates := [currentNs ++ binding.calleeIdent.getId, binding.calleeIdent.getId]
        let mut calleeSyntax? : Option ParsedContractSyntax := none
        let mut calleeResolved : Name := .anonymous
        for candidate in calleeCandidates do
          if calleeSyntax?.isNone then
            calleeSyntax? ← lookupContractSyntax candidate
            if calleeSyntax?.isSome then
              calleeResolved := candidate
        let some calleeSyntax := calleeSyntax?
          | throwErrorAt binding.calleeIdent
              s!"linked_contracts '{binding.name}' refers to unknown contract '{binding.calleeName}'; declare the callee before the caller"
        -- Registered callee syntax is already flattened across `is` parents,
        -- so inherited public fields are visible to getter lowering (G23).
        resolvedLinkedContracts := resolvedLinkedContracts.push
          { binding with calleeFields := calleeSyntax.fields, calleeResolvedName := calleeResolved }
      let parsedLinkedContracts := resolvedLinkedContracts
      let inheritedInterfaceNames := parent?.map (fun p =>
        p.interfaceDecls.map (·.name)) |>.getD #[]
      let interfaceNames := inheritedInterfaceNames ++ parsedInterfaces.map (·.name)
      let parsedExternals ←
        match externalDecls with
        | some decls => decls.mapM (parseExternal typeNewtypes typeStructs typeAdts)
        | none => pure #[]
      let parsedExternals := interfaceExternals parsedInterfaces ++ parsedExternals
      -- Apply namespace offsets to parsed storage fields (#1730).  In-storage
      -- `storage_namespace` items switch the active namespace for subsequent
      -- fields, allowing multiple ERC-7201 roots in one contract model.
      let mut parsedFields : Array StorageFieldDecl := #[]
      let mut parsedStorageStructAccessors : Array StorageStructAccessorDecl := #[]
      let mut currentNamespaceOffset := namespaceOpt.getD 0
      let mut firstNamespaceOpt := namespaceOpt
      -- An auto-default seed is provisional: if the storage block opens with
      -- an explicit `storage_namespace` directive (before any field has been
      -- recorded), that directive describes where the first declared field
      -- actually lives, so we replace the auto-default seed for reporting.
      -- A contract-level `storage_namespace` is authoritative and never
      -- overwritten here.
      let mut firstNamespaceLocked : Bool := namespaceFromContractSpec
      for item in storageItems do
        match (← namespaceOffsetFromStorageItem? contractName item) with
        | some offset =>
            currentNamespaceOffset := offset
            if !firstNamespaceLocked then
              firstNamespaceOpt := some offset
              firstNamespaceLocked := true
        | none =>
            match (← parseTransientStorageItem typeNewtypes typeStructs typeAdts item) with
            | some field =>
                parsedFields := parsedFields.push { field with slotNum := field.slotNum + currentNamespaceOffset }
                firstNamespaceLocked := true
            | none =>
                match (← parseStorageStructItem typeNewtypes typeStructs typeAdts item) with
                | some (structFields, accessor) =>
                    parsedFields := parsedFields ++
                      (structFields.map fun field => { field with slotNum := field.slotNum + currentNamespaceOffset })
                    parsedStorageStructAccessors := parsedStorageStructAccessors.push
                      { accessor with tree := offsetStorageAccessorTree currentNamespaceOffset accessor.tree }
                    -- A field has now been recorded under the active namespace; later
                    -- in-storage `storage_namespace` items must not retroactively
                    -- relabel where the first field lives.
                    firstNamespaceLocked := true
                | none =>
                    match (← storageFieldFromItem? item) with
                    | some fieldStx =>
                        let field ← parseStorageField typeNewtypes typeStructs typeAdts fieldStx
                        parsedFields := parsedFields.push { field with slotNum := field.slotNum + currentNamespaceOffset }
                        firstNamespaceLocked := true
                    | none =>
                        throwErrorAt item "unsupported storage item"
      parsedFields := applyAutomaticPackedLayout parsedFields
      for field in parsedFields do
        if field.isTransient then
          match field.ty with
          | .scalar (.fixedArray _ _) =>
              throwErrorAt field.ident
                "transient fixed arrays are not supported until fixed-array lowering uses tload/tstore"
          | _ => pure ()
      let roleFields := parent?.map (fun p => p.fields ++ parsedFields) |>.getD parsedFields
      let parsedRoles ←
        match roleDecls with
        | some decls => decls.mapM (parseRoleDecl roleFields)
        | none => pure #[]
      let mut seenRoleNames : Array String := #[]
      for role in parsedRoles do
        if seenRoleNames.contains role.name then
          throwErrorAt role.ident s!"duplicate role declaration '{role.name}'"
        seenRoleNames := seenRoleNames.push role.name
      let parsedModifiers ← modifierDecls.mapM parseModifier
      for modDecl in parsedModifiers do
        if modifierSyntaxTerminates modDecl.body.raw then
          throwErrorAt modDecl.body
            s!"modifier '{modDecl.name}' contains a terminating return; modifiers must only contain non-terminating precondition statements"
      let parsedUserFunctions ←
        (assignOverloadInternalIdents
          (← monomorphizeHigherOrderHelpers
            ((← entrypoints.mapM parseSpecialEntrypoint) ++
              (← functions.mapM (parseFunction typeNewtypes typeStructs typeAdts interfaceNames))))).mapM
          guardEnumParams
      let mut enumCastFunctions : Array FunctionDecl := #[]
      for enumDecl in parsedEnums do
        let argId := mkIdentFrom enumDecl.ident (Name.mkSimple "x")
        let bound := natTerm enumDecl.members.size
        let body ← `(term| do
          if toUint256 $argId < $bound then
            return $argId
          else
            panic(0x21))
        enumCastFunctions := enumCastFunctions.push {
          ident := enumDecl.ident
          name := enumDecl.name
          params := #[{ ident := argId, name := "x", ty := .uint256 }]
          returnTy := .enum enumDecl.name enumDecl.members.size
          isPure := true
          isInternal := true
          body := body
        }
      let parsedFunctions := enumCastFunctions ++ parsedUserFunctions
      let own : ParsedContractSyntax := {
        contractName := contractName
        parentName? := parentIdents[0]?
        parentNames := parentIdents
        newtypeDecls := parsedNewtypes
        structDecls := parsedStructs
        adtDecls := parsedAdts
        fields := parsedFields
        roleDecls := parsedRoles
        storageStructAccessors := parsedStorageStructAccessors
        errorDecls := parsedErrors
        eventDecls := parsedEvents
        constDecls := parsedConstants
        immutableDecls := parsedImmutables
        interfaceDecls := parsedInterfaces
        linkedContracts := parsedLinkedContracts
        externalDecls := parsedExternals
        ctor := (← ctor.mapM fun ctorStx => do
          guardEnumConstructor (← parseConstructor typeNewtypes typeStructs typeAdts ctorStx))
        modifiers := parsedModifiers
        functions := parsedFunctions
        storageNamespace := firstNamespaceOpt
        strictCalls := strictTk.isSome
      }
      if resolvedParents.size == 0 then
        if includeIdents.isEmpty then
          let inlined := { own with functions := (← inlineModifierPrefixes own.modifiers own.functions) }
          pure (attachAncestry currentNs contractName resolvedParents inlined)
        else
          let included ← finishIncludeContract currentNs includeIdents own
          pure (attachAncestry currentNs contractName resolvedParents included)
      else if resolvedParents.size == 1 then
          let some (parentIdent, _, parent) := resolvedParents[0]? | unreachable!
          let flattened ← flattenSingleInheritance parentIdent parent own
          let inlined := { flattened with
            functions := (← inlineModifierPrefixes flattened.modifiers flattened.functions) }
          pure (attachAncestry currentNs contractName resolvedParents inlined)
      else
          let some merged := parent? | unreachable!
          let flattened ← applyMultiParentFlatten resolvedParents merged own
          let inlined := { flattened with
            functions := (← inlineModifierPrefixes flattened.modifiers flattened.functions) }
          pure (attachAncestry currentNs contractName resolvedParents inlined)
  | `(command| verity_mixin $contractName:ident where $[types $[$newtypeDecls:verityNewtype]*]? $[enums $[$enumDecls:verityEnumDecl]*]? $[inductive $[$adtDecls:verityAdtDecl]*]? $[$nsSpec:verityNamespaceSpec]? storage $[$storageItems:verityStorageItem]* $[roles $[$roleDecls:verityRoleDecl]*]? $[$structDecls:verityStructDecl]* $[errors $[$errorDecls:verityError]*]? $[event_defs $[$eventDecls:verityEvent]*]? $[constants $[$constantDecls:verityConstant]*]? $[immutables $[$immutableDecls:verityImmutable]*]? $[interfaces $[$interfaceDecls:verityInterface]*]? $[linked_contracts $[$linkedDecls:verityLinkedContract]*]? $[linked_externals $[$externalDecls:verityExternal]*]? $[$ctor:verityConstructor]? $[$modifierDecls:verityModifier]* $[$functions:verityFunction]*) =>
      -- Reuse the contract parser by wrapping mixin syntax as a contract with no parent/includes/entrypoints.
      let wrapped ← `(command| verity_contract $contractName:ident where $[types $[$newtypeDecls:verityNewtype]*]? $[enums $[$enumDecls:verityEnumDecl]*]? $[inductive $[$adtDecls:verityAdtDecl]*]? $[$nsSpec:verityNamespaceSpec]? storage $[$storageItems:verityStorageItem]* $[roles $[$roleDecls:verityRoleDecl]*]? $[$structDecls:verityStructDecl]* $[errors $[$errorDecls:verityError]*]? $[event_defs $[$eventDecls:verityEvent]*]? $[constants $[$constantDecls:verityConstant]*]? $[immutables $[$immutableDecls:verityImmutable]*]? $[interfaces $[$interfaceDecls:verityInterface]*]? $[linked_contracts $[$linkedDecls:verityLinkedContract]*]? $[linked_externals $[$externalDecls:verityExternal]*]? $[$ctor:verityConstructor]? $[$modifierDecls:verityModifier]* $[$functions:verityFunction]*)
      let parsed ← parseContractSyntax wrapped
      pure { parsed with isMixin := true }
  | _ => throwErrorAt stx "invalid verity_contract declaration"

private def mkConstantDefCommand (constant : ConstantDecl) : CommandElabM Cmd := do
  `(command| def $constant.ident : $(← contractValueTypeTerm constant.ty) := $constant.body)

def mkStorageDefCommandPublic (field : StorageFieldDecl) : CommandElabM Cmd :=
  mkStorageDefCommand field

def mkConstantDefCommandPublic (constant : ConstantDecl) : CommandElabM Cmd :=
  mkConstantDefCommand constant

def mkStructDefCommandPublic (decl : StructDecl) : CommandElabM Cmd := do
  let structId := decl.ident
  let fieldIds := decl.fields.map (·.ident)
  let fieldTys ← decl.fields.mapM (fun field => contractValueTypeTerm field.ty)
  `(command| structure $structId where
      $[$fieldIds:ident : $fieldTys:term]*
      deriving Repr, Inhabited)

/-- Whether an event has a parameter an ABI literal could encode (a composite type). -/
def eventHasCompositeParam (ev : EventDecl) : Bool :=
  ev.params.any fun p => !emitAbiLiteralLeafType p.ty

/-- `def __eventParamTypes_<Event> : List ParamType`, the event's ABI parameter types, which an
executable `emit` with ABI literal arguments encodes against (`Contracts.emitEncoded`). -/
def mkEventParamTypesCommandPublic (ev : EventDecl) : CommandElabM Cmd := do
  let tys ← ev.params.mapM fun p => modelParamTypeTerm p.ty
  let ident := mkIdent (Name.mkSimple (eventParamTypesName ev.name))
  `(command| def $ident : List Compiler.CompilationModel.ParamType := [ $[$tys],* ])

def mkStructEventArgInstanceCommandPublic (decl : StructDecl) : CommandElabM Cmd := do
  let structId := decl.ident
  `(command| instance : CoeTC $structId _root_.Contracts.EventArg where
      coe _ := _root_.Contracts.EventArg.word (pure (0 : _root_.Verity.Uint256)))

def mkStructExternalArgInstanceCommandPublic (decl : StructDecl) : CommandElabM Cmd := do
  let structId := decl.ident
  let valueId := mkIdent (Name.mkSimple "value")
  let fieldIds := decl.fields.map (·.ident)
  let encodedFields ← fieldIds.mapM fun fieldId =>
    `(term| _root_.Contracts.ExternalArg.toWords $valueId.$fieldId)
  `(command| instance : _root_.Contracts.ExternalArg $structId where
      toWords := fun $valueId => List.flatten
        ([ $[$encodedFields],* ] :
          List (List _root_.Verity.Uint256)))

/-- Compile-time DispatchVal from a declared `ValueType`, so `FixedArray`
encodes as a tuple (no `T[]` length) and `Tuple` flattens rather than
following the right-nested Lean product instance. -/
private def scalarLoadKindTerm : ValueType → CommandElabM Term
  | .bool => `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.bool)
  | .uint8 => `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.uint8)
  | .uint16 => `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.uint16)
  | .uintN bits =>
      `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.uintN $(natTerm bits))
  | .address => `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.address)
  | .bytesN bytes =>
      `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.bytesN $(natTerm bytes))
  | _ => `(Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind.identity)

private partial def dispatchValTermForType (ty : ValueType) (value : Term) : CommandElabM Term :=
  match ty with
  | .fixedArray elemTy size => do
      let mut elems : Array Term := #[]
      for i in [:size] do
        let elem ← `(term| Array.getD $value $(natTerm i) default)
        elems := elems.push (← dispatchValTermForType elemTy elem)
      if elems.isEmpty then
        `(term| Compiler.CompilationModel.DenoteExternalCalls.dispatchFixedArray
            ([] : List Compiler.CompilationModel.DenoteExternalCalls.DispatchVal))
      else
        `(term| Compiler.CompilationModel.DenoteExternalCalls.dispatchFixedArray
            ([ $[$elems],* ] : List Compiler.CompilationModel.DenoteExternalCalls.DispatchVal))
  | .tuple elemTys => do
      let mut elems : Array Term := #[]
      let mut rest : Term := value
      let mut idx : Nat := 0
      for elemTy in elemTys do
        let elem ←
          if idx + 1 == elemTys.length then
            pure rest
          else do
            let head ← `(term| Prod.fst $rest)
            rest ← `(term| Prod.snd $rest)
            pure head
        elems := elems.push (← dispatchValTermForType elemTy elem)
        idx := idx + 1
      `(term| Compiler.CompilationModel.DenoteExternalCalls.dispatchFlatTuple
          (Compiler.CompilationModel.DenoteExternalCalls.DispatchVal.tuple
            ([ $[$elems],* ] : List Compiler.CompilationModel.DenoteExternalCalls.DispatchVal)))
  | .array elemTy => do
      `(term| Compiler.CompilationModel.DenoteExternalCalls.DispatchVal.array
          (($value).toList.map (fun x =>
            Compiler.CompilationModel.DenoteExternalCalls.ToDispatchVal.toDispatchVal
              (x : $(← contractValueTypeTerm elemTy)))))
  | _ =>
      `(term| Compiler.CompilationModel.DenoteExternalCalls.ToDispatchVal.toDispatchVal
        $value)

/-- Compiled-dispatch ABI encoding of a named struct: the tuple of its
fields, matching `genParamLoads` / `abiEncodeDispatchArgs`. -/
def mkStructToDispatchValInstanceCommandPublic (decl : StructDecl) : CommandElabM Cmd := do
  let structId := decl.ident
  let valueId := mkIdent (Name.mkSimple "value")
  let fieldIds := decl.fields.map (·.ident)
  let encodedFields ← fieldIds.mapM fun fieldId =>
    `(term| Compiler.CompilationModel.DenoteExternalCalls.ToDispatchVal.toDispatchVal
      $valueId.$fieldId)
  `(command| instance : Compiler.CompilationModel.DenoteExternalCalls.ToDispatchVal $structId where
      toDispatchVal := fun $valueId =>
        Compiler.CompilationModel.DenoteExternalCalls.DispatchVal.tuple
          ([ $[$encodedFields],* ] :
            List Compiler.CompilationModel.DenoteExternalCalls.DispatchVal))

def mkStructExternalResultInstanceCommandPublic (decl : StructDecl) : CommandElabM Cmd := do
  let structId := decl.ident
  let fieldIds := decl.fields.map (·.ident)
  let fieldTys ← decl.fields.mapM (fun field => contractValueTypeTerm field.ty)
  let counts ← fieldTys.mapM fun fieldTy =>
    `(term| _root_.Contracts.ExternalResult.wordCount (α := $fieldTy))
  let total ← counts.foldlM (init := ← `(term| 0)) fun acc count =>
    `(term| $acc + $count)
  let mut offset ← `(term| 0)
  let mut decoded : Array Term := #[]
  for fieldTy in fieldTys do
    decoded := decoded.push (← `(term|
      _root_.Contracts.ExternalResult.fromWords (α := $fieldTy) (words.drop $offset)))
    offset ← `(term| $offset +
      _root_.Contracts.ExternalResult.wordCount (α := $fieldTy))
  `(command| instance : _root_.Contracts.ExternalResult $structId where
      wordCount := $total
      fromWord := fun value =>
        _root_.Contracts.ExternalResult.fromWords [value]
      fromWords := fun words => { $[$fieldIds:ident := $decoded:term],* })

/-- Generate a `def storageNamespace : Nat := <keccak-value>` command for
    the current contract.  Uses the resolved namespace value from
    `parseContractSyntax` to respect custom `storage_namespace "key"`.
    (#1730, Axis 4 Step 4a) -/
def mkStorageNamespaceCommand (contractName : String) (resolvedNamespace : Option Nat := none) : CommandElabM Cmd := do
  let _ := contractName
  let ns := resolvedNamespace.getD 0
  let id : Ident := mkIdent (Name.mkSimple "storageNamespace")
  `(command| def $id : Nat := $(natTerm ns))

def validateConstantDeclsPublic (constDecls : Array ConstantDecl) : CommandElabM Unit := do
  for constant in constDecls do
    validateConstantBody constDecls constant.body [constant.name]
  validateConstantExprTypes constDecls

def validateGeneratedDefNamesPublic
    (structDecls : Array StructDecl)
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (modifiers : Array ModifierDecl)
    (functions : Array FunctionDecl) : CommandElabM Unit := do
  let reservedGeneratedNames : Array String :=
    #["spec", "storageNamespace", "entrypointRegistry",
      "entrypointRegistry_cases", "entrypointRegistry_preserves"]
  let mut generatedHelperNames : Array String := reservedGeneratedNames
  if hasStructMapping fields then
    generatedHelperNames := generatedHelperNames.push "structMember"
    generatedHelperNames := generatedHelperNames.push "setStructMember"
  if hasStructMapping2 fields then
    generatedHelperNames := generatedHelperNames.push "structMember2"
    generatedHelperNames := generatedHelperNames.push "setStructMember2"

  let mut storageNames : Array String := #[]
  for field in fields do
    if generatedHelperNames.contains field.name then
      throwErrorAt field.ident
        s!"storage field '{field.name}' conflicts with reserved generated declaration '{field.name}'"
    if storageNames.contains field.name then
      throwErrorAt field.ident s!"duplicate storage field declaration '{field.name}'"
    storageNames := storageNames.push field.name

  let mut constantNames : Array String := #[]
  for constant in constDecls do
    if generatedHelperNames.contains constant.name then
      throwErrorAt constant.ident
        s!"constant '{constant.name}' conflicts with reserved generated declaration '{constant.name}'"
    if storageNames.contains constant.name then
      throwErrorAt constant.ident
        s!"constant '{constant.name}' conflicts with a storage field of the same name"
    if constantNames.contains constant.name then
      throwErrorAt constant.ident
        s!"duplicate constant declaration '{constant.name}'"
    constantNames := constantNames.push constant.name

  let mut immutableNames : Array String := #[]
  for imm in immutableDecls do
    if generatedHelperNames.contains imm.name then
      throwErrorAt imm.ident
        s!"immutable '{imm.name}' conflicts with reserved generated declaration '{imm.name}'"
    immutableNames := immutableNames.push imm.name

  let mut functionNames : Array String := #[]
  let mut functionSignatures : Array String := #[]
  let mut functionAbiSignatures : Array String := #[]
  for fn in functions do
    let generatedFnName := toString fn.ident.getId
    let signature := functionSignatureKey fn
    let abiSignature := functionAbiSignatureKey fn
    if generatedHelperNames.contains fn.name then
      throwErrorAt fn.ident
        s!"function '{fn.name}' conflicts with reserved generated declaration '{fn.name}'"
    if storageNames.contains fn.name then
      throwErrorAt fn.ident
        s!"function '{fn.name}' conflicts with a storage field of the same name"
    if constantNames.contains fn.name then
      throwErrorAt fn.ident
        s!"function '{fn.name}' conflicts with a contract constant of the same name"
    if immutableNames.contains fn.name then
      throwErrorAt fn.ident
        s!"function '{fn.name}' conflicts with an immutable of the same name"
    if storageNames.contains generatedFnName then
      throwErrorAt fn.ident
        s!"function '{fn.name}' generates internal declaration '{generatedFnName}' that conflicts with a storage field of the same name"
    if constantNames.contains generatedFnName then
      throwErrorAt fn.ident
        s!"function '{fn.name}' generates internal declaration '{generatedFnName}' that conflicts with a contract constant of the same name"
    if immutableNames.contains generatedFnName then
      throwErrorAt fn.ident
        s!"function '{fn.name}' generates internal declaration '{generatedFnName}' that conflicts with an immutable of the same name"
    if generatedHelperNames.contains generatedFnName then
      throwErrorAt fn.ident
        s!"function '{fn.name}' generates internal declaration '{generatedFnName}' that conflicts with reserved generated declaration '{generatedFnName}'"
    if functionSignatures.contains signature then
      throwErrorAt fn.ident
        s!"duplicate function declaration '{signature}'"
    if functionAbiSignatures.contains abiSignature then
      throwErrorAt fn.ident
        s!"duplicate function ABI signature '{abiSignature}' after ABI erasure"
    if functionNames.contains generatedFnName then
      throwErrorAt fn.ident
        s!"function '{fn.name}' generates duplicate internal declaration '{generatedFnName}'"
    functionNames := functionNames.push generatedFnName
    functionSignatures := functionSignatures.push signature
    functionAbiSignatures := functionAbiSignatures.push abiSignature

    let helperNames :=
      #[ s!"{generatedFnName}_modelBody"
       , s!"{generatedFnName}_entrypoint"
       , s!"{generatedFnName}_registry"
       , s!"{generatedFnName}_registry_eq"
       , s!"{generatedFnName}_model"
       , s!"{generatedFnName}_bridge"
       , s!"{generatedFnName}_semantic_preservation"
       , s!"{generatedFnName}_is_view"
       , s!"{generatedFnName}_no_calls"
       , s!"{generatedFnName}_modifies"
       , s!"{generatedFnName}_frame"
       , s!"{generatedFnName}_frame_rfl"
       , s!"{generatedFnName}_effects"
       , s!"{generatedFnName}_cei_compliant"
       , s!"{generatedFnName}_nonreentrant"
       , s!"{generatedFnName}_cei_safe"
       , s!"{generatedFnName}_requires_role"
       , s!"{generatedFnName}_access_control"
       ]
    let helperNames :=
      if fn.nonReentrantLock.isSome && fn.reentrancyTrusted then
        (helperNames.push s!"{generatedFnName}_unguarded").push
          s!"{generatedFnName}_registry_unguarded"
      else
        helperNames
    for helperName in helperNames do
      if storageNames.contains helperName then
        throwErrorAt fn.ident
          s!"function '{fn.name}' generates helper '{helperName}' that conflicts with a storage field of the same name"
      if constantNames.contains helperName then
        throwErrorAt fn.ident
          s!"function '{fn.name}' generates helper '{helperName}' that conflicts with a contract constant of the same name"
      if immutableNames.contains helperName then
        throwErrorAt fn.ident
          s!"function '{fn.name}' generates helper '{helperName}' that conflicts with an immutable of the same name"
      if functionNames.contains helperName then
        throwErrorAt fn.ident
          s!"function '{fn.name}' generates helper '{helperName}' that conflicts with a function of the same name"
      if generatedHelperNames.contains helperName then
        throwErrorAt fn.ident
          s!"function '{fn.name}' generates duplicate helper declaration '{helperName}'"
      generatedHelperNames := generatedHelperNames.push helperName

  for structDecl in structDecls do
    if generatedHelperNames.contains structDecl.name then
      throwErrorAt structDecl.ident
        s!"struct '{structDecl.name}' conflicts with generated declaration '{structDecl.name}'"
  for modifierDecl in modifiers do
    if generatedHelperNames.contains modifierDecl.name then
      throwErrorAt modifierDecl.ident
        s!"modifier '{modifierDecl.name}' conflicts with generated declaration '{modifierDecl.name}'"

def validateImmutableDeclsPublic
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (ctor : Option ConstructorDecl := none) : CommandElabM Unit := do
  let mut seenNames : Array String := #[]
  let ctorParams := ctor.map (·.params) |>.getD #[]
  for imm in immutableDecls do
    validateImmutableType imm
    let inferredTy ← inferPureExprType fields constDecls #[] #[] ctorParams #[] imm.body
    requireDeclaredValueType imm.body s!"immutable '{imm.name}'" imm.ty inferredTy
    if fields.any (fun field => field.name == imm.name) then
      throwErrorAt imm.ident
        s!"immutable '{imm.name}' conflicts with a storage field of the same name"
    if constDecls.any (fun constant => constant.name == imm.name) then
      throwErrorAt imm.ident
        s!"immutable '{imm.name}' conflicts with a contract constant of the same name"
    if seenNames.contains imm.name then
      throwErrorAt imm.ident
        s!"duplicate immutable declaration '{imm.name}'"
    seenNames := seenNames.push imm.name

def validateExternalDeclsPublic
    (externalDecls : Array ExternalDecl) : CommandElabM Unit := do
  let mut seenNames : Array String := #[]
  for ext in externalDecls do
    if seenNames.contains ext.name then
      throwErrorAt ext.ident
        s!"duplicate external declaration '{ext.name}'"
    if ext.interfaceName?.isSome then
      -- Typed-interface externals: #1982 progress — static composites
      -- (tuples/fixed-arrays of word-likes) accepted on params and returns,
      -- and `Bytes` params / `(Bool, Bytes)` returns on ABI-frame methods
      -- (`isAbiFrameTypedInterface`). Other dynamic shapes are still rejected
      -- at declaration time (error points at #1982).
      requireTypedInterfaceSupportedParams ext.ident ext.name ext.params ext.returnTys
      requireTypedInterfaceSupportedReturns ext.ident ext.name ext.returnTys
    else
      -- Multi-return externals are allowed; the auto-revert expression form (externalCall)
      -- only supports single-return, but tryExternalCall supports any return count.
      -- (#1727, Axis 1 Step 5f)
      for paramTy in ext.params do
        validateExternalExecutableParamType ext.ident ext.name paramTy
      for returnTy in ext.returnTys do
        validateExternalExecutableType ext.ident ext.name returnTy "return"
    seenNames := seenNames.push ext.name

private def validateLocalObligationDecls
    (owner : String)
    (obligations : Array LocalObligationDecl) : CommandElabM Unit := do
  let mut seenNames : Array String := #[]
  for obligation in obligations do
    if obligation.obligation.isEmpty then
      throwErrorAt obligation.ident
        s!"{owner} local obligation '{obligation.name}' must not be empty"
    if seenNames.contains obligation.name then
      throwErrorAt obligation.ident
        s!"duplicate local obligation '{obligation.name}' on {owner}"
    seenNames := seenNames.push obligation.name

def validateFunctionDeclsPublic
    (fields : Array StorageFieldDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (ctor : Option ConstructorDecl)
    (modifiers : Array ModifierDecl)
    (functions : Array FunctionDecl) : CommandElabM Unit := do
  match ctor with
  | some ctor =>
      for param in ctor.params do
        rejectExecutableBoundaryAdt param.ident s!"constructor parameter '{param.name}'" param.ty
      validateLocalObligationDecls "constructor" ctor.localObligations
      validateConstructorBodyExprTypes fields errorDecls eventDecls constDecls immutableDecls externalDecls functions ctor
  | none => pure ()
  let modifierNames := modifiers.map (·.name)
  for modDecl in modifiers do
    match modDecl.body with
    | `(term| do $[$elems:doElem]*) =>
        let _ ← validateDoElemsExprTypes modDecl.name .unit fields constDecls immutableDecls externalDecls errorDecls eventDecls functions #[] #[] elems
        checkReturnReturndataTailPosition elems false
    | _ => throwErrorAt modDecl.body "modifier body must be a do block"
  for fn in functions do
    for param in fn.params do
      rejectExecutableBoundaryAdt param.ident s!"function '{fn.name}' parameter '{param.name}'" param.ty
    rejectExecutableBoundaryAdt fn.ident s!"function '{fn.name}' return type" fn.returnTy
    if fn.isInternal then
      if syntaxMentionsReturnReturndata fn.body.raw then
        throwErrorAt fn.ident (s!"internal function '{fn.name}' uses `returnReturndata`, " ++
          "which ends the whole call: use it in an external function or fallback")
      ensureSupportsInternalHelperSpec fn.ident.raw fn
    validateLocalObligationDecls s!"function '{fn.name}'" fn.localObligations
    for modifierIdent in fn.modifiers do
      let modifierName := toString modifierIdent.getId
      if !modifierNames.contains modifierName then
        throwErrorAt modifierIdent s!"function '{fn.name}' references unknown modifier '{modifierName}'"
    -- Validate modifies field names exist in the storage section
    for modField in fn.modifies do
      let modName := toString modField.getId
      let allFieldNames := fields.map (·.name)
      if !allFieldNames.contains modName then
        throwErrorAt modField s!"function '{fn.name}': modifies references unknown storage field '{modName}'; known fields: {allFieldNames.toList}"
    -- view functions must not use modifies (they already imply no writes)
    if fn.isView && !fn.modifies.isEmpty then
      throwErrorAt fn.ident s!"function '{fn.name}' is marked view and modifies(...); view already guarantees no state writes"
    if fn.isPure && !fn.modifies.isEmpty then
      throwErrorAt fn.ident s!"function '{fn.name}' is marked pure and modifies(...); pure already guarantees no state writes"
    -- Validate nonreentrant lock field references a valid storage field of scalar uint256 type.
    -- The transient-storage guard prologue is only injected for *external*
    -- entrypoints (see `Compiler.CompilationModel.Dispatch.attachNonReentrantGuard`,
    -- #1893), so an `internal` function carrying `nonreentrant(lock)` would
    -- be CEI-exempted at the compilation-model boundary without ever
    -- materialising a runtime guard. Reject that combination at parse time
    -- to fail closed.
    match fn.nonReentrantLock with
    | some lockField =>
        if fn.isInternal then
          throwErrorAt lockField s!"function '{fn.name}': nonreentrant(<lock>) is only supported on external entrypoints; the synthesised transient-storage guard runs at the dispatch boundary, so internal helpers cannot rely on it. Move the guard to the public caller or drop the annotation."
        let lockName := toString lockField.getId
        let allFieldNames := fields.map (·.name)
        match fields.find? (fun field => field.name == lockName) with
        | none =>
          throwErrorAt lockField s!"function '{fn.name}': nonreentrant references unknown storage field '{lockName}'; known fields: {allFieldNames.toList}"
        | some field =>
            match field.ty with
            | .scalar .uint256 => pure ()
            | _ =>
                throwErrorAt lockField s!"function '{fn.name}': nonreentrant lock field '{lockName}' must be a scalar Uint256 storage field"
    | none => pure ()
    -- cei_safe and allow_post_interaction_writes are mutually exclusive with nonreentrant
    if fn.ceiSafe && fn.allowPostInteractionWrites then
      throwErrorAt fn.ident s!"function '{fn.name}': cei_safe and allow_post_interaction_writes are mutually exclusive"
    if fn.nonReentrantLock.isSome && fn.allowPostInteractionWrites then
      throwErrorAt fn.ident s!"function '{fn.name}': nonreentrant and allow_post_interaction_writes are mutually exclusive"
    if fn.nonReentrantLock.isSome && fn.ceiSafe then
      throwErrorAt fn.ident s!"function '{fn.name}': nonreentrant and cei_safe are mutually exclusive"
    validateFunctionBodyExprTypes fields errorDecls eventDecls constDecls immutableDecls externalDecls functions fn

private partial def syntaxContainsLiveExternalCall (stx : Syntax) : Bool :=
  isLiveStateExternalCall ⟨stx⟩ || (typedDotCallSyntax? ⟨stx⟩).isSome ||
    match stx with
    | .node _ _ args => args.any syntaxContainsLiveExternalCall
    | _ => false

def modifierContainsExternalCallSyntaxPublic (modDecl : ModifierDecl) : Bool :=
  syntaxContainsLiveExternalCall modDecl.body.raw

/-- Apply `with` modifiers in declared order. Inline both mixin and host-local
    bodies so the later executable adversary pass sees the same external-call
    syntax that the CompilationModel inlines. -/
def prefixMixinModifierExecutableBody
    (resolvedIncludes : Array Name) (fn : FunctionDecl) (body : Term)
    (hostModifiers : Array ModifierDecl := #[]) :
    CommandElabM Term := do
  if fn.modifiers.isEmpty || (resolvedIncludes.isEmpty && hostModifiers.isEmpty) then
    return body
  let mut preludes : Array (TSyntax `doElem) := #[]
  for modIdent in fn.modifiers do
    let modName := toString modIdent.getId
    let mut resolved? : Option (Name × ModifierDecl) := none
    for mixinName in resolvedIncludes do
      if resolved?.isNone then
        match (← lookupContractSyntax mixinName) with
        | some mixin =>
            if let some modDecl := mixin.modifiers.find? (fun m => m.name == modName) then
              resolved? := some (mixinName ++ modIdent.getId, modDecl)
        | none => pure ()
    match resolved? with
    | some (qualifiedName, mixinMod) =>
      if modifierContainsExternalCallSyntaxPublic mixinMod then
        let modifierElems ← doElems mixinMod.body
        let modifierLocals ← localBinderNames mixinMod.body.raw
        if let some captured := modifierLocals.find? (fun name =>
            fn.params.any (fun param => paramReservesName param name)) then
          throwErrorAt modIdent
            s!"modifier '{modName}' local '{captured}' conflicts with a function parameter; rename one of them"
        preludes := preludes.push (← `(doElem| if true then $[$modifierElems:doElem]* else
          require false "unreachable modifier scope"))
      else
        preludes := preludes.push (← `(doElem| $(mkIdent qualifiedName):ident))
    | none =>
        let some hostMod := hostModifiers.find? (fun m => m.name == modName)
          | throwErrorAt modIdent s!"function '{fn.name}' references unknown modifier '{modName}'"
        let modifierElems ← doElems hostMod.body
        let modifierLocals ← localBinderNames hostMod.body.raw
        if let some captured := modifierLocals.find? (fun name =>
            fn.params.any (fun param => paramReservesName param name)) then
          throwErrorAt modIdent
            s!"modifier '{modName}' local '{captured}' conflicts with a function parameter; rename one of them"
        preludes := preludes.push (← `(doElem| if true then $[$modifierElems:doElem]* else
          require false "unreachable modifier scope"))
  match body with
  | `(term| do $[$elems:doElem]*) =>
      `(term| do $[$preludes:doElem]* $[$elems:doElem]*)
  | _ =>
      `(term| do $[$preludes:doElem]* $body:term)

def mkModifierDefCommandPublic (modDecl : ModifierDecl) : CommandElabM Cmd := do
  `(command| def $(modDecl.ident) : _root_.Verity.Contract Unit := $(modDecl.body))

/-- The helpers whose public executable takes the `ExecutableCallContext`: the
    `seed` (reentrancy-window and linked-context helpers), closed under "the
    executable body, once calls to helpers in the set are threaded, consults the
    adversary". A view call, a static ECM or a token read inside a helper therefore
    reaches the caller's adversary instead of the stub; a linked hop, which runs the
    callee's generated body, does not consult it and adds no parameter. -/
private def executableAdversarialHelpers
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl) (functions : Array FunctionDecl)
    (seed : Array FunctionDecl)
    (linkedContracts : Array LinkedContractDecl := #[]) :
    CommandElabM (Array FunctionDecl) := do
  let probe : Name := `__verity_adversary_probe
  let mut result := seed
  for _ in [:functions.size + 1] do
    let mut grew := false
    for helper in functions do
      if result.any (fun c => functionSignatureKey c == functionSignatureKey helper) then
        continue
      let body ← rewriteForEachExecutableBody fields externalDecls helper.params helper.body
      let threaded ← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
        externalDecls functions result #[] helper.params #[] (⟨mkIdent probe⟩ : Term) body.raw
        (linkedContracts := linkedContracts)
      if syntaxMentionsIdent threaded (toString probe) then
        result := result.push helper
        grew := true
    if !grew then break
  pure result

/-- Whether an executable body consults the adversary once calls to `helpers` are
    threaded (see `executableAdversarialHelpers`). -/
private def executableBodyConsultsAdversary
    (fields : Array StorageFieldDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl) (functions helpers : Array FunctionDecl)
    (params : Array ParamDecl) (body : Syntax)
    (linkedContracts : Array LinkedContractDecl := #[]) : CommandElabM Bool := do
  let probe : Name := `__verity_adversary_probe
  let threaded ← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
    externalDecls functions helpers #[] params #[] (⟨mkIdent probe⟩ : Term) body
    (linkedContracts := linkedContracts)
  pure (syntaxMentionsIdent threaded (toString probe))

private def constructorOpensReentrancyWindow
    (fields : Array StorageFieldDecl) (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl) (functions : Array FunctionDecl)
    (ctor : ConstructorDecl)
    (linkedContracts : Array LinkedContractDecl := #[]) : CommandElabM Bool := do
  let stmts ← translateConstructorBodyToStmtTerms fields errorDecls constDecls
    immutableDecls externalDecls functions ctor
  let executableBody ← rewriteForEachExecutableBody fields externalDecls ctor.params ctor.body
  pure ((← translatedBodyOpensReentrancyWindow stmts) ||
    (← bodyNeedsLinkedCallContext externalDecls ctor.params linkedContracts executableBody.raw))

private def constructorAdversarialHelpers
    (fields : Array StorageFieldDecl) (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl) (functions : Array FunctionDecl)
    (linkedContracts : Array LinkedContractDecl := #[]) :
    CommandElabM (Array FunctionDecl) := do
  let mut adversarial : Array FunctionDecl := #[]
  for helper in functions do
    let stmts ← translateBodyToStmtTerms fields #[] errorDecls constDecls immutableDecls
      externalDecls functions helper
    let helperExecutableBody ← rewriteForEachExecutableBody fields externalDecls helper.params helper.body
    if (← translatedBodyOpensReentrancyWindow stmts) ||
        (← bodyNeedsLinkedCallContext externalDecls helper.params linkedContracts helperExecutableBody.raw) then
      adversarial := adversarial.push helper
  for _ in [:functions.size] do
    let mut grew := false
    for helper in functions do
      let callsAdversarial ← syntaxCallsAnyHelper functions adversarial helper.params #[] helper.body.raw
      if !adversarial.any (fun candidate =>
            functionSignatureKey candidate == functionSignatureKey helper) &&
          callsAdversarial then
        adversarial := adversarial.push helper
        grew := true
    if !grew then break
  executableAdversarialHelpers fields constDecls immutableDecls externalDecls functions
    adversarial linkedContracts

def mkConstructorDefCommandPublic
    (fields : Array StorageFieldDecl) (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl) (functions : Array FunctionDecl)
    (ctor : ConstructorDecl)
    (linkedContracts : Array LinkedContractDecl := #[]) : CommandElabM Cmd := do
  let directlyOpensReentrancyWindow ← constructorOpensReentrancyWindow fields errorDecls constDecls
    immutableDecls externalDecls functions ctor linkedContracts
  let adversarialHelpers ← constructorAdversarialHelpers fields errorDecls constDecls
    immutableDecls externalDecls functions linkedContracts
  let callsAdversarial ←
    syntaxCallsAnyHelper functions adversarialHelpers ctor.params #[] ctor.body.raw
  let executableBody ← rewriteForEachExecutableBody fields externalDecls ctor.params ctor.body
  let consultsAdversary ← executableBodyConsultsAdversary fields constDecls immutableDecls
    externalDecls functions adversarialHelpers ctor.params executableBody.raw linkedContracts
  let takesCallContext := directlyOpensReentrancyWindow || callsAdversarial || consultsAdversary
  let advIdent ← Lean.Elab.Term.mkFreshIdent (mkIdentFrom (mkIdent `constructor) `_adv).raw
  let advTerm : Term ← if takesCallContext then
      pure ⟨advIdent.raw⟩
    else
      `(Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub)
  let executableBody := ⟨← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
    externalDecls functions adversarialHelpers #[] ctor.params #[] advTerm executableBody.raw
    (linkedContracts := linkedContracts)⟩
  let fnType ← if takesCallContext then
      mkContractFnTypeWithAdversary ctor.params .unit
    else
      mkContractFnType ctor.params .unit
  let fnValue ← if takesCallContext then
      mkContractFnValueWithAdversary advIdent ctor.params executableBody
    else
      mkContractFnValue ctor.params executableBody
  let id : Ident := mkIdent (Name.mkSimple "constructor")
  `(command| def $id : $fnType := $fnValue)

def mkHostConstructorDefCommandPublic
    (fields : Array StorageFieldDecl) (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl) (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl) (functions : Array FunctionDecl)
    (resolvedIncludes : Array Name) (ctor : ConstructorDecl)
    (linkedContracts : Array LinkedContractDecl := #[]) : CommandElabM Cmd := do
  let ownDirectExternal ← constructorOpensReentrancyWindow fields errorDecls constDecls
    immutableDecls externalDecls functions ctor linkedContracts
  let ownAdversarialHelpers ← constructorAdversarialHelpers fields errorDecls constDecls
    immutableDecls externalDecls functions linkedContracts
  let ownCallsAdversarial ←
    syntaxCallsAnyHelper functions ownAdversarialHelpers ctor.params #[] ctor.body.raw
  let ownExecutableBody ← rewriteForEachExecutableBody fields externalDecls ctor.params ctor.body
  let ownConsultsAdversary ← executableBodyConsultsAdversary fields constDecls immutableDecls
    externalDecls functions ownAdversarialHelpers ctor.params ownExecutableBody.raw linkedContracts
  let ownExternal := ownDirectExternal || ownCallsAdversarial || ownConsultsAdversary
  let mut mixinExternal : Array Name := #[]
  for mixinName in resolvedIncludes do
    if let some mixin ← lookupContractSyntax mixinName then
      if let some mixinCtor := mixin.ctor then
        let direct ← constructorOpensReentrancyWindow mixin.fields mixin.errorDecls mixin.constDecls
          mixin.immutableDecls mixin.externalDecls mixin.functions mixinCtor mixin.linkedContracts
        let helpers ← constructorAdversarialHelpers mixin.fields mixin.errorDecls mixin.constDecls
          mixin.immutableDecls mixin.externalDecls mixin.functions mixin.linkedContracts
        let callsAdversarial ← syntaxCallsAnyHelper mixin.functions helpers mixinCtor.params #[] mixinCtor.body.raw
        let mixinBody ← rewriteForEachExecutableBody mixin.fields mixin.externalDecls
          mixinCtor.params mixinCtor.body
        let consults ← executableBodyConsultsAdversary mixin.fields mixin.constDecls
          mixin.immutableDecls mixin.externalDecls mixin.functions helpers mixinCtor.params
          mixinBody.raw mixin.linkedContracts
        if direct || callsAdversarial || consults then
          mixinExternal := mixinExternal.push mixinName
  let containsExternalCall := ownExternal || !mixinExternal.isEmpty
  let advIdent ← Lean.Elab.Term.mkFreshIdent (mkIdentFrom (mkIdent `constructor) `_adv).raw
  let advTerm : Term ← if containsExternalCall then
      pure ⟨advIdent.raw⟩
    else
      `(Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub)
  let fnType ← if containsExternalCall then
      mkContractFnTypeWithAdversary ctor.params .unit
    else
      mkContractFnType ctor.params .unit
  match ctor.body with
  | `(term| do $[$elems:doElem]*) =>
      let mut preludes : Array (TSyntax `doElem) := #[]
      for (mixinIdent, args) in ctor.mixinInits do
        let mut targetName : Option Name := none
        for mixinName in resolvedIncludes do
          if targetName.isNone && namesMixin (toString mixinIdent.getId) mixinName then
            targetName := some (mixinName ++ Name.mkSimple "constructor")
        let tgt := mkIdent (targetName.getD (mixinIdent.getId ++ Name.mkSimple "constructor"))
        let needsAdversary := mixinExternal.any fun name =>
          namesMixin (toString mixinIdent.getId) name
        if args.isEmpty then
          if needsAdversary then
            preludes := preludes.push (← `(doElem| $tgt:ident $advTerm))
          else
            preludes := preludes.push (← `(doElem| $tgt:ident))
        else
          if needsAdversary then
            preludes := preludes.push (← `(doElem| $tgt:ident $advTerm $args*))
          else
            preludes := preludes.push (← `(doElem| $tgt:ident $args*))
      let body ← `(term| do $[$preludes:doElem]* $[$elems:doElem]*)
      let executableBody ← rewriteForEachExecutableBody fields externalDecls ctor.params body
      let executableBody := ⟨← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
        externalDecls functions ownAdversarialHelpers #[] ctor.params #[] advTerm executableBody.raw
        (linkedContracts := linkedContracts)⟩
      let fnValue ← if containsExternalCall then
          mkContractFnValueWithAdversary advIdent ctor.params executableBody
        else
          mkContractFnValue ctor.params executableBody
      let id : Ident := mkIdent (Name.mkSimple "constructor")
      `(command| def $id : $fnType := $fnValue)
  | _ =>
      mkConstructorDefCommandPublic fields errorDecls constDecls immutableDecls
        externalDecls functions ctor (linkedContracts := linkedContracts)

def mkIncludeAliasCommandsPublic
    (resolvedIncludes : Array Name) : CommandElabM (Array Cmd) := do
  let mut cmds : Array Cmd := #[]
  for mixinName in resolvedIncludes do
    match (← lookupContractSyntax mixinName) with
    | none => pure ()
    | some mixin =>
        for field in mixin.fields do
          if field.emitDef then
            let tgt := mkIdent (mixinName ++ field.ident.getId)
            cmds := cmds.push (← `(command| abbrev $(field.ident) := $tgt))
        for fn in mixin.functions do
          unless fn.isInternal do
            let tgt := mkIdent (mixinName ++ fn.ident.getId)
            cmds := cmds.push (← `(command| abbrev $(fn.ident) := $tgt))
            let predicateId ← mkSuffixedIdent fn.ident "_entrypoint"
            let predicateTgt ← mkSuffixedIdent tgt "_entrypoint"
            cmds := cmds.push (← `(command| abbrev $predicateId := $predicateTgt))
            let registryId ← mkSuffixedIdent fn.ident "_registry"
            let registryTgt ← mkSuffixedIdent tgt "_registry"
            cmds := cmds.push (← `(command| abbrev $registryId := $registryTgt))
            if fn.nonReentrantLock.isSome && fn.reentrancyTrusted then
              let unguardedId ← mkSuffixedIdent fn.ident "_unguarded"
              let unguardedTgt ← mkSuffixedIdent tgt "_unguarded"
              cmds := cmds.push (← `(command| abbrev $unguardedId := $unguardedTgt))
              let registryUnguardedId ← mkSuffixedIdent fn.ident "_registry_unguarded"
              let registryUnguardedTgt ← mkSuffixedIdent tgt "_registry_unguarded"
              cmds := cmds.push
                (← `(command| abbrev $registryUnguardedId := $registryUnguardedTgt))
        for modDecl in mixin.modifiers do
          unless modifierContainsExternalCallSyntaxPublic modDecl do
            let tgt := mkIdent (mixinName ++ modDecl.ident.getId)
            cmds := cmds.push (← `(command| abbrev $(modDecl.ident) := $tgt))
        if mixin.ctor.isSome then
          let tgt := mkIdent (mixinName ++ Name.mkSimple "constructor")
          let id : Ident := mkIdent (Name.mkSimple s!"{mixinShortName mixinName}_constructor")
          cmds := cmds.push (← `(command| abbrev $id := $tgt))
  pure cmds

def mkMergedSpecCommandPublic
    (contractName : String)
    (resolvedIncludes : Array Name) : CommandElabM Cmd := do
  let mixinSpecs : Array Term :=
    resolvedIncludes.map fun mixinName =>
      mkIdent (mixinName ++ Name.mkSimple "spec")
  `(command|
    def spec : Compiler.CompilationModel.CompilationModel :=
      Compiler.CompilationModel.mergeIncludedSpecs
        $(strTerm contractName)
        [ $[$mixinSpecs],* ]
        host_spec)

def mkFunctionCommandsPublic
    (fields : Array StorageFieldDecl)
    (roleDecls : Array RoleDecl)
    (errorDecls : Array ErrorDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (functions : Array FunctionDecl)
    (fn : FunctionDecl)
    (resolvedIncludes : Array Name := #[])
    (boundImmutableDecls : Array ImmutableDecl := immutableDecls)
    (hostModifiers : Array ModifierDecl := #[])
    (linkedContracts : Array LinkedContractDecl := #[]) : CommandElabM (Array Cmd) := do
  -- Mixin modifiers belong after ABI/enum, init, and role guards, matching
  -- `translateBodyToStmtTerms`. Prefix them onto the source body so those
  -- wrappers stay outside.
  let fnBodyWithMixin ← prefixMixinModifierExecutableBody resolvedIncludes fn fn.body hostModifiers
  let fnWithMixin := { fn with body := fnBodyWithMixin }
  let fnRoleGuardedBody ← mkRoleGuardedBody fields roleDecls fnWithMixin
  let fnDecl := { fnWithMixin with body := fnRoleGuardedBody }
  let fnGuardedBody ← mkInitGuardedBody fields fnDecl
  -- Bind only this contract's immutables. Mixin immutables keep the hidden
  -- slots computed in the mixin namespace; recomputing them against host
  -- fields would shift those slots.
  let fnBody ← mkImmutableBoundBody fields boundImmutableDecls fn fnGuardedBody
  let fnExecutableBody ← rewriteForEachExecutableBody fields externalDecls fn.params fnBody
  -- The parsed body already contains guards for the model path. Re-applying
  -- them outside all executable wrappers makes ABI validation happen before
  -- initializer, role, and modifier effects (the inner copy is harmless).
  let fnExecutableBody ← prependEnumGuards fn.params fnExecutableBody
  let modelBodyName ← mkSuffixedIdent fn.ident "_modelBody"
  let modelName ← mkSuffixedIdent fn.ident "_model"
  -- CompilationModel inlines every modifier in declared `with` order so
  -- `modifies(...)` sees the write set. The executable path still binds
  -- mixin Lean `def`s (import, not copy) and inlines host-local modifiers.
  let mut allModifiers : Array ModifierDecl := hostModifiers
  for mixinName in resolvedIncludes do
    match (← lookupContractSyntax mixinName) with
    | some mixin => allModifiers := allModifiers ++ mixin.modifiers
    | none => pure ()
  let modelFn ←
    if fn.modifiers.isEmpty || allModifiers.isEmpty then
      pure fn
    else
      let arr ← inlineModifierPrefixes allModifiers #[fn]
      match arr[0]? with
      | some inlined => pure inlined
      | none => pure fn
  let stmtTerms ← translateBodyToStmtTerms fields roleDecls errorDecls constDecls immutableDecls externalDecls functions modelFn
  -- "Takes the ExecutableCallContext" on the public path = opens a reentrancy
  -- window (model plane), issues a typed call on a `deferred` binding (G15,
  -- executable plane only), or otherwise consults the adversary (a view call, a
  -- token read or a static ECM, `executableAdversarialHelpers`); all are propagated
  -- through the helper fixed points below. Executable registry transitions
  -- (`*_registry`) route every external-call-dependent helper (`adversarialHelpers`,
  -- plus calldata readers) to its `_registry` variant.
  let directlyOpensReentrancyWindow ←
    pure ((← translatedBodyOpensReentrancyWindow stmtTerms) ||
      (← bodyNeedsLinkedCallContext externalDecls fn.params linkedContracts fnExecutableBody.raw))
  let mut adversarialHelpers : Array FunctionDecl := #[]
  let mut windowHelpers : Array FunctionDecl := #[]
  let mut calldataHelpers : Array FunctionDecl := #[]
  let mut translatedHelpers : Array (FunctionDecl × FunctionDecl) := #[]
  for helper in functions do
    let helperModel ←
      if helper.modifiers.isEmpty || allModifiers.isEmpty then
        pure helper
      else
        let arr ← inlineModifierPrefixes allModifiers #[helper]
        match arr[0]? with
        | some inlined => pure inlined
        | none => pure helper
    let helperStmtTerms ← translateBodyToStmtTerms fields roleDecls errorDecls constDecls
      immutableDecls externalDecls functions helperModel
    translatedHelpers := translatedHelpers.push (helper, helperModel)
    let helperExecutableBody ← rewriteForEachExecutableBody fields externalDecls helper.params helper.body
    let helperNeedsLinkedCtx ←
      bodyNeedsLinkedCallContext externalDecls helper.params linkedContracts helperExecutableBody.raw
    if (← translatedBodyContainsExternalCall helperStmtTerms) || helperNeedsLinkedCtx then
      adversarialHelpers := adversarialHelpers.push helper
    if (← translatedBodyOpensReentrancyWindow helperStmtTerms) || helperNeedsLinkedCtx then
      windowHelpers := windowHelpers.push helper
    if syntaxContainsCalldataRead helperModel.body.raw ||
        (← translatedBodyContainsCalldataRead helperStmtTerms) then
      calldataHelpers := calldataHelpers.push helper
  -- Reentrancy-window capability is transitive across internal helpers. Iterate to a
  -- fixed point so every caller in a multi-hop helper chain receives and forwards
  -- the same adversary instead of silently falling back to the stub.
  for _ in [:functions.size] do
    let mut grew := false
    for (helper, helperModel) in translatedHelpers do
      let callsAdversarial ← syntaxCallsAnyHelper functions adversarialHelpers helperModel.params #[] helperModel.body.raw
      if !adversarialHelpers.any (fun candidate =>
            functionSignatureKey candidate == functionSignatureKey helper) &&
          callsAdversarial then
        adversarialHelpers := adversarialHelpers.push helper
        grew := true
    if !grew then
      break
  for _ in [:functions.size] do
    let mut grew := false
    for (helper, helperModel) in translatedHelpers do
      let callsWindow ← syntaxCallsAnyHelper functions windowHelpers helperModel.params #[] helperModel.body.raw
      if !windowHelpers.any (fun candidate =>
            functionSignatureKey candidate == functionSignatureKey helper) &&
          callsWindow then
        windowHelpers := windowHelpers.push helper
        grew := true
    if !grew then
      break
  for _ in [:functions.size] do
    let mut grew := false
    for (helper, helperModel) in translatedHelpers do
      let callsCalldata ← syntaxCallsAnyHelper functions calldataHelpers helperModel.params #[] helperModel.body.raw
      if !calldataHelpers.any (fun candidate =>
            functionSignatureKey candidate == functionSignatureKey helper) &&
          callsCalldata then
        calldataHelpers := calldataHelpers.push helper
        grew := true
    if !grew then
      break
  let mut registryOnlyHelpers : Array FunctionDecl := adversarialHelpers
  for helper in calldataHelpers do
    if !registryOnlyHelpers.any (fun candidate =>
          functionSignatureKey candidate == functionSignatureKey helper) then
      registryOnlyHelpers := registryOnlyHelpers.push helper
  -- The public executable takes the context iff it consults the adversary: it opens a
  -- reentrancy window, needs the linked-call context, makes a call the adversary
  -- answers (view calls and static ECMs included), or calls a helper that does.
  let contextHelpers ← executableAdversarialHelpers fields constDecls immutableDecls
    externalDecls functions windowHelpers linkedContracts
  let callsWindow ← syntaxCallsAnyHelper functions contextHelpers modelFn.params #[] modelFn.body.raw
  let consultsAdversary ← executableBodyConsultsAdversary fields constDecls immutableDecls
    externalDecls functions contextHelpers fn.params fnExecutableBody.raw linkedContracts
  let takesCallContext := directlyOpensReentrancyWindow || callsWindow || consultsAdversary
  -- Keep the generated binder hygienic: source parameters and locals are allowed
  -- to use `_adv` without capturing the adversary threaded into rewritten calls.
  let advIdent ← Lean.Elab.Term.mkFreshIdent (mkIdentFrom fn.ident `_adv).raw
  let advTerm : Term ← if takesCallContext then
      pure ⟨advIdent.raw⟩
    else
      `(Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel.stub)
  let fnType ← if takesCallContext then
      mkContractFnTypeWithAdversary fn.params fn.returnTy
    else
      mkContractFnType fn.params fn.returnTy
  let publicExecutableBody := ⟨← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
    externalDecls functions contextHelpers #[] fn.params #[] advTerm fnExecutableBody.raw
    (linkedContracts := linkedContracts)⟩
  -- Registry executables must route every adversarial helper, including
  -- window-opening helpers, to `_registry` / `_registry_unguarded`. Restricting
  -- the suffix to non-window helpers let `entry_registry` call public `hop`,
  -- which then used stub-only nested view helpers and under-approximated the
  -- compiled callee-controlled ECM. Calldata-reading helpers are also
  -- registry-only so they observe `calldataloadLive` rather than the stub.
  let registryExecutableBody := ⟨← threadAdversaryThroughExecutableSyntax fields constDecls immutableDecls
    externalDecls functions adversarialHelpers functions fn.params #[]
      (⟨advIdent.raw⟩ : Term) fnExecutableBody.raw (linkedContracts := linkedContracts)
      (registryMode := true)⟩
  let mut extraExecutableCmds : Array Cmd := #[]
  if fn.nonReentrantLock.isSome && fn.reentrancyTrusted then
    let unguardedId ← mkSuffixedIdent fn.ident "_unguarded"
    let unguardedValue ← if takesCallContext then
        mkContractFnValueWithAdversary advIdent fn.params publicExecutableBody
      else
        mkContractFnValue fn.params publicExecutableBody
    extraExecutableCmds := extraExecutableCmds.push
      (← `(command| def $unguardedId : $fnType := $unguardedValue))
  let publicExecutableBody ← match fn.nonReentrantLock with
    | some lockIdent =>
        let lockName := toString lockIdent.getId
        let some lockField := fields.find? (fun field => field.name == lockName)
          | throwErrorAt lockIdent s!"unknown nonreentrant lock field '{lockName}'"
        `(_root_.Verity.Core.NonReentrantGuard.guarded $(natTerm lockField.slotNum) $publicExecutableBody)
    | none => pure publicExecutableBody
  let fnValue ← if takesCallContext then
      mkContractFnValueWithAdversary advIdent fn.params publicExecutableBody
    else
      mkContractFnValue fn.params publicExecutableBody
  let registryId ← mkSuffixedIdent fn.ident "_registry"
  let registryType ← mkContractFnTypeWithAdversary fn.params fn.returnTy
  if fn.nonReentrantLock.isSome && fn.reentrancyTrusted then
    let registryUnguardedId ← mkSuffixedIdent fn.ident "_registry_unguarded"
    let registryUnguardedValue ←
      mkContractFnValueWithAdversary advIdent fn.params registryExecutableBody
    extraExecutableCmds := extraExecutableCmds.push
      (← `(command| def $registryUnguardedId : $registryType := $registryUnguardedValue))
  let registryGuardedBody ← match fn.nonReentrantLock with
    | some lockIdent =>
        let lockName := toString lockIdent.getId
        let some lockField := fields.find? (fun field => field.name == lockName)
          | throwErrorAt lockIdent s!"unknown nonreentrant lock field '{lockName}'"
        `(_root_.Verity.Core.NonReentrantGuard.guarded
          $(natTerm lockField.slotNum) $registryExecutableBody)
    | none => pure registryExecutableBody
  let registryValue ←
    mkContractFnValueWithAdversary advIdent fn.params registryGuardedBody
  extraExecutableCmds := extraExecutableCmds.push
    (← `(command| def $registryId : $registryType := $registryValue))
  let modelParams ← mkModelParamsTerm fn.params
  let localObligationTerms ← (functionLocalObligationsWithArithmetic fn).mapM mkModelLocalObligationTerm
  let payableTerm ← if fn.isPayable then `(true) else `(false)
  let viewTerm ← if fn.isView then `(true) else `(false)
  let pureTerm ← if fn.isPure then `(true) else `(false)
  let noExternalCallsTerm ← if fn.noExternalCalls then `(true) else `(false)
  let allowPostInteractionWritesTerm ← if fn.allowPostInteractionWrites then `(true) else `(false)
  let nonReentrantLockTerm ← match fn.nonReentrantLock with
    | some lockIdent => `(some $(strTerm (toString lockIdent.getId)))
    | none => `(none)
  let ceiSafeTerm ← if fn.ceiSafe then `(true) else `(false)
  let reentrancyTrustedTerm ← if fn.reentrancyTrusted then `(true) else `(false)
  let requiresRoleTerm ← match fn.requiresRole with
    | some roleIdent => `(some $(strTerm (toString roleIdent.getId)))
    | none => `(none)
  let modifiesTerms : Array Term := fn.modifies.map fun ident => strTerm (toString ident.getId)
  let returnTypeTerm ← modelReturnTypeTerm fn.returnTy
  let returnsTerm ← modelReturnsTerm fn.returnTy

  let fnCmd : Cmd ← `(command| def $fn.ident : $fnType := $fnValue)
  let entrypointPredicateName ← mkSuffixedIdent fn.ident "_entrypoint"
  let registryAdvIdent ← Lean.Elab.Term.mkFreshIdent
    (mkIdentFrom fn.ident `_registryAdv).raw
  let transitionIdent ← Lean.Elab.Term.mkFreshIdent
    (mkIdentFrom fn.ident `_transition).raw
  let contextIdent ← Lean.Elab.Term.mkFreshIdent
    (mkIdentFrom fn.ident `_callbackContext).raw
  let registryAdv : Ident := ⟨registryAdvIdent.raw⟩
  let transition : Ident := ⟨transitionIdent.raw⟩
  let context : Ident := ⟨contextIdent.raw⟩
  -- The executable resolver is existentially quantified: a registered
  -- transition may come from any `ExecutableCallContext` carrying the
  -- registry adversary (e.g. `ofCallEnv`), not only from `ofAdversary`,
  -- whose resolver fixes target/value to 0 (Codex P1 on #2406).
  let resolveIdent ← Lean.Elab.Term.mkFreshIdent
    (mkIdentFrom fn.ident `_registryResolve).raw
  let resolve : Ident := ⟨resolveIdent.raw⟩
  let mut applied : Term := registryId
  applied ← `($applied ({ adversary := $registryAdv:ident, resolve := $resolve:ident } :
    _root_.Contracts.ExecutableCallContext))
  let mut registryParams : Array (Ident × Term) := #[]
  for param in fn.params do
    let paramTy ← contractValueTypeTerm param.ty
    let paramIdent ← Lean.Elab.Term.mkFreshIdent
      (mkIdentFrom param.ident `_registryArg).raw
    let registryParam : Ident := ⟨paramIdent.raw⟩
    registryParams := registryParams.push (registryParam, paramTy)
    applied ← `($applied $registryParam:ident)
  let mut registryBody : Term ←
    `(($transition:ident : _root_.Verity.ContractState → _root_.Verity.ContractState) =
      Compiler.CompilationModel.DenoteExternalCalls.callbackContractTransition
        $context:ident $applied)
  if !fn.isPayable then
    registryBody ← `(($context:ident).msgValue = 0 ∧ $registryBody)
  -- Tie Lean arguments to the same ABI calldata the compiled dispatcher
  -- ABI-decodes (`calldatasizeGuard` + `calldataload`). `receive` is
  -- compiled only when `calldatasize == 0`. Dynamic types use
  -- `abiEncodeDispatchArgs`, not `ExternalArg.toWords`.
  if fn.name == "receive" then
    registryBody ←
      `(Compiler.CompilationModel.DenoteExternalCalls.receiveCalldataMatches
          $context:ident ∧ $registryBody)
  else if fn.name != "fallback" then
    let mut dispatchValTerms : Array Term := #[]
    let mut kindTerms : Array Term := #[]
    for (param, (paramIdent, _)) in fn.params.zip registryParams do
      dispatchValTerms := dispatchValTerms.push
        (← dispatchValTermForType param.ty ⟨paramIdent.raw⟩)
      kindTerms := kindTerms.push (← scalarLoadKindTerm param.ty)
    let argWordsTerm ←
      if dispatchValTerms.isEmpty then
        `( ([] : List Nat) )
      else
        `(Compiler.CompilationModel.DenoteExternalCalls.abiEncodeDispatchArgs
            ([ $[$dispatchValTerms],* ] : List Compiler.CompilationModel.DenoteExternalCalls.DispatchVal))
    let usesScalarNorm := fn.params.any fun p =>
      match p.ty with
      | .bool | .uint8 | .uint16 | .uintN _ | .address | .bytesN _ => true
      | _ => false
    if usesScalarNorm then
      let kindsTerm ←
        if kindTerms.isEmpty then
          `( ([] : List Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind) )
        else
          `( ([ $[$kindTerms],* ] :
              List Compiler.CompilationModel.DenoteExternalCalls.ScalarLoadKind) )
      registryBody ←
        `(Compiler.CompilationModel.DenoteExternalCalls.dispatchCalldataMatchesKinds
            $context:ident $kindsTerm $argWordsTerm ∧ $registryBody)
    else
      registryBody ←
        `(Compiler.CompilationModel.DenoteExternalCalls.dispatchCalldataMatches
            $context:ident $argWordsTerm ∧ $registryBody)
  for (paramIdent, paramTy) in registryParams.reverse do
    registryBody ← `(∃ $paramIdent:ident : $paramTy, $registryBody)
  registryBody ←
    `(∃ $resolve:ident :
        String → Nat → Option Compiler.CompilationModel.DenoteFunctionCalls.LinkedExternal,
      $registryBody)
  registryBody ←
    `(∃ $context:ident :
        Compiler.CompilationModel.DenoteExternalCalls.CallbackContext,
      $registryBody)
  let entrypointCmd : Cmd ← `(command|
    def $entrypointPredicateName
        ($registryAdv:ident :
          Compiler.CompilationModel.DenoteExternalCalls.AdversaryModel)
        ($transition:ident : _root_.Verity.ContractState → _root_.Verity.ContractState) : Prop :=
      $registryBody)
  let bodyCmd : Cmd ← `(command| def $modelBodyName : List Compiler.CompilationModel.Stmt := [ $[$stmtTerms],* ])
  let modelNameTerm :=
    if fn.isInternal then
      strTerm (internalHelperSpecNameFor fn)
    else
      strTerm fn.name
  let internalTerm ← if fn.isInternal then `(true) else `(false)
  let modelCmd : Cmd ← `(command| def $modelName : Compiler.CompilationModel.FunctionSpec := {
    name := $modelNameTerm
    params := $modelParams
    returnType := $returnTypeTerm
    «returns» := $returnsTerm
    isPayable := $payableTerm
    isView := $viewTerm
    isPure := $pureTerm
    noExternalCalls := $noExternalCallsTerm
    allowPostInteractionWrites := $allowPostInteractionWritesTerm
    nonReentrantLock := $nonReentrantLockTerm
    ceiSafe := $ceiSafeTerm
    reentrancyTrusted := $reentrancyTrustedTerm
    requiresRole := $requiresRoleTerm
    modifies := [ $[$modifiesTerms],* ]
    localObligations := [ $[$localObligationTerms],* ]
    body := $modelBodyName
    isInternal := $internalTerm
  })
  pure (extraExecutableCmds ++ #[fnCmd, entrypointCmd, bodyCmd, modelCmd])

/-- Emit the contract-wide union of all externally callable entrypoint
predicates.  Each per-function predicate keeps arguments existential, ties
them to compiled-dispatch ABI calldata (`abiEncodeDispatchArgs`), and uses the
registry's explicit adversary when the function opens a reentrancy window. -/
def mkEntrypointRegistryCommandPublic (functions : Array FunctionDecl) : CommandElabM Cmd := do
  let advIdent ← Lean.Elab.Term.mkFreshIdent (mkIdent `_registryAdv).raw
  let transitionIdent ← Lean.Elab.Term.mkFreshIdent (mkIdent `_transition).raw
  let registryAdv : Ident := ⟨advIdent.raw⟩
  let transition : Ident := ⟨transitionIdent.raw⟩
  let mut body : Term ← `(False)
  for fn in functions.reverse do
    unless fn.isInternal do
      let predicateName ← mkSuffixedIdent fn.ident "_entrypoint"
      body ← `($predicateName $registryAdv:ident $transition:ident ∨ $body)
  let id := mkIdent (Name.mkSimple "entrypointRegistry")
  `(command|
    def $id : Compiler.CompilationModel.DenoteExternalCalls.EntrypointRegistry :=
      fun $registryAdv:ident $transition:ident => $body)

def mkSpecCommandPublic
    (contractName : String)
    (fields : Array StorageFieldDecl)
    (roleDecls : Array RoleDecl)
    (errorDecls : Array ErrorDecl)
    (eventDecls : Array EventDecl)
    (constDecls : Array ConstantDecl)
    (immutableDecls : Array ImmutableDecl)
    (externalDecls : Array ExternalDecl)
    (ctor : Option ConstructorDecl)
    (modifiers : Array ModifierDecl)
    (functions : Array FunctionDecl)
    (adtDecls : Array AdtDecl)
    (storageNamespace : Option Nat)
    (specIdent : Ident := mkIdent (Name.mkSimple "spec"))
    (translationFields : Array StorageFieldDecl := fields)
    (translationErrorDecls : Array ErrorDecl := errorDecls)
    (translationConstDecls : Array ConstantDecl := constDecls)
    (translationImmutableDecls : Array ImmutableDecl := immutableDecls)
    (translationExternalDecls : Array ExternalDecl := externalDecls)
    (translationFunctions : Array FunctionDecl := functions)
    (constructorImmutableDecls : Array ImmutableDecl := immutableDecls)
    (strictCalls : Bool := false) : CommandElabM Cmd :=
  mkSpecCommand contractName fields roleDecls errorDecls eventDecls constDecls immutableDecls externalDecls ctor modifiers functions adtDecls storageNamespace specIdent translationFields translationErrorDecls translationConstDecls translationImmutableDecls translationExternalDecls translationFunctions constructorImmutableDecls strictCalls

def mkFindIdxFieldSimpCommandsPublic
    (contractIdent : Ident)
    (fields : Array StorageFieldDecl) : CommandElabM (Array Cmd) :=
  mkFindIdxFieldSimpCommands contractIdent fields

def mkFindIdxParamSimpCommandsPublic
    (contractIdent : Ident)
    (ctor : Option ConstructorDecl)
    (functions : Array FunctionDecl) : CommandElabM (Array Cmd) :=
  mkFindIdxParamSimpCommands contractIdent ctor functions

/-- Public wrapper for `contractValueTypeTerm`, used by the semantic bridge
    theorem generator in `Bridge.lean` (Issue #998). -/
def contractValueTypeTermPublic (ty : ValueType) : CommandElabM Term :=
  contractValueTypeTerm ty

/-- Public wrapper for `strTerm`, used by the semantic bridge
    theorem generator in `Bridge.lean` (Issue #998). -/
def strTermPublic (s : String) : Term := strTerm s

/-- Public wrapper for `natTerm`, used by the semantic bridge
    theorem generator in `Bridge.lean` (Issue #998). -/
def natTermPublic (n : Nat) : Term := natTerm n

end Verity.Macro
