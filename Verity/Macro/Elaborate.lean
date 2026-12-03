import Lean
import Verity.Macro.Syntax
import Verity.Macro.Executable
import Verity.Macro.Translate
import Verity.Macro.Bridge
import Verity.Macro.EffectAnalysis
import Verity.Core.Intrinsics
import Verity.Core.Uint256

namespace Verity.Macro

open Lean
open Lean.Elab
open Lean.Elab.Command

private abbrev pure {m : Type u → Type v} [Pure m] {α : Type u} (a : α) : m α := Pure.pure a
private abbrev bind {m : Type u → Type v} [Bind m] {α β : Type u} (x : m α) (f : α → m β) : m β := Bind.bind x f

set_option hygiene false

partial def parseIntrinsicTemplateExpr (stx : TSyntax `verityIntrinsicTemplateExpr) :
    CommandElabM Compiler.Yul.YulExpr := do
  match stx with
  | `(verityIntrinsicTemplateExpr| $func:ident ( $[$args:verityIntrinsicTemplateExpr],* )) => do
      pure <| Compiler.Yul.YulExpr.call (toString func.getId)
        (← args.toList.mapM parseIntrinsicTemplateExpr)
  | `(verityIntrinsicTemplateExpr| $name:ident) =>
      pure <| Compiler.Yul.YulExpr.ident (toString name.getId)
  | `(verityIntrinsicTemplateExpr| $n:num) =>
      pure <| Compiler.Yul.YulExpr.lit n.getNat
  | `(verityIntrinsicTemplateExpr| $s:str) =>
      pure <| Compiler.Yul.YulExpr.str s.getString
  | _ =>
      throwErrorAt stx "unsupported intrinsic template expression"

def parseIntrinsicTemplateStmt (stx : TSyntax `verityIntrinsicTemplateStmt) :
    CommandElabM Compiler.Yul.YulStmt := do
  match stx with
  | `(verityIntrinsicTemplateStmt| let $name:ident := $value:verityIntrinsicTemplateExpr) =>
      pure <| Compiler.Yul.YulStmt.let_ (toString name.getId) (← parseIntrinsicTemplateExpr value)
  | `(verityIntrinsicTemplateStmt| $name:ident := $value:verityIntrinsicTemplateExpr) =>
      pure <| Compiler.Yul.YulStmt.assign (toString name.getId) (← parseIntrinsicTemplateExpr value)
  | `(verityIntrinsicTemplateStmt| yulcall $func:ident ( $[$args:verityIntrinsicTemplateExpr],* )) =>
      pure <| Compiler.Yul.YulStmt.exprStmt
        (Compiler.Yul.YulExpr.call (toString func.getId)
          (← args.toList.mapM parseIntrinsicTemplateExpr))
  | `(verityIntrinsicTemplateStmt| comment $text:str) =>
      pure <| Compiler.Yul.YulStmt.comment text.getString
  | `(verityIntrinsicTemplateStmt| leave) =>
      pure Compiler.Yul.YulStmt.leave
  | _ =>
      throwErrorAt stx "unsupported intrinsic template statement"

private def cleanTypeSyntaxString (ty : Term) : String :=
  String.ofList <| (toString ty).toList.filter (fun c => c != '`')

private def isUint256TypeSyntax (ty : Term) : Bool :=
  let rendered := cleanTypeSyntaxString ty
  rendered == "Uint256" ||
    rendered == "Verity.Uint256" ||
    rendered == "Verity.Core.Uint256" ||
    rendered.endsWith ".Uint256"

private def parseIntrinsicProofStatus (status : Ident) : CommandElabM String := do
  let rendered := toString status.getId
  match rendered with
  | "proved" | "assumed" | "unchecked" => pure rendered
  | _ =>
      throwErrorAt status
        "unsupported proof status for verity_intrinsic obligation; expected proved, assumed, or unchecked"

/-- Compute the inter-procedural `MacroEffectSummary` table across all functions
and internal helpers of an elaborated `CompilationModel` (`#2435`). -/
def elabSpecEffectSummaries
    (spec : Compiler.CompilationModel.CompilationModel) :
    List (String × MacroEffectSummary) :=
  computeHelperEffectSummaries spec.functions

/-- Query whether an internal helper in `spec` transitively performs a mutable
external interaction (`#2435`). -/
def elabHelperHasExternalInteraction
    (spec : Compiler.CompilationModel.CompilationModel)
    (helperName : String) : Bool :=
  helperHasExternalInteraction spec.functions helperName

/-- Query whether `fn` is inter-procedurally CEI-compliant under `spec` (`#2435`). -/
def elabFunctionIsInterprocedurallyCEICompliant
    (spec : Compiler.CompilationModel.CompilationModel)
    (fn : Compiler.CompilationModel.FunctionSpec) : Bool :=
  functionIsInterprocedurallyCEICompliant spec.functions fn

/-- When a contract declares or inherits internal helper functions, wrap the
generated `spec` / `host_spec` definition with `resolveInternalHelperCEI` so
pure, view, and storage-only helpers (`hasExternalInteraction = false`) do not
trigger false-positive single-function CEI barriers (`#2435`). -/
def wrapSpecCommandWithHelperCEI
    (hasInternalHelpers : Bool) (specCmd : Cmd) : CommandElabM Cmd := do
  if !hasInternalHelpers then
    pure specCmd
  else
    match specCmd with
    | `(command| def $specIdent:ident : Compiler.CompilationModel.CompilationModel := $rhs:term) =>
        `(command| def $specIdent:ident : Compiler.CompilationModel.CompilationModel :=
            Verity.Macro.resolveInternalHelperCEI $rhs)
    | _ => pure specCmd

private def elabVerityContractOrMixin (stx : Syntax) : CommandElabM Unit := do
  let parsed ← parseContractSyntax stx
  let contractName := parsed.contractName
  let structDecls := parsed.structDecls
  let adtDecls := parsed.adtDecls
  let fields := parsed.fields
  let roleDecls := parsed.roleDecls
  let storageStructAccessors := parsed.storageStructAccessors
  let errorDecls := parsed.errorDecls
  let eventDecls := parsed.eventDecls
  let constDecls := parsed.constDecls
  let immutableDecls := parsed.immutableDecls
  let externalDecls := parsed.externalDecls
  let ctor := parsed.ctor
  let modifiers := parsed.modifiers
  let functions := parsed.functions
  let storageNamespace := parsed.storageNamespace
  let isMixin := parsed.isMixin
  let resolvedIncludes := parsed.resolvedIncludes

  validateConstantDeclsPublic constDecls
  validateImmutableDeclsPublic fields constDecls immutableDecls ctor
  validateExternalDeclsPublic externalDecls
  ensureCollisionFreeStorageFields fields
  let mut mixinModifiers : Array ModifierDecl := #[]
  let mut mixinFields : Array StorageFieldDecl := #[]
  let mut mixinErrorDecls : Array ErrorDecl := #[]
  let mut mixinEventDecls : Array EventDecl := #[]
  let mut mixinConstDecls : Array ConstantDecl := #[]
  let mut mixinImmutableDecls : Array ImmutableDecl := #[]
  let mut mixinExternalDecls : Array ExternalDecl := #[]
  let mut mixinFunctions : Array FunctionDecl := #[]
  let mut mixinRoleDecls : Array RoleDecl := #[]
  let mut mixinParsed : Array (Name × ParsedContractSyntax) := #[]
  for mixinName in resolvedIncludes do
    match (← lookupContractSyntaxPublic mixinName) with
    | some mixin =>
        mixinModifiers := mixinModifiers ++ mixin.modifiers
        mixinFields := mixinFields ++ mixin.fields
        mixinErrorDecls := mixinErrorDecls ++ mixin.errorDecls
        mixinEventDecls := mixinEventDecls ++ mixin.eventDecls
        mixinConstDecls := mixinConstDecls ++ mixin.constDecls
        mixinImmutableDecls := mixinImmutableDecls ++ mixin.immutableDecls
        mixinExternalDecls := mixinExternalDecls ++ mixin.externalDecls
        mixinFunctions := mixinFunctions ++ mixin.functions
        mixinRoleDecls := mixinRoleDecls ++ mixin.roleDecls
        mixinParsed := mixinParsed.push (mixinName, mixin)
    | none => pure ()
  let translationFields := mixinFields ++ fields
  let translationErrorDecls := mixinErrorDecls ++ errorDecls
  let translationEventDecls := mixinEventDecls ++ eventDecls
  let translationConstDecls := mixinConstDecls ++ constDecls
  let translationImmutableDecls := mixinImmutableDecls ++ immutableDecls
  let translationExternalDecls := mixinExternalDecls ++ externalDecls
  let translationFunctions := mixinFunctions ++ functions
  let translationRoleDecls := mixinRoleDecls ++ roleDecls
  validateGeneratedDefNamesPublic structDecls translationFields translationConstDecls
    translationImmutableDecls (mixinModifiers ++ modifiers) translationFunctions
  validateFunctionDeclsPublic translationFields translationErrorDecls translationEventDecls
    translationConstDecls translationImmutableDecls translationExternalDecls ctor
    (mixinModifiers ++ modifiers) translationFunctions

  let declarationNs ← getCurrNamespace
  elabCommand (← `(namespace $contractName))
  try
    for constant in constDecls do
      elabCommand (← mkConstantDefCommandPublic constant)

    for structDecl in structDecls do
      elabCommand (← mkStructDefCommandPublic structDecl)
      elabCommand (← mkStructEventArgInstanceCommandPublic structDecl)
      elabCommand (← mkStructExternalArgInstanceCommandPublic structDecl)
      elabCommand (← mkStructToDispatchValInstanceCommandPublic structDecl)
      elabCommand (← mkStructExternalResultInstanceCommandPublic structDecl)
    for ev in eventDecls do
      if eventHasCompositeParam ev then
        elabCommand (← mkEventParamTypesCommandPublic ev)

    let aliasCmds ← mkIncludeAliasCommandsPublic resolvedIncludes
    for cmd in aliasCmds do
      elabCommand cmd

    for field in fields do
      if field.emitDef then
        elabCommand (← mkStorageDefCommandPublic field)

    for accessor in storageStructAccessors do
      for cmd in (← mkStorageStructAccessorCommandsPublic accessor) do
        elabCommand cmd

    for imm in immutableDecls.zipIdx do
      elabCommand (← mkStorageDefCommandPublic (immutableStorageFieldDecl fields imm.1 imm.2))

    for cmd in (← mkExecutableStructMappingCommandsPublic fields) do
      elabCommand cmd

    -- Emit storageNamespace : Nat for the contract (#1730, Axis 4 Step 4a).
    -- Use the resolved namespace from parseContractSyntax to respect custom keys.
    elabCommand (← mkStorageNamespaceCommand (toString contractName.getId) storageNamespace)

    if isMixin then
      for modDecl in modifiers do
        unless modifierContainsExternalCallSyntaxPublic modDecl do
          elabCommand (← mkModifierDefCommandPublic modDecl)

    -- Translation (not storage-def emission) must see mixin fields/decls so
    -- inlined mixin-modifier CompilationModel bodies can resolve slots,
    -- custom errors, constants, and helpers.
    for fn in functions do
      let fnCmds ← mkFunctionCommandsPublic translationFields translationRoleDecls
        translationErrorDecls translationConstDecls translationImmutableDecls
        translationExternalDecls translationFunctions fn resolvedIncludes
        (boundImmutableDecls := immutableDecls) (hostModifiers := modifiers)
        (linkedContracts := parsed.linkedContracts)
      for cmd in fnCmds do
        elabCommand cmd
      elabCommand (← mkBridgeCommand fn.ident)

    for fn in translationFunctions do
      if !fn.isInternal || functions.any (fun hostFn => hostFn.ident.getId == fn.ident.getId) then
        if let some registryEqCmd ← mkRegistryEqCommand? fn then
          elabCommand registryEqCmd

    elabCommand (← mkEntrypointRegistryCommandPublic translationFunctions)
    for cmd in (← mkEntrypointRegistryHelperCommands translationFunctions) do
      elabCommand cmd

    -- Constructors may call internal helpers, so emit them only after the
    -- executable helper definitions are available in the namespace.
    if isMixin then
      match ctor with
      | some ctorDecl =>
          elabCommand (← mkConstructorDefCommandPublic translationFields translationErrorDecls
            translationConstDecls translationImmutableDecls translationExternalDecls
            translationFunctions ctorDecl (linkedContracts := parsed.linkedContracts))
      | none => pure ()

    if !resolvedIncludes.isEmpty then
      match ctor with
      | some ctorDecl =>
          elabCommand (← mkHostConstructorDefCommandPublic translationFields
            translationErrorDecls translationConstDecls translationImmutableDecls
            translationExternalDecls translationFunctions resolvedIncludes ctorDecl
            (linkedContracts := parsed.linkedContracts))
      | none => pure ()

    -- Ordinary contracts also get an executable `constructor` (verity#2465),
    -- so a creation boundary can run the generated constructor body instead
    -- of a hand-extracted helper. Best effort: a constructor whose body has
    -- no executable lowering (e.g. `String` parameters) keeps the previous
    -- behaviour (compilation model only) instead of failing elaboration.
    if !isMixin && resolvedIncludes.isEmpty then
      match ctor with
      | some ctorDecl =>
          -- Binders get synthetic source info: the generated `def` must not
          -- re-report unused constructor parameters on the user's source.
          let ctorDecl := { ctorDecl with
            params := ctorDecl.params.map fun p => { p with ident := mkIdent p.ident.getId } }
          let saved ← get
          let hadErrors := saved.messages.hasErrors
          try
            elabCommand (← mkConstructorDefCommandPublic translationFields translationErrorDecls
              translationConstDecls translationImmutableDecls translationExternalDecls
              translationFunctions ctorDecl (linkedContracts := parsed.linkedContracts))
            if (← get).messages.hasErrors && !hadErrors then
              set saved
          catch _ =>
            set saved
      | none => pure ()

    let specName : Ident :=
      if resolvedIncludes.isEmpty then mkIdent (Name.mkSimple "spec")
      else mkIdent (Name.mkSimple "host_spec")
    let mut modelCtor := ctor
    if !resolvedIncludes.isEmpty then
      match ctor with
      | some ctorDecl =>
          modelCtor := some (← expandMixinConstructorForModelPublic
            translationFields translationConstDecls translationImmutableDecls
            translationExternalDecls ctorDecl mixinParsed)
      | none => pure ()
    let constructorImmutableDecls :=
      includedMixinImmutablesForHostPublic ctor mixinParsed ++ immutableDecls
    let hasInternalHelpers := translationFunctions.any (·.isInternal)
    let rawSpecCmd ← mkSpecCommandPublic (toString contractName.getId) fields roleDecls errorDecls eventDecls constDecls immutableDecls externalDecls modelCtor modifiers functions adtDecls storageNamespace specName translationFields translationErrorDecls translationConstDecls translationImmutableDecls translationExternalDecls translationFunctions constructorImmutableDecls
      (strictCalls := parsed.strictCalls)
    elabCommand (← wrapSpecCommandWithHelperCEI hasInternalHelpers rawSpecCmd)
    if !resolvedIncludes.isEmpty then
      let rawMergedSpecCmd ← mkMergedSpecCommandPublic (toString contractName.getId) resolvedIncludes
      elabCommand (← wrapSpecCommandWithHelperCEI hasInternalHelpers rawMergedSpecCmd)

    let findIdxSimpCmds ← mkFindIdxFieldSimpCommandsPublic contractName fields
    for cmd in findIdxSimpCmds do
      elabCommand cmd

    let findIdxParamSimpCmds ← mkFindIdxParamSimpCommandsPublic contractName ctor functions
    for cmd in findIdxParamSimpCmds do
      elabCommand cmd

    -- Emit per-function semantic preservation theorem skeletons after spec generation.
    for fn in functions do
      elabCommand (← mkSemanticBridgeCommand contractName fields fn)

    -- Emit per-function _is_view theorems for view functions (#1729, Axis 3 Step 1a).
    for fn in functions do
      if fn.isView then
        elabCommand (← mkViewTheoremCommand fn)
        if fn.params.isEmpty && fn.requiresRole.isNone && fn.nonReentrantLock.isNone then
          if let some cmd ← mkViewFrameTheoremCommand fn functions then
            elabCommand cmd

    -- Emit per-function _is_pure theorems for pure functions.
    for fn in functions do
      if fn.isPure then
        elabCommand (← mkPureTheoremCommand fn)

    registerContractSyntax (declarationNs ++ contractName.getId) parsed

    -- Emit per-function _no_calls theorems for no_external_calls functions (#1729, Axis 3 Step 1c).
    for fn in functions do
      if fn.noExternalCalls then
        elabCommand (← mkNoCallsTheoremCommand fn)

    -- Emit per-function _modifies theorem and _frame definition for
    -- functions with modifies(...) annotation (#1729, Axis 3 Step 1b).
    -- Mixin / include functions keep the frame definition; the automatic
    -- `_frame_holds` simp proof cannot close over mixin `require` guards.
    let generateExecutionFrame := !isMixin && resolvedIncludes.isEmpty
    for fn in functions do
      if !fn.modifies.isEmpty then
        elabCommand (← mkModifiesTheoremCommand fn)
        let frameCmds ← mkFrameDefCommand translationFields fn generateExecutionFrame
        for cmd in frameCmds do
          elabCommand cmd

    -- Emit per-function _effects conjunction theorem when multiple effect
    -- annotations are active on the same function (#1729, Axis 3 Step 1d).
    for fn in functions do
      if effectAnnotationCount fn ≥ 2 then
        elabCommand (← mkEffectsTheoremCommand fn)

    -- Emit per-function _cei_compliant theorem for functions that use default
    -- CEI enforcement (rung 1) — i.e. not opted out via any escalation rung.
    -- (#1728, Axis 2 Step 2a)
    for fn in functions do
      if !fn.allowPostInteractionWrites && fn.nonReentrantLock.isNone && !fn.ceiSafe then
        elabCommand (← mkCEICompliantTheoremCommand fn)

    -- Emit per-function _nonreentrant theorem for functions with nonreentrant(field).
    -- (#1728, Axis 2 Step 2b — known-safe guard rung)
    for fn in functions do
      match fn.nonReentrantLock with
      | some lockIdent =>
          elabCommand (← mkNonReentrantTheoremCommand fn (toString lockIdent.getId))
      | none => pure ()

    -- Emit per-function _cei_safe theorem for functions with cei_safe annotation.
    -- (#1728, Axis 2 Step 2b — Lean proof rung)
    for fn in functions do
      if fn.ceiSafe then
        elabCommand (← mkCEISafeTheoremCommand fn)

    -- Emit per-function _requires_role theorem for functions with requires(field).
    -- (#1728, Axis 2 Step 2c — access control)
    for role in roleDecls do
      elabCommand (← mkRoleDeclTheoremCommand role)

    for fn in functions do
      match fn.requiresRole with
      | some roleIdent =>
          elabCommand (← mkRequiresRoleTheoremCommand fn (toString roleIdent.getId))
          match roleDecls.find? (fun role => role.name == toString roleIdent.getId) with
          | some role => elabCommand (← mkAccessControlTheoremCommand fn role)
          | none => pure ()
      | none => pure ()

    elabCommand (← `(end $contractName))
  catch err =>
    elabCommand (← `(end $contractName))
    throw err

@[command_elab verityContractCmd]
def elabVerityContract : CommandElab := fun stx =>
  elabVerityContractOrMixin stx

@[command_elab verityMixinCmd]
def elabVerityMixin : CommandElab := fun stx =>
  elabVerityContractOrMixin stx

/-- The generated wrapper of the `verity_intrinsic` named `intrinsicName`: the only
declaration of that name, or, when several namespaces declare it, the one in scope. -/
def intrinsicWrapperNamed? (intrinsicName : String) : Term.TermElabM (Option Name) := do
  let candidates := (registeredIntrinsicEntries (← getEnv)).filter
    (·.decl.name == intrinsicName)
  match candidates.toList with
  | [] => pure none
  | [entry] => pure (some entry.wrapper)
  | _ =>
      let resolved ← try
          some <$> realizeGlobalConstNoOverload (mkIdent intrinsicName.toName)
        catch _ => pure none
      match resolved.bind fun r => candidates.find? (·.wrapper == r) with
      | some entry => pure (some entry.wrapper)
      | none =>
          throwError s!"intrinsic '{intrinsicName}' is declared in several namespaces; \
            open the one that declares the intended `verity_intrinsic`"

/-- EDSL meaning of `intrinsic[_<fork>] name lowering [args]`: the declared
`semantics :=` (the generated wrapper) applied to `args`. An undeclared name has
no model, so it elaborates to `panic!` (a consumer `macro_rules` may override it). -/
@[term_elab intrinsicSemanticsTerm]
def elabIntrinsicSemantics : Term.TermElab := fun stx expectedType? => do
  let name : Term := ⟨stx[1]⟩
  let args : Term := ⟨stx[2]⟩
  let intrinsicName? : Option String :=
    match name with
    | `(term| $id:ident) => some (toString id.getId)
    | other => other.raw.isStrLit?
  let wrapper? ← match intrinsicName? with
    | some intrinsicName => intrinsicWrapperNamed? intrinsicName
    | none => pure none
  if let some wrapper := wrapper? then
    if let `(term| [ $[$xs],* ]) := args then
      return ← Term.elabTerm (← `($(mkCIdent wrapper) $xs*)) expectedType?
  Term.elabTerm (← `(panic! "verity intrinsic has no declared semantics; declare it with \
    `verity_intrinsic` or add a consumer macro_rules override")) expectedType?

@[command_elab verityIntrinsicCmd]
def elabVerityIntrinsic : CommandElab := fun stx => do
  match stx with
  -- Accept one or more comma-separated typed parameters (#1977). The Yul
  -- `verbatim` lowering's input arity must match the parameter count.
  | `(verity_intrinsic $name:ident ( $[ $paramNames:ident : $paramTypes:term ],* ) : $retTy:term
        where $pureKw:ident; yul := $yul:verityIntrinsicYul; min_fork := $fork:ident;
        semantics := $semantics:term; obligation [ $[$obligations:verityIntrinsicObligation],* ]) => do
      unless toString pureKw.getId == "pure" do
        throwErrorAt pureKw "verity_intrinsic currently supports only pure intrinsics"
      if paramNames.size == 0 then
        throwErrorAt stx "verity_intrinsic requires at least one parameter"
      for pair in paramNames.zip paramTypes do
        unless isUint256TypeSyntax pair.2 do
          throwErrorAt pair.2
            s!"verity_intrinsic parameter '{toString pair.1.getId}' must have type Uint256; got {cleanTypeSyntaxString pair.2}"
      unless isUint256TypeSyntax retTy do
        throwErrorAt retTy s!"verity_intrinsic return type must be Uint256; got {cleanTypeSyntaxString retTy}"
      let parsedObligations ← obligations.mapM fun obligation => do
        match obligation with
        | `(verityIntrinsicObligation| $obligationName:ident := $status:ident $message:str) => do
            let statusString ← parseIntrinsicProofStatus status
            pure (toString obligationName.getId, statusString, message.getString)
        | _ =>
            throwErrorAt obligation "expected obligation entry `<name> := assumed \"reason\"`"
      let yulLowering ←
        match yul with
        | `(verityIntrinsicYul| verbatim $inArity:num $outArity:num (hex $opcode:str)) =>
            if inArity.getNat != paramNames.size then
              throwErrorAt yul s!"verity_intrinsic `verbatim` input arity {inArity.getNat} does not match the {paramNames.size} declared parameter(s)"
            pure <| Verity.Core.Intrinsics.YulLowering.verbatim
              inArity.getNat outArity.getNat opcode.getString
        | `(verityIntrinsicYul| builtin $builtin:str) =>
            -- Cross-check builtin input arity against the declared parameter
            -- count when the builtin has a known fixed arity. Builtins not
            -- listed in `yulBuiltinArity?` (e.g. custom precompile wrappers)
            -- still go through without enforcement so consumers can register
            -- novel names.
            let builtinName := builtin.getString
            match Verity.Core.Intrinsics.yulBuiltinArity? builtinName with
            | some (inArity, _outArity) =>
                if inArity != paramNames.size then
                  throwErrorAt yul s!"verity_intrinsic `builtin \"{builtinName}\"` expects {inArity} input(s) but {paramNames.size} parameter(s) were declared"
            | none => pure ()
            pure <| Verity.Core.Intrinsics.YulLowering.builtin builtinName
        | `(verityIntrinsicYul| [template ( $[$templateParams:ident],* ) -> $output:ident := [ $[$body:verityIntrinsicTemplateStmt],* ]]) =>
            if templateParams.size != paramNames.size then
              throwErrorAt yul s!"verity_intrinsic `template` input arity {templateParams.size} does not match the {paramNames.size} declared parameter(s)"
            for pair in templateParams.zip paramNames do
              let templateParam := toString pair.1.getId
              let declaredParam := toString pair.2.getId
              unless templateParam == declaredParam do
                throwErrorAt pair.1 s!"verity_intrinsic `template` parameter '{templateParam}' does not match declared parameter '{declaredParam}'"
            let bodyStmts ← body.toList.mapM parseIntrinsicTemplateStmt
            pure <| Verity.Core.Intrinsics.YulLowering.template
              (templateParams.toList.map (fun p => toString p.getId))
              (toString output.getId)
              bodyStmts
              parsedObligations.toList
        | _ =>
            throwErrorAt yul "expected `verbatim <inputs> <outputs> (hex \"...\")`, `builtin \"...\"`, or `[template (<params>) -> <output> := [<statements>]]`"
      match yulLowering.outputArity? with
      | some 1 => pure ()
      | some outArity =>
          throwErrorAt yul s!"verity_intrinsic lowering must produce exactly 1 output word, got {outArity}"
      | none => pure ()
      let minFork ←
        match Verity.Core.Intrinsics.HardFork.parse? (toString fork.getId) with
        | some parsed => pure parsed
        | none => throwErrorAt fork
            s!"unknown intrinsic min_fork '{toString fork.getId}' (expected cancun, prague, osaka, or fusaka alias)"
      let nameStr := toString name.getId
      let paramNameStrs : List String := paramNames.toList.map (fun id => toString id.getId)
      let paramTypeStrs : List String := paramTypes.toList.map toString
      let decl : Verity.Core.Intrinsics.IntrinsicDecl := {
        name := nameStr,
        paramNames := paramNameStrs,
        paramTypes := paramTypeStrs,
        returnType := toString retTy,
        isPure := true,
        yul := yulLowering,
        minFork := minFork,
        obligations := parsedObligations.toList,
        sourceHint := some "elabVerityIntrinsic"
      }
      -- Emit `def name : T1 -> T2 -> ... -> Tn -> retTy := semantics`.
      -- Curried right-associative arrow chain matches Lean's standard
      -- function shape; the `semantics` term must therefore be a
      -- curried function value (e.g. `fun x y z => ...` for three params).
      let arrowType ← paramTypes.foldrM
        (fun ty acc => `($ty -> $acc))
        retTy
      let wrapperCmd ← `(command| def $name:ident : $arrowType := $semantics)
      elabCommand wrapperCmd
      -- Key the registry by the wrapper constant, so that a wrapper call in a
      -- contract body lowers to this intrinsic instead of inlining `semantics`.
      let wrapperName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
      Verity.Macro.registerIntrinsic wrapperName decl
      let obligationSummaryName : Ident :=
        ⟨mkIdent (name.getId.appendAfter "_intrinsic_obligations")⟩
      let obligationSummary := String.intercalate "\n" <|
        parsedObligations.toList.map (fun (n, status, msg) => s!"{n}: {status} {msg}")
      let obligationCmd ← `(command| def $obligationSummaryName:ident : String := $(strTermPublic obligationSummary))
      elabCommand obligationCmd
  | _ =>
      throwErrorAt stx
        "unsupported verity_intrinsic declaration; expected one or more parameters, yul, min_fork, semantics, and obligation clauses"

end Verity.Macro
