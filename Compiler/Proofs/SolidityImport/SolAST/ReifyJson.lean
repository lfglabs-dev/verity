import Lean
import Std.Data.HashMap
import Compiler.Keccak.Sponge
import Compiler.SolidityImport.AstIndex
import Compiler.Proofs.SolidityImport.SolAST.Syntax

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.ReifyJson

open Lean
open Compiler.CompilationModel (PackedBits ParamType ErrorDef)
open Compiler.CompilationModel.SolidityImport
  (AstNodeIndex jsonField? jsonStrField? jsonNatField? jsonIntField? astNodeType? astNodeName? astNodeId?)
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus)
open Compiler.Proofs.SolidityImport.SolAST

/-!
# Stage 3 Untrusted `solc 0.8.35 --standard-json` Reifier (`ReifyJson`)

Pure-Lean untrusted parser mapping `solc 0.8.35 --standard-json` output (`sources[*].ast`
and `contracts[*][*].storageLayout`) into `SolContract`:
- Resolves C3 inheritance via `linearizedBaseContracts` (most-derived wins on overrides,
  while preserving `super.*` base implementations and disambiguating internal overloads).
- Recognizes 1-line ERC-7201 storage namespace getters (`assembly { $.slot := CONST }`,
  including OpenZeppelin v5 `Initializable`'s constant helper pattern) as core
  `SolExpr.erc7201Root` nodes rather than `.assumed`.
- Computes exact 256-bit Solidity struct packing (`SolStructLayout`) including sub-word
  bitfields, nested structs, and contract/interface address members.
- Desugars compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`)
  and `++`/`--`/`delete` into core `SolStmt` + `SolExpr` operations.
- Isolates out-of-fragment constructs (`InlineAssembly`, external/library/low-level calls,
  dynamic ABI/bytes/arrays, and loops/`try`) to explicit `AssumedTag`-annotated leaves.
-/

/-! ## 1. String, Numeric, and JSON Parsing Helpers -/

private def jsonBoolField (j : Json) (key : String) (defaultVal : Bool := false) : Bool :=
  match jsonField? j key with
  | some (.bool b) => b
  | _ => defaultVal

private def jsonArrField (j : Json) (key : String) : Array Json :=
  match jsonField? j key with
  | some (.arr xs) => xs
  | _ => #[]

private def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

/-- Parse an unsigned hexadecimal string (without `"0x"` prefix) into `Nat`. -/
def parseHexNat? (s : String) : Option Nat :=
  let chars := (s.toList.filter (· != '_'))
  if chars.isEmpty then none
  else
    chars.foldlM (fun acc c => do
      let d ← hexDigitVal? c
      pure (acc * 16 + d)) 0

/-- Decode a hex-encoded byte string (`"4c54..."`) into raw `ByteArray`. -/
def decodeHexBytes? (s : String) : Option ByteArray :=
  let rec go : List Char → Array UInt8 → Option ByteArray
    | [], acc => some ⟨acc⟩
    | c1 :: c2 :: rest, acc => do
        let d1 ← hexDigitVal? c1
        let d2 ← hexDigitVal? c2
        go rest (acc.push (UInt8.ofNat (d1 * 16 + d2)))
    | [_], _ => none
  go (s.toList.filter (fun c => c != '_' && c != ' ')) #[]

private def subdenominationMultiplier : Option String → Nat
  | some "wei" => 1
  | some "gwei" => 10 ^ 9
  | some "ether" => 10 ^ 18
  | some "seconds" => 1
  | some "minutes" => 60
  | some "hours" => 3600
  | some "days" => 86400
  | some "weeks" => 604800
  | some "years" => 31536000
  | _ => 1

/-- Extract exact integer constant from `solc`'s `t_rational_<num>_by_<den>` typeIdentifier. -/
def parseRationalTypeId? (tid : String) : Option Int := do
  if !tid.startsWith "t_rational_" then none
  else
    let rest := (tid.drop 11).toString
    let (isNeg, body) :=
      if rest.startsWith "minus_" then (true, (rest.drop 6).toString)
      else (false, rest)
    match body.splitOn "_by_" with
    | [numStr, denStr] =>
        let num ← numStr.toNat?
        let den ← denStr.toNat?
        if den == 1 then
          pure (if isNeg then -(Int.ofNat num) else Int.ofNat num)
        else none
    | _ => none

/-- Parse a Solidity numeric literal string (`"42"`, `"0xff"`, `"10_000"`, `"1e18"`, `"2.5e18"`). -/
def parseSolNumberLiteral? (raw : String) (subdenom : Option String := none) : Option Nat :=
  let clean := String.ofList (raw.toList.filter (· != '_'))
  let mult := subdenominationMultiplier subdenom
  if clean.startsWith "0x" || clean.startsWith "0X" then
    (parseHexNat? (clean.drop 2).toString).map (· * mult)
  else
    let lower := clean.toLower
    match lower.splitOn "e" with
    | [mantStr] =>
        mantStr.toNat?.map (· * mult)
    | [mantStr, expStr] => do
        let exp ← expStr.toNat?
        match mantStr.splitOn "." with
        | [wholeStr] =>
            let w ← wholeStr.toNat?
            pure (w * (10 ^ exp) * mult)
        | [wholeStr, fracStr] =>
            let w ← if wholeStr.isEmpty then some 0 else wholeStr.toNat?
            let f ← if fracStr.isEmpty then some 0 else fracStr.toNat?
            let fracLen := fracStr.length
            if exp ≥ fracLen then
              let combined := w * (10 ^ fracLen) + f
              pure (combined * (10 ^ (exp - fracLen)) * mult)
            else none
        | _ => none
    | _ => none

/-- Convert a signed `Int` to its two's-complement 256-bit `Word`. -/
def wordOfInt256 (z : Int) : Word :=
  if z ≥ 0 then
    Word.ofNatModulo z.toNat
  else
    let mag := (-z).toNat % wordModulus
    if mag == 0 then Word.zero else Word.ofNatModulo (wordModulus - mag)

/-! ## 2. Solidity Type Reification (`reifySolcType`) -/

/-- Extract trailing numeric declaration ID from `...$<id>` or `...$<id>_storage...`. -/
def extractDollarDeclId? (tid : String) : Option Nat :=
  let parts := tid.splitOn "$"
  let rec findId : List String → Option Nat
    | [] => none
    | p :: rest =>
        let headDigits := String.ofList (p.toList.takeWhile Char.isDigit)
        if !headDigits.isEmpty then
          match headDigits.toNat? with
          | some n => some n
          | none => findId rest
        else
          findId rest
  findId parts.reverse

/-- Extract user-defined identifier from `t_<kind>$_<Name>_$<id>...`. -/
def extractDollarTypeName? (tid : String) : Option String :=
  match tid.splitOn "$_" with
  | _ :: rest :: _ =>
      match rest.splitOn "_$" with
      | nm :: _ => if nm.isEmpty then none else some nm
      | _ => none
  | _ => none

/-- Reify a `solc 0.8.35` `(typeIdentifier, typeString)` pair into `SolType`. -/
def reifySolcType
    (typeIdentifier typeString : String)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType) := {})
    (structNameMap : Std.HashMap Nat String := {}) : SolType :=
  if typeIdentifier == "t_address" || typeIdentifier == "t_address_payable" then
    .address
  else if typeIdentifier == "t_bool" then
    .bool
  else if typeIdentifier == "t_uint" then
    .uintN 256
  else if typeIdentifier == "t_int" then
    .intN 256
  else if typeIdentifier.startsWith "t_uint" then
    match ((typeIdentifier.drop 6).toString).toNat? with
    | some bits =>
        if 0 < bits && bits ≤ 256 && bits % 8 == 0 then .uintN bits
        else .opaqueDynamic typeString
    | none => .opaqueDynamic typeString
  else if typeIdentifier.startsWith "t_int" then
    match ((typeIdentifier.drop 5).toString).toNat? with
    | some bits =>
        if 0 < bits && bits ≤ 256 && bits % 8 == 0 then .intN bits
        else .opaqueDynamic typeString
    | none => .opaqueDynamic typeString
  else if typeIdentifier.startsWith "t_bytes" then
    match ((typeIdentifier.drop 7).toString).toNat? with
    | some n =>
        if 1 ≤ n && n ≤ 32 then .bytesN n
        else .opaqueDynamic typeString
    | none => .opaqueDynamic typeString
  else if typeIdentifier.startsWith "t_enum$" then
    let maxVal :=
      match extractDollarDeclId? typeIdentifier with
      | some eid => enumMaxMap[eid]?.getD 0
      | none => 0
    .enumTy maxVal
  else if typeIdentifier.startsWith "t_userDefinedValueType$" then
    let fallbackName := (extractDollarTypeName? typeIdentifier).getD typeString
    match extractDollarDeclId? typeIdentifier with
    | some uid =>
        match udvtMap[uid]? with
        | some (nm, uTy) => .udvt nm uTy
        | none => .udvt fallbackName (.uintN 256)
    | none => .udvt fallbackName (.uintN 256)
  else if typeIdentifier.startsWith "t_struct$" &&
      (typeIdentifier.endsWith "_storage_ptr" || typeIdentifier.endsWith "_storage") then
    let sName :=
      match extractDollarDeclId? typeIdentifier with
      | some sid => structNameMap[sid]?.getD ((extractDollarTypeName? typeIdentifier).getD typeString)
      | none => (extractDollarTypeName? typeIdentifier).getD typeString
    .storagePtr sName
  else if typeIdentifier.startsWith "t_rational_minus_" then
    .intN 256
  else if typeIdentifier.startsWith "t_rational_" then
    .uintN 256
  else
    .opaqueDynamic typeString

/-- Reify `typeDescriptions` of an AST node into `SolType`. -/
def reifyNodeType
    (node : Json)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType))
    (structNameMap : Std.HashMap Nat String) : SolType :=
  match jsonField? node "typeDescriptions" with
  | some td =>
      let tid := (jsonStrField? td "typeIdentifier").getD ""
      let tstr := (jsonStrField? td "typeString").getD ""
      reifySolcType tid tstr enumMaxMap udvtMap structNameMap
  | none => .opaqueDynamic ""

private def nodeTypeId (node : Json) : String :=
  match jsonField? node "typeDescriptions" with
  | some td => (jsonStrField? td "typeIdentifier").getD ""
  | none => ""

private def nodeTypeString (node : Json) : String :=
  match jsonField? node "typeDescriptions" with
  | some td => (jsonStrField? td "typeString").getD ""
  | none => ""

/-- Map `SolType` (plus raw `typeIdentifier` for contract/interface ABI erasure) to `ParamType`. -/
def solTypeToParamType (tid : String) : SolType → ParamType
  | .uintN 256 => .uint256
  | .uintN 8 => .uint8
  | .uintN 16 => .uint16
  | .uintN bits => .uintN bits
  | .intN 256 => .int256
  | .intN bits => .intN bits
  | .address => .address
  | .bool => .bool
  | .bytesN 32 => .bytes32
  | .bytesN n => .bytesN n
  | .enumTy _ => .uint8
  | .udvt _ u => solTypeToParamType "" u
  | .storagePtr _ => .uint256
  | .opaqueDynamic s =>
      if tid.startsWith "t_contract$" || tid.startsWith "t_super$" then .address
      else if s.startsWith "string" then .string
      else .bytes

/-! ## 3. Exact Solidity 0.8.35 Struct Storage Packing -/

/-- Compute `(SolStructLayout, wordSpan)` for a `StructDefinition` AST node, recursively
    resolving nested storage structs with explicit fuel. -/
def computeStructLayoutAux
    (fuel : Nat)
    (astIdx : AstNodeIndex)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType))
    (structNameMap : Std.HashMap Nat String)
    (structNode : Json) : SolStructLayout × Nat :=
  let sName :=
    match astNodeId? structNode >>= (structNameMap[·]?) with
    | some key => key
    | none => (astNodeName? structNode).getD "Struct"
  match fuel with
  | 0 => ({ structName := sName, members := [] }, 1)
  | fuel' + 1 =>
      let membersJson := jsonArrField structNode "members"
      let (revMembers, endWord, endBit) :=
        membersJson.foldl (init := ([], 0, 0)) fun (acc, curWord, curBit) mNode =>
          let mName := (astNodeName? mNode).getD ""
          let tid := nodeTypeId mNode
          let mTy := reifyNodeType mNode enumMaxMap udvtMap structNameMap
          if tid.startsWith "t_struct$" then
            let wordStart := if curBit > 0 then curWord + 1 else curWord
            let subSpan :=
              match extractDollarDeclId? tid >>= astIdx.findStructDef? with
              | some subStruct =>
                  (computeStructLayoutAux fuel' astIdx enumMaxMap udvtMap structNameMap subStruct).2
              | none => 1
            let subName :=
              match extractDollarDeclId? tid with
              | some sid => structNameMap[sid]?.getD ((extractDollarTypeName? tid).getD mName)
              | none => (extractDollarTypeName? tid).getD mName
            let entry : SolMemberLayout :=
              { memberName := mName
                ty := .storagePtr subName
                wordOffset := wordStart
                packed := none }
            (entry :: acc, wordStart + max 1 subSpan, 0)
          else if tid.startsWith "t_mapping$" || tid.startsWith "t_array$" ||
              tid == "t_bytes_storage_ptr" || tid == "t_string_storage_ptr" then
            let wordStart := if curBit > 0 then curWord + 1 else curWord
            let entry : SolMemberLayout :=
              { memberName := mName
                ty := mTy
                wordOffset := wordStart
                packed := none }
            (entry :: acc, wordStart + 1, 0)
          else
            let effTy : SolType :=
              if tid.startsWith "t_contract$" then .address else mTy
            let width := if tid.startsWith "t_contract$" then 160 else effTy.bitWidth
            if width ≥ 256 || width == 0 then
              let wordStart := if curBit > 0 then curWord + 1 else curWord
              let entry : SolMemberLayout :=
                { memberName := mName
                  ty := effTy
                  wordOffset := wordStart
                  packed := none }
              (entry :: acc, wordStart + 1, 0)
            else if curBit + width > 256 then
              let wordStart := curWord + 1
              let nextWord := if width == 256 then wordStart + 1 else wordStart
              let nextBit := if width == 256 then 0 else width
              let entry : SolMemberLayout :=
                { memberName := mName
                  ty := effTy
                  wordOffset := wordStart
                  packed := some { offset := 0, width := width } }
              (entry :: acc, nextWord, nextBit)
            else
              let packedBits : PackedBits := { offset := curBit, width := width }
              let newBit := curBit + width
              let (nextWord, nextBit) :=
                if newBit == 256 then (curWord + 1, 0) else (curWord, newBit)
              let entry : SolMemberLayout :=
                { memberName := mName
                  ty := effTy
                  wordOffset := curWord
                  packed := some packedBits }
              (entry :: acc, nextWord, nextBit)
      let totalWords := max 1 (if endBit > 0 then endWord + 1 else endWord)
      ({ structName := sName, members := revMembers.reverse }, totalWords)

/-! ## 4. Compile-Time Constant & ERC-7201 Getter Resolution -/

/-- Parse a `Literal` AST node into `Option Word` when its value is a single-word constant. -/
def evalLiteralWord? (litNode : Json) (targetTy : SolType) : Option Word :=
  let kind := (jsonStrField? litNode "kind").getD ""
  let tid := nodeTypeId litNode
  let subdenom := jsonStrField? litNode "subdenomination"
  if kind == "bool" then
    match jsonStrField? litNode "value" with
    | some "true" => some (Word.ofNatModulo 1)
    | some "false" => some Word.zero
    | _ => none
  else if kind == "number" then
    match parseRationalTypeId? tid with
    | some z => some (targetTy.clean (wordOfInt256 z))
    | none =>
        match jsonStrField? litNode "value" >>= (parseSolNumberLiteral? · subdenom) with
        | some n => some (targetTy.clean (Word.ofNatModulo n))
        | none => none
  else if kind == "string" || kind == "hexString" then
    match targetTy.base with
    | .bytesN n =>
        match jsonStrField? litNode "hexValue" >>= decodeHexBytes? with
        | some ba =>
            if ba.size ≤ 32 then
              let padBytes := 32 - ba.size
              let rawNat := KeccakEngine.byteArrayToNatBE ba * (2 ^ (8 * padBytes))
              some ((SolType.bytesN n).clean (Word.ofNatModulo rawNat))
            else none
        | none => none
    | _ => none
  else
    none

/-- Evaluate `type(T).max` / `type(T).min` bounds for integer types. -/
def evalTypeMinMax? (innerTid memberName : String) : Option (Word × SolType) :=
  if innerTid.startsWith "t_uint" then
    let bits? :=
      if innerTid == "t_uint" then some 256
      else ((innerTid.drop 6).toString).toNat?
    match bits?, memberName with
    | some bits, "max" =>
        if 0 < bits && bits ≤ 256 then
          some (Word.ofNatModulo (2 ^ bits - 1), .uintN bits)
        else none
    | some bits, "min" =>
        if 0 < bits && bits ≤ 256 then
          some (Word.zero, .uintN bits)
        else none
    | _, _ => none
  else if innerTid.startsWith "t_int" then
    let bits? :=
      if innerTid == "t_int" then some 256
      else ((innerTid.drop 5).toString).toNat?
    match bits?, memberName with
    | some bits, "max" =>
        if 0 < bits && bits ≤ 256 then
          some (Word.ofNatModulo (2 ^ (bits - 1) - 1), .intN bits)
        else none
    | some bits, "min" =>
        if 0 < bits && bits ≤ 256 then
          some (Word.ofNatModulo (wordModulus - 2 ^ (bits - 1)), .intN bits)
        else none
    | _, _ => none
  else none

/-- Fuel-bounded compile-time constant expression evaluator for `constant` state/free variables
    (handles literals, `keccak256("...")`, casts, UDVT `.wrap`/`.unwrap`, `type(T).max/min`,
    and constant arithmetic/shifts). -/
def evalConstExpr?
    (fuel : Nat)
    (astIdx : AstNodeIndex)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType))
    (structNameMap : Std.HashMap Nat String)
    (enumMemberMap : Std.HashMap (Nat × String) (Word × SolType))
    (expr : Json) : Option Word :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let tid := nodeTypeId expr
      let ty := reifyNodeType expr enumMaxMap udvtMap structNameMap
      match parseRationalTypeId? tid with
      | some z => some (ty.clean (wordOfInt256 z))
      | none =>
          match astNodeType? expr with
          | some "Literal" => evalLiteralWord? expr ty
          | some "TupleExpression" =>
              let comps := jsonArrField expr "components"
              if comps.size == 1 then
                evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap comps[0]!
              else none
          | some "Identifier" =>
              match astIdx.resolveReferencedDeclaration? expr with
              | some decl =>
                  match jsonField? decl "value" with
                  | some valJson =>
                      evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap valJson
                  | none => none
              | none => none
          | some "MemberAccess" =>
              let sub := (jsonField? expr "expression").getD Json.null
              let subTid := nodeTypeId sub
              let mName := (jsonStrField? expr "memberName").getD ""
              if subTid.startsWith "t_magic_meta_type_" then
                let innerTid := (subTid.drop 18).toString
                (evalTypeMinMax? innerTid mName).map (·.1)
              else if subTid.startsWith "t_type$_t_enum$" then
                match extractDollarDeclId? subTid with
                | some eid => (enumMemberMap[(eid, mName)]?).map (·.1)
                | none => none
              else
                match astIdx.resolveReferencedDeclaration? expr with
                | some decl =>
                    match jsonField? decl "value" with
                    | some valJson =>
                        evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap valJson
                    | none => none
                | none => none
          | some "UnaryOperation" =>
              let op := (jsonStrField? expr "operator").getD ""
              let sub := (jsonField? expr "subExpression").getD Json.null
              match evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap sub with
              | some w =>
                  if op == "-" then some (ty.clean (Word.zero.sub w))
                  else if op == "~" then some (ty.clean w.bitNot)
                  else if op == "!" then some (if w.val == 0 then Word.ofNatModulo 1 else Word.zero)
                  else none
              | none => none
          | some "BinaryOperation" =>
              let op := (jsonStrField? expr "operator").getD ""
              let lhs := (jsonField? expr "leftExpression").getD Json.null
              let rhs := (jsonField? expr "rightExpression").getD Json.null
              match evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap lhs,
                    evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap rhs with
              | some a, some b =>
                  if op == "+" then some (ty.clean (a.add b))
                  else if op == "-" then some (ty.clean (a.sub b))
                  else if op == "*" then some (ty.clean (a.mul b))
                  else if op == "/" && b.val != 0 then some (ty.clean (a.udiv b))
                  else if op == "%" && b.val != 0 then some (ty.clean (a.umod b))
                  else if op == "**" then some (ty.clean (a.pow b))
                  else if op == "&" then some (ty.clean (a.bitAnd b))
                  else if op == "|" then some (ty.clean (a.bitOr b))
                  else if op == "^" then some (ty.clean (a.bitXor b))
                  else if op == "<<" then some (ty.clean (a.shiftLeft b))
                  else if op == ">>" then some (ty.clean (a.shiftRight b))
                  else none
              | _, _ => none
          | some "FunctionCall" =>
              let kind := (jsonStrField? expr "kind").getD ""
              let args := jsonArrField expr "arguments"
              let callee := (jsonField? expr "expression").getD Json.null
              if kind == "typeConversion" && args.size == 1 then
                let arg := args[0]!
                let fromTy := reifyNodeType arg enumMaxMap udvtMap structNameMap
                match evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap arg with
                | some w =>
                    match fromTy.base, ty.base with
                    | .bytesN n, .uintN _ | .bytesN n, .address =>
                        some (ty.clean (w.shiftRight (Word.ofNatModulo (8 * (32 - n)))))
                    | .uintN _, .bytesN n | .address, .bytesN n =>
                        some (ty.clean (w.shiftLeft (Word.ofNatModulo (8 * (32 - n)))))
                    | _, _ => some (ty.clean w)
                | none => none
              else if args.size == 1 && (astNodeName? callee) == some "keccak256" then
                let arg := args[0]!
                if astNodeType? arg == some "Literal" then
                  match jsonStrField? arg "hexValue" >>= decodeHexBytes? with
                  | some ba =>
                      let digest := KeccakEngine.keccak256 ba
                      some (Word.ofNatModulo (KeccakEngine.byteArrayToNatBE digest))
                  | none => none
                else none
              else if args.size == 1 && astNodeType? callee == some "MemberAccess" then
                let mName := (jsonStrField? callee "memberName").getD ""
                if mName == "wrap" || mName == "unwrap" then
                  match evalConstExpr? fuel' astIdx enumMaxMap udvtMap structNameMap enumMemberMap args[0]! with
                  | some w => some (ty.clean w)
                  | none => none
                else none
              else none
          | _ => none

/-- Resolve a Yul expression inside an `InlineAssembly` node to a constant `Word` if it is a
    hex/decimal `YulLiteral` or a `YulIdentifier` referencing a constant declaration (or a
    local initialized to a constant). -/
def resolveYulSlotConst?
    (iaNode : Json)
    (yulVal : Json)
    (constMap : Std.HashMap Nat Word)
    (localConstMap : Std.HashMap String Word := {}) : Option Word :=
  match astNodeType? yulVal with
  | some "YulLiteral" =>
      let valStr := (jsonStrField? yulVal "value").getD ""
      (parseSolNumberLiteral? valStr).map Word.ofNatModulo
  | some "YulIdentifier" =>
      let yName := (jsonStrField? yulVal "name").getD ""
      match localConstMap[yName]? with
      | some w => some w
      | none =>
          let extRefs := jsonArrField iaNode "externalReferences"
          let matchedDecl? := extRefs.findSome? fun ref =>
            if jsonBoolField ref "isSlot" false then none
            else
              match jsonNatField? ref "declaration" with
              | some did => constMap[did]?
              | none => none
          matchedDecl?
  | _ => none

/-- Match an `InlineAssembly` node of the form `assembly { <var>.slot := <const> }`,
    returning `(varName, slotConst)`. -/
def matchErc7201InlineAssembly?
    (iaNode : Json)
    (constMap : Std.HashMap Nat Word)
    (localConstMap : Std.HashMap String Word := {}) : Option (String × Word) := do
  let yulAst ← jsonField? iaNode "AST"
  guard (astNodeType? yulAst == some "YulBlock")
  let yStmts := jsonArrField yulAst "statements"
  guard (yStmts.size == 1)
  let asgn := yStmts[0]!
  guard (astNodeType? asgn == some "YulAssignment")
  let vars := jsonArrField asgn "variableNames"
  guard (vars.size == 1)
  let lhsName ← jsonStrField? vars[0]! "name"
  guard (lhsName.endsWith ".slot")
  let varName := (lhsName.dropEnd 5).toString
  guard (!varName.isEmpty)
  let rhs ← jsonField? asgn "value"
  let slotWord ← resolveYulSlotConst? iaNode rhs constMap localConstMap
  pure (varName, slotWord)

/-- Check if a 0-arg `pure`/`view` function body simply returns a known constant `Word`
    (e.g. OpenZeppelin `Initializable._initializableStorageSlot()`). -/
def matchZeroArgConstGetter?
    (fnNode : Json)
    (astIdx : AstNodeIndex)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType))
    (structNameMap : Std.HashMap Nat String)
    (enumMemberMap : Std.HashMap (Nat × String) (Word × SolType))
    (constMap : Std.HashMap Nat Word) : Option Word := do
  let params := jsonArrField ((jsonField? fnNode "parameters").getD Json.null) "parameters"
  guard (params.size == 0)
  let body ← jsonField? fnNode "body"
  guard (astNodeType? body == some "Block")
  let stmts := jsonArrField body "statements"
  guard (stmts.size == 1)
  let retStmt := stmts[0]!
  guard (astNodeType? retStmt == some "Return")
  let retExpr ← jsonField? retStmt "expression"
  match astIdx.resolveReferencedDeclaration? retExpr >>= astNodeId? with
  | some did =>
      match constMap[did]? with
      | some w => some w
      | none => evalConstExpr? 16 astIdx enumMaxMap udvtMap structNameMap enumMemberMap retExpr
  | none => evalConstExpr? 16 astIdx enumMaxMap udvtMap structNameMap enumMemberMap retExpr

/-- Check if `fnNode` is an ERC-7201 storage namespace getter returning `(Struct storage $)`,
    supporting both 1-line `assembly { $.slot := CONST }` and OpenZeppelin's 2-line
    `bytes32 slot = _initializableStorageSlot(); assembly { $.slot := slot }`. -/
def matchErc7201GetterFn?
    (fnNode : Json)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType))
    (structNameMap : Std.HashMap Nat String)
    (constMap : Std.HashMap Nat Word)
    (constFnMap : Std.HashMap Nat Word) : Option (Word × String) := do
  let params := jsonArrField ((jsonField? fnNode "parameters").getD Json.null) "parameters"
  guard (params.size == 0)
  let retParams := jsonArrField ((jsonField? fnNode "returnParameters").getD Json.null) "parameters"
  guard (retParams.size == 1)
  let retParam := retParams[0]!
  let retName := (astNodeName? retParam).getD ""
  let retTy := reifyNodeType retParam enumMaxMap udvtMap structNameMap
  let structName ← match retTy with
    | .storagePtr sn => some sn
    | _ => none
  let body ← jsonField? fnNode "body"
  guard (astNodeType? body == some "Block")
  let stmts := jsonArrField body "statements"
  if stmts.size == 1 && astNodeType? stmts[0]! == some "InlineAssembly" then
    let (vName, slotWord) ← matchErc7201InlineAssembly? stmts[0]! constMap
    guard (vName == retName)
    pure (slotWord, structName)
  else if stmts.size == 2 &&
      astNodeType? stmts[0]! == some "VariableDeclarationStatement" &&
      astNodeType? stmts[1]! == some "InlineAssembly" then
    let decls := jsonArrField stmts[0]! "declarations"
    guard (decls.size == 1)
    let localName ← astNodeName? decls[0]!
    let initExpr ← jsonField? stmts[0]! "initialValue"
    let slotVal ←
      if astNodeType? initExpr == some "FunctionCall" then
        let callee := (jsonField? initExpr "expression").getD Json.null
        match jsonIntField? callee "referencedDeclaration" with
        | some i => if i ≥ 0 then constFnMap[i.toNat]? else none
        | none => none
      else if astNodeType? initExpr == some "Identifier" then
        match jsonIntField? initExpr "referencedDeclaration" with
        | some i => if i ≥ 0 then constMap[i.toNat]? else none
        | none => none
      else none
    let localConsts : Std.HashMap String Word := ({} : Std.HashMap String Word).insert localName slotVal
    let (vName, slotWord) ← matchErc7201InlineAssembly? stmts[1]! constMap localConsts
    guard (vName == retName)
    pure (slotWord, structName)
  else
    none

/-! ## 5. Reification Context & Storage L-Value / R-Value Lowering -/

structure TopStateVarInfo where
  slot : Word
  packed : Option PackedBits
  ty : SolType

structure ReifyCtx where
  astIdx : AstNodeIndex
  enumMaxMap : Std.HashMap Nat Nat
  udvtMap : Std.HashMap Nat (String × SolType)
  structNameMap : Std.HashMap Nat String
  structLayouts : Std.HashMap String SolStructLayout
  enumMemberMap : Std.HashMap (Nat × String) (Word × SolType)
  constMap : Std.HashMap Nat Word
  immutableSet : Std.HashMap Nat (String × SolType)
  stateVarMap : Std.HashMap Nat TopStateVarInfo
  erc7201GetterMap : Std.HashMap Nat (Word × String)
  constFnMap : Std.HashMap Nat Word
  internalFnMap : Std.HashMap Nat (String × List SolType)
  selectorMap : Std.HashMap Nat Nat
  /-- The expression being reified is a whole right-hand side, return value or initializer:
      a one-word `view` interface call there becomes a `SolStmt.extCall` statement. -/
  hoistExtCall : Bool := false

structure ScopeState where
  localTypes : Std.HashMap String SolType := {}
  localConsts : Std.HashMap String Word := {}
  nextTmpIdx : Nat := 0

private def ScopeState.bindLocal (sc : ScopeState) (name : String) (ty : SolType)
    (constVal? : Option Word := none) : ScopeState :=
  let lt := if name.isEmpty then sc.localTypes else sc.localTypes.insert name ty
  let lc :=
    match constVal? with
    | some w => if name.isEmpty then sc.localConsts else sc.localConsts.insert name w
    | none => sc.localConsts.erase name
  { sc with localTypes := lt, localConsts := lc }

private def ScopeState.freshTmp (sc : ScopeState) (hint : String) : String × ScopeState :=
  let nm := s!"__reify_{hint}_{sc.nextTmpIdx}"
  (nm, { sc with nextTmpIdx := sc.nextTmpIdx + 1 })

private def mkAssumedTag (cat : AssumedCategory) (label : String) (node : Json) : AssumedTag :=
  let nid := (astNodeId? node).getD 0
  let catPrefix :=
    match cat with
    | .inlineAssembly => "asm"
    | .externalCall => "extcall"
    | .dynamicAbi => "dynabi"
    | .loop => "loop"
    | .unresolvedInternalCall => "intcall"
  let cleanLabel :=
    String.ofList (label.toList.filter (fun c => c.isAlphanum || c == '_'))
  let idStr :=
    if cleanLabel.isEmpty then s!"{catPrefix}_{nid}"
    else s!"{catPrefix}_{cleanLabel}_{nid}"
  { id := idStr, category := cat, solcNodeId := nid, status := .assumed }

private def stripTupleParens (e : Json) : Json :=
  if astNodeType? e == some "TupleExpression" && !(jsonBoolField e "isInlineArray" false) then
    let comps := jsonArrField e "components"
    if comps.size == 1 && !comps[0]!.isNull then
      comps[0]!
    else e
  else e

/-- True iff `tid` / `ty` denotes a single-word storage scalar (rather than a mapping, struct,
    or dynamic array/bytes/string slot container) that requires `sload`/`sstore` at the leaf. -/
private def isStorageLeafValue (tid : String) (ty : SolType) : Bool :=
  if tid.startsWith "t_mapping$" || tid.startsWith "t_struct$" || tid.startsWith "t_array$" ||
      tid == "t_bytes_storage_ptr" || tid == "t_string_storage_ptr" ||
      tid == "t_bytes_storage" || tid == "t_string_storage" then
    false
  else if tid.startsWith "t_contract$" then
    true
  else
    ty.isValueCore

private def effectiveLeafType (tid : String) (ty : SolType) : SolType :=
  if tid.startsWith "t_contract$" then .address else ty

/-- Extract `(keyTy, valTy)` from a `t_mapping$_<K>_$_<V>_$` `typeIdentifier` if possible. -/
private def mappingKeyValTypes (ctx : ReifyCtx) (mapNode idxNode resNode : Json) : SolType × SolType :=
  let keyTid := nodeTypeId idxNode
  let rawKeyTy := reifyNodeType idxNode ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
  let keyTy := if keyTid.startsWith "t_contract$" then .address else rawKeyTy
  let resTid := nodeTypeId resNode
  let rawValTy := reifyNodeType resNode ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
  let valTy :=
    if resTid.startsWith "t_contract$" then .address
    else if resTid.startsWith "t_struct$" then
      let sn :=
        match extractDollarDeclId? resTid with
        | some sid => ctx.structNameMap[sid]?.getD ((extractDollarTypeName? resTid).getD "Struct")
        | none => (extractDollarTypeName? resTid).getD "Struct"
      .storagePtr sn
    else rawValTy
  let _ := mapNode
  (keyTy, valTy)

private def mapCompoundAssignOp? : String → Option SolBinOp
  | "+=" => some .add
  | "-=" => some .sub
  | "*=" => some .mul
  | "/=" => some .div
  | "%=" => some .mod
  | "|=" => some .bitOr
  | "&=" => some .bitAnd
  | "^=" => some .bitXor
  | "<<=" => some .shl
  | ">>=" => some .shr
  | _ => none

private def mapBinaryOp? : String → Option SolBinOp
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "%" => some .mod
  | "**" => some .exp
  | "&" => some .bitAnd
  | "|" => some .bitOr
  | "^" => some .bitXor
  | "<<" => some .shl
  | ">>" => some .shr
  | "==" => some .eq
  | "!=" => some .neq
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | "&&" => some .logAnd
  | "||" => some .logOr
  | _ => none

/-- Determine common operand `SolType` for a `BinaryOperation` (`commonType` in solc AST,
    treating contract/interface equality operands as `.address`). -/
private def resolveBinOpCommonType (ctx : ReifyCtx) (expr lhs rhs : Json) : SolType :=
  let fromCommon? : Option SolType :=
    match jsonField? expr "commonType" with
    | some ct =>
        let tid := (jsonStrField? ct "typeIdentifier").getD ""
        let tstr := (jsonStrField? ct "typeString").getD ""
        if tid.isEmpty then none
        else if tid.startsWith "t_contract$" then some .address
        else some (reifySolcType tid tstr ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
    | none => none
  match fromCommon? with
  | some ty => ty
  | none =>
      let lTid := nodeTypeId lhs
      if lTid.startsWith "t_contract$" then .address
      else
        let lTy := reifyNodeType lhs ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
        if lTy.isValueCore then lTy
        else reifyNodeType rhs ctx.enumMaxMap ctx.udvtMap ctx.structNameMap

/-- True iff `SolExpr` is guaranteed side-effect-free so duplicating it in `x op= y` is exact. -/
private def solExprIsPure : SolExpr → Bool
  | .lit _ _ | .var _ _ | .immutable _ _ | .env _
  | .erc7201Root _ _ | .topSlot _ _ => true
  | .mapIndex b k _ _ => solExprIsPure b && solExprIsPure k
  | .structFieldSlot b _ _ => solExprIsPure b
  | .storageRead s _ _ => solExprIsPure s
  | _ => false

/-- Slot expressions that read no state (constant roots and their fields). -/
private def solExprIsConstSlot : SolExpr → Bool
  | .lit _ _ | .erc7201Root _ _ | .topSlot _ _ => true
  | .structFieldSlot b _ _ => solExprIsConstSlot b
  | _ => false

/-! ## 6. Mutual Expression, L-Value, and Statement Reifiers -/

/-- Storage or local L-value location for assignments, compound assignments, `++`/`--`, `delete`. -/
inductive LValTarget where
  | localVar (name : String) (ty : SolType)
  | storageLoc (slotExpr : SolExpr) (packed : Option PackedBits) (ty : SolType)

mutual

/-- Try resolving an AST node as a storage slot path `(slotExpr, packed?, ty, isLeafScalar)`. -/
def tryReifyStorageRef (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (rawNode : Json) : Option (List SolStmt × ScopeState × SolExpr × Option PackedBits × SolType × Bool) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let node := stripTupleParens rawNode
      let tid := nodeTypeId node
      match astNodeType? node with
      | some "Identifier" =>
          let nm := (astNodeName? node).getD ""
          match jsonIntField? node "referencedDeclaration" with
          | some i =>
              if i ≥ 0 then
                match ctx.stateVarMap[i.toNat]? with
                | some sv =>
                    let leaf := isStorageLeafValue tid sv.ty
                    some ([], sc, .topSlot sv.slot sv.ty, sv.packed, sv.ty, leaf)
                | none =>
                    match sc.localTypes[nm]? with
                    | some (.storagePtr sName) =>
                        some ([], sc, .var nm (.storagePtr sName), none, .storagePtr sName, false)
                    | _ => none
              else none
          | none => none
      | some "FunctionCall" =>
          let callee := stripTupleParens ((jsonField? node "expression").getD Json.null)
          let args := jsonArrField node "arguments"
          if args.size == 0 then
            match jsonIntField? callee "referencedDeclaration" with
            | some i =>
                if i ≥ 0 then
                  match ctx.erc7201GetterMap[i.toNat]? with
                  | some (slotWord, sName) =>
                      some ([], sc, .erc7201Root slotWord sName, none, .storagePtr sName, false)
                  | none => none
                else none
            | none => none
          else none
      | some "MemberAccess" =>
          let baseNode := (jsonField? node "expression").getD Json.null
          let mName := (jsonStrField? node "memberName").getD ""
          match tryReifyStorageRef fuel' ctx sc inUnchecked baseNode with
          | some (pre, sc1, baseSlot, _, baseTy, _) =>
              match baseTy with
              | .storagePtr sName =>
                  match ctx.structLayouts[sName]? >>= (·.findMember? mName) with
                  | some mLayout =>
                      let slotE := SolExpr.structFieldSlot baseSlot mLayout.wordOffset mLayout.ty
                      let leaf := isStorageLeafValue tid mLayout.ty
                      some (pre, sc1, slotE, mLayout.packed, mLayout.ty, leaf)
                  | none => none
              | _ => none
          | none => none
      | some "IndexAccess" =>
          let baseNode := (jsonField? node "baseExpression").getD Json.null
          let baseTid := nodeTypeId baseNode
          if baseTid.startsWith "t_mapping$" then
            match jsonField? node "indexExpression" with
            | some idxNode =>
                match tryReifyStorageRef fuel' ctx sc inUnchecked baseNode with
                | some (preB, sc1, baseSlot, _, _, _) =>
                    let (preK, sc2, keyExpr) := reifyExpr fuel' ctx sc1 inUnchecked idxNode
                    let (keyTy, valTy) := mappingKeyValTypes ctx baseNode idxNode node
                    let slotE := SolExpr.mapIndex baseSlot keyExpr keyTy valTy
                    let leaf := isStorageLeafValue tid valTy
                    some (preB ++ preK, sc2, slotE, none, valTy, leaf)
                | none => none
            | none => none
          else none
      | _ => none

/-- Resolve an assignable L-value (`Identifier`, `MemberAccess`, `IndexAccess`). -/
def reifyLVal (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (rawLhs : Json) : Option (List SolStmt × ScopeState × LValTarget) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      let lhs := stripTupleParens rawLhs
      match tryReifyStorageRef fuel' ctx sc inUnchecked lhs with
      | some (pre, sc1, slotE, packed, ty, true) =>
          some (pre, sc1, .storageLoc slotE packed ty)
      | some (pre, sc1, slotE, none, .storagePtr sName, false) =>
          match astNodeType? lhs with
          | some "Identifier" =>
              let nm := (astNodeName? lhs).getD ""
              let _ := slotE
              some (pre, sc1, .localVar nm (.storagePtr sName))
          | _ => none
      | _ =>
          match astNodeType? lhs with
          | some "Identifier" =>
              let nm := (astNodeName? lhs).getD ""
              let tid := nodeTypeId lhs
              let rawTy := reifyNodeType lhs ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
              let ty := sc.localTypes[nm]?.getD (effectiveLeafType tid rawTy)
              if !nm.isEmpty then some ([], sc, .localVar nm ty) else none
          | _ => none

/-- Reify a list of argument expressions left-to-right, accumulating hoisted statement preludes. -/
def reifyExprList (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (nodes : List Json) : List SolStmt × ScopeState × List SolExpr :=
  match fuel, nodes with
  | 0, _ => ([], sc, [])
  | _, [] => ([], sc, [])
  | fuel' + 1, n :: rest =>
      let (pre1, sc1, e1) := reifyExpr fuel' ctx sc inUnchecked n
      let (pre2, sc2, es) := reifyExprList fuel' ctx sc1 inUnchecked rest
      (pre1 ++ pre2, sc2, e1 :: es)

/-- Reify a single Solidity expression into `(hoistedPreStmts, updatedScope, SolExpr)`. -/
def reifyExpr (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (rawExpr : Json) : List SolStmt × ScopeState × SolExpr :=
  let expr := stripTupleParens rawExpr
  let tid := nodeTypeId expr
  let rawTy := reifyNodeType expr ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
  let effTy := effectiveLeafType tid rawTy
  match fuel with
  | 0 =>
      let tag := mkAssumedTag .dynamicAbi "fuel_exhausted" expr
      ([], sc, .assumedExpr tag [] [effTy])
  | fuel' + 1 =>
      match tryReifyStorageRef fuel' ctx sc inUnchecked expr with
      | some (pre, sc1, slotE, packed, sTy, isLeaf) =>
          if isLeaf then
            (pre, sc1, .storageRead slotE packed sTy)
          else if match sTy with | .storagePtr _ => true | _ => false then
            (pre, sc1, slotE)
          else if tid.startsWith "t_mapping$" then
            (pre, sc1, slotE)
          else
            let tag := mkAssumedTag .dynamicAbi "storage_dyn" expr
            (pre, sc1, .assumedExpr tag [slotE] [effTy])
      | none =>
          match astNodeType? expr with
          | some "Literal" =>
              match evalLiteralWord? expr effTy with
              | some w => ([], sc, .lit w effTy)
              | none =>
                  let tag := mkAssumedTag .dynamicAbi "literal" expr
                  ([], sc, .assumedExpr tag [] [effTy])

          | some "Identifier" =>
              let nm := (astNodeName? expr).getD ""
              if nm == "this" then
                ([], sc, .env .thisAddress)
              else
                match jsonIntField? expr "referencedDeclaration" with
                | some i =>
                    if i ≥ 0 then
                      let did := i.toNat
                      match ctx.constMap[did]? with
                      | some w => ([], sc, .lit (effTy.clean w) effTy)
                      | none =>
                          match ctx.immutableSet[did]? with
                          | some (immName, immTy) => ([], sc, .immutable immName immTy)
                          | none =>
                              if tid.startsWith "t_string_" || tid.startsWith "t_bytes_memory" ||
                                  tid.startsWith "t_bytes_calldata" || tid.startsWith "t_array$" then
                                let tag := mkAssumedTag .dynamicAbi nm expr
                                ([], sc, .assumedExpr tag [] [effTy])
                              else
                                let lTy := sc.localTypes[nm]?.getD effTy
                                ([], sc, .var nm lTy)
                    else
                      let lTy := sc.localTypes[nm]?.getD effTy
                      ([], sc, .var nm lTy)
                | none =>
                    let lTy := sc.localTypes[nm]?.getD effTy
                    ([], sc, .var nm lTy)

          | some "MemberAccess" =>
              let sub := stripTupleParens ((jsonField? expr "expression").getD Json.null)
              let subTid := nodeTypeId sub
              let mName := (jsonStrField? expr "memberName").getD ""
              if subTid == "t_magic_message" && mName == "sender" then
                ([], sc, .env .msgSender)
              else if subTid == "t_magic_message" && mName == "value" then
                ([], sc, .env .msgValue)
              else if subTid == "t_magic_message" && mName == "sig" then
                let tag := mkAssumedTag .dynamicAbi "msg_sig" expr
                ([], sc, .assumedExpr tag [] [.bytesN 4])
              else if subTid == "t_magic_transaction" && mName == "origin" then
                ([], sc, .env .txOrigin)
              else if subTid == "t_magic_transaction" && mName == "gasprice" then
                ([], sc, .env .gasPrice)
              else if subTid == "t_magic_block" && mName == "timestamp" then
                ([], sc, .env .blockTimestamp)
              else if subTid == "t_magic_block" && mName == "number" then
                ([], sc, .env .blockNumber)
              else if subTid == "t_magic_block" && mName == "chainid" then
                ([], sc, .env .chainId)
              else if subTid == "t_magic_block" && mName == "basefee" then
                ([], sc, .env .baseFee)
              else if (subTid == "t_address" || subTid == "t_address_payable") &&
                  mName == "balance" && astNodeName? sub == some "this" then
                ([], sc, .env .selfBalance)
              else if subTid.startsWith "t_magic_meta_type_" then
                let innerTid := (subTid.drop 18).toString
                match evalTypeMinMax? innerTid mName with
                | some (w, boundTy) => ([], sc, .lit w boundTy)
                | none =>
                    let tag := mkAssumedTag .dynamicAbi s!"type_{mName}" expr
                    ([], sc, .assumedExpr tag [] [effTy])
              else if subTid.startsWith "t_type$_t_enum$" then
                match extractDollarDeclId? subTid >>= fun eid => ctx.enumMemberMap[(eid, mName)]? with
                | some (w, enumTy) => ([], sc, .lit w enumTy)
                | none => ([], sc, .lit Word.zero effTy)
              else if mName == "selector" then
                match jsonIntField? sub "referencedDeclaration" with
                | some i =>
                    if i ≥ 0 then
                      match ctx.selectorMap[i.toNat]? with
                      | some sel =>
                          let shifted := sel * (2 ^ 224)
                          ([], sc, .lit (Word.ofNatModulo shifted) (.bytesN 4))
                      | none =>
                          let tag := mkAssumedTag .dynamicAbi "selector" expr
                          ([], sc, .assumedExpr tag [] [.bytesN 4])
                    else
                      let tag := mkAssumedTag .dynamicAbi "selector" expr
                      ([], sc, .assumedExpr tag [] [.bytesN 4])
                | none =>
                    let tag := mkAssumedTag .dynamicAbi "selector" expr
                    ([], sc, .assumedExpr tag [] [.bytesN 4])
              else
                -- An internal function used as a value (`f = Lib.g`) has no word meaning
                -- in `SolAST`.
                let leafCat : AssumedCategory :=
                  if tid.startsWith "t_function_internal" then .unresolvedInternalCall
                  else .dynamicAbi
                match jsonIntField? expr "referencedDeclaration" with
                | some i =>
                    if i ≥ 0 then
                      match ctx.constMap[i.toNat]? with
                      | some w => ([], sc, .lit (effTy.clean w) effTy)
                      | none =>
                          let tag := mkAssumedTag leafCat mName expr
                          ([], sc, .assumedExpr tag [] [effTy])
                    else
                      let tag := mkAssumedTag leafCat mName expr
                      ([], sc, .assumedExpr tag [] [effTy])
                | none =>
                    let tag := mkAssumedTag leafCat mName expr
                    ([], sc, .assumedExpr tag [] [effTy])

          | some "UnaryOperation" =>
              let op := (jsonStrField? expr "operator").getD ""
              let isPrefix := jsonBoolField expr "prefix" true
              let sub := (jsonField? expr "subExpression").getD Json.null
              if op == "++" || op == "--" then
                let binOp : SolBinOp := if op == "++" then .add else .sub
                match reifyLVal fuel' ctx sc inUnchecked sub with
                | some (preL, sc1, target) =>
                    match target with
                    | .localVar vName vTy =>
                        let one := SolExpr.lit (Word.ofNatModulo 1) vTy
                        let updated := SolExpr.binOp binOp vTy (!inUnchecked) (.var vName vTy) one
                        if isPrefix then
                          let updStmt := SolStmt.assignLocal vName vTy updated
                          (preL ++ [updStmt], sc1, .var vName vTy)
                        else
                          let (oldTmp, sc2) := sc1.freshTmp "post"
                          let sc3 := sc2.bindLocal oldTmp vTy
                          let saveOld := SolStmt.declLocal oldTmp vTy (some (.var vName vTy))
                          let updStmt := SolStmt.assignLocal vName vTy updated
                          (preL ++ [saveOld, updStmt], sc3, .var oldTmp vTy)
                    | .storageLoc slotE packed sTy =>
                        let (slotPre, sc2, safeSlot) :=
                          if solExprIsPure slotE then ([], sc1, slotE)
                          else
                            let (sTmp, scT) := sc1.freshTmp "slot"
                            ([SolStmt.declLocal sTmp (.uintN 256) (some slotE)],
                             scT.bindLocal sTmp (.uintN 256),
                             .var sTmp (.uintN 256))
                        let readOld := SolExpr.storageRead safeSlot packed sTy
                        let one := SolExpr.lit (Word.ofNatModulo 1) sTy
                        if isPrefix then
                          let (valTmp, sc3) := sc2.freshTmp "pre"
                          let sc4 := sc3.bindLocal valTmp sTy
                          let computeNew := SolStmt.declLocal valTmp sTy
                            (some (.binOp binOp sTy (!inUnchecked) readOld one))
                          let writeNew := SolStmt.storageWrite safeSlot packed sTy (.var valTmp sTy)
                          (preL ++ slotPre ++ [computeNew, writeNew], sc4, .var valTmp sTy)
                        else
                          let (oldTmp, sc3) := sc2.freshTmp "post"
                          let sc4 := sc3.bindLocal oldTmp sTy
                          let saveOld := SolStmt.declLocal oldTmp sTy (some readOld)
                          let newExpr := SolExpr.binOp binOp sTy (!inUnchecked) (.var oldTmp sTy) one
                          let writeNew := SolStmt.storageWrite safeSlot packed sTy newExpr
                          (preL ++ slotPre ++ [saveOld, writeNew], sc4, .var oldTmp sTy)
                | none =>
                    let tag := mkAssumedTag .dynamicAbi "inc_dec" expr
                    ([], sc, .assumedExpr tag [] [effTy])
              else
                let (preA, sc1, argE) := reifyExpr fuel' ctx sc inUnchecked sub
                if op == "-" then
                  (preA, sc1, .unOp .neg effTy (!inUnchecked) argE)
                else if op == "~" then
                  (preA, sc1, .unOp .bitNot effTy false argE)
                else if op == "!" then
                  (preA, sc1, .unOp .logNot .bool false argE)
                else
                  let tag := mkAssumedTag .dynamicAbi "unop" expr
                  (preA, sc1, .assumedExpr tag [argE] [effTy])

          | some "BinaryOperation" =>
              let opStr := (jsonStrField? expr "operator").getD ""
              let lhsNode := (jsonField? expr "leftExpression").getD Json.null
              let rhsNode := (jsonField? expr "rightExpression").getD Json.null
              let commonTy := resolveBinOpCommonType ctx expr lhsNode rhsNode
              match mapBinaryOp? opStr with
              | some .logAnd =>
                  let (preL, sc1, lE) := reifyExpr fuel' ctx sc inUnchecked lhsNode
                  let (preR, sc2, rE) := reifyExpr fuel' ctx sc1 inUnchecked rhsNode
                  if preR.isEmpty then
                    (preL, sc2, .binOp .logAnd .bool false lE rE)
                  else
                    let (tmp, sc3) := sc2.freshTmp "and"
                    let sc4 := sc3.bindLocal tmp .bool
                    let initS := SolStmt.declLocal tmp .bool (some (.lit Word.zero .bool))
                    let branchS := SolStmt.ifStmt lE (preR ++ [SolStmt.assignLocal tmp .bool rE]) []
                    (preL ++ [initS, branchS], sc4, .var tmp .bool)
              | some .logOr =>
                  let (preL, sc1, lE) := reifyExpr fuel' ctx sc inUnchecked lhsNode
                  let (preR, sc2, rE) := reifyExpr fuel' ctx sc1 inUnchecked rhsNode
                  if preR.isEmpty then
                    (preL, sc2, .binOp .logOr .bool false lE rE)
                  else
                    let (tmp, sc3) := sc2.freshTmp "or"
                    let sc4 := sc3.bindLocal tmp .bool
                    let initS := SolStmt.declLocal tmp .bool (some (.lit (Word.ofNatModulo 1) .bool))
                    let branchS := SolStmt.ifStmt lE [] (preR ++ [SolStmt.assignLocal tmp .bool rE])
                    (preL ++ [initS, branchS], sc4, .var tmp .bool)
              | some bop =>
                  let (preL, sc1, lE) := reifyExpr fuel' ctx sc inUnchecked lhsNode
                  let (preR, sc2, rE) := reifyExpr fuel' ctx sc1 inUnchecked rhsNode
                  let isArithChecked :=
                    match bop with
                    | .add | .sub | .mul | .div | .mod | .exp => !inUnchecked
                    | _ => false
                  (preL ++ preR, sc2, .binOp bop commonTy isArithChecked lE rE)
              | none =>
                  let (preL, sc1, lE) := reifyExpr fuel' ctx sc inUnchecked lhsNode
                  let (preR, sc2, rE) := reifyExpr fuel' ctx sc1 inUnchecked rhsNode
                  let tag := mkAssumedTag .dynamicAbi "binop" expr
                  (preL ++ preR, sc2, .assumedExpr tag [lE, rE] [effTy])

          | some "Conditional" =>
              let cNode := (jsonField? expr "condition").getD Json.null
              let tNode := (jsonField? expr "trueExpression").getD Json.null
              let fNode := (jsonField? expr "falseExpression").getD Json.null
              let (preC, sc1, cE) := reifyExpr fuel' ctx sc inUnchecked cNode
              let (preT, sc2, tE) := reifyExpr fuel' ctx sc1 inUnchecked tNode
              let (preF, sc3, fE) := reifyExpr fuel' ctx sc2 inUnchecked fNode
              if preT.isEmpty && preF.isEmpty then
                (preC, sc3, .cond cE tE fE)
              else
                let (tmp, sc4) := sc3.freshTmp "cond"
                let sc5 := sc4.bindLocal tmp effTy
                let initS := SolStmt.declLocal tmp effTy none
                let ifS := SolStmt.ifStmt cE
                  (preT ++ [SolStmt.assignLocal tmp effTy tE])
                  (preF ++ [SolStmt.assignLocal tmp effTy fE])
                (preC ++ [initS, ifS], sc5, .var tmp effTy)

          | some "Assignment" =>
              let opStr := (jsonStrField? expr "operator").getD "="
              let lhsNode := (jsonField? expr "leftHandSide").getD Json.null
              let rhsNode := (jsonField? expr "rightHandSide").getD Json.null
              let (asgnStmts, sc1, valE) := reifyAssignment fuel' ctx sc inUnchecked opStr lhsNode rhsNode
              (asgnStmts, sc1, valE)

          | some "FunctionCall" =>
              reifyFunctionCallExpr fuel' ctx sc inUnchecked expr

          | some "TupleExpression" =>
              let comps := jsonArrField expr "components"
              let nonNull := comps.toList.filter (!·.isNull)
              let (pre, sc1, es) := reifyExprList fuel' ctx sc inUnchecked nonNull
              match es with
              | [single] => (pre, sc1, single)
              | _ =>
                  let retTys := nonNull.map fun c =>
                    effectiveLeafType (nodeTypeId c) (reifyNodeType c ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                  let tag := mkAssumedTag .dynamicAbi "tuple" expr
                  (pre, sc1, .assumedExpr tag es retTys)

          | some "IndexAccess" | some "IndexRangeAccess" | some "NewExpression" =>
              let subExprs : List Json :=
                match jsonField? expr "baseExpression", jsonField? expr "indexExpression" with
                | some b, some i => [b, i]
                | some b, none => [b]
                | _, _ => []
              let (pre, sc1, argEs) := reifyExprList fuel' ctx sc inUnchecked subExprs
              let tag := mkAssumedTag .dynamicAbi "array_op" expr
              (pre, sc1, .assumedExpr tag argEs [effTy])

          | _ =>
              let tag := mkAssumedTag .dynamicAbi "expr" expr
              ([], sc, .assumedExpr tag [] [effTy])

/-- Reify a `FunctionCall` expression (type conversions, UDVT `.wrap`/`.unwrap`, ERC-7201 getters,
    internal contract calls, dynamic ABI calls, and external/library/low-level calls). -/
def reifyFunctionCallExpr (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (expr : Json) : List SolStmt × ScopeState × SolExpr :=
  let tid := nodeTypeId expr
  let rawTy := reifyNodeType expr ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
  let effTy := effectiveLeafType tid rawTy
  -- Sub-expressions are never whole right-hand sides: no hoisting below this node.
  let ctxSub := { ctx with hoistExtCall := false }
  match fuel with
  | 0 =>
      let tag := mkAssumedTag .externalCall "call" expr
      ([], sc, .assumedExpr tag [] [effTy])
  | fuel' + 1 =>
      let kind := (jsonStrField? expr "kind").getD "functionCall"
      let callee := stripTupleParens ((jsonField? expr "expression").getD Json.null)
      let calleeTid := nodeTypeId callee
      let args := (jsonArrField expr "arguments").toList
      if kind == "typeConversion" && args.length == 1 then
        let argNode := args.head!
        let argTid := nodeTypeId argNode
        let rawFromTy := reifyNodeType argNode ctx.enumMaxMap ctx.udvtMap ctx.structNameMap
        let fromTy := effectiveLeafType argTid rawFromTy
        let (preA, sc1, argE) := reifyExpr fuel' ctxSub sc inUnchecked argNode
        -- `I(x)` for an address variable `x`: an interface conversion is a no-op on a value
        -- already clean at `address` (`cast address address (var x address)` = `var x address`).
        let isIfaceOfAddrVar : Bool :=
          tid.startsWith "t_contract$" && fromTy == effTy &&
            (match argE with | .var _ ty => ty == effTy | _ => false)
        if isIfaceOfAddrVar then
          (preA, sc1, argE)
        else if (fromTy.isValueCore || argTid.startsWith "t_contract$" || argTid.startsWith "t_rational_") &&
            (effTy.isValueCore || tid.startsWith "t_contract$") then
          (preA, sc1, .cast fromTy effTy argE)
        else
          let tag := mkAssumedTag .dynamicAbi "cast_dyn" expr
          (preA, sc1, .assumedExpr tag [argE] [effTy])
      else if kind == "structConstructorCall" then
        let (preArgs, sc1, argEs) := reifyExprList fuel' ctxSub sc inUnchecked args
        let tag := mkAssumedTag .dynamicAbi "struct_ctor" expr
        (preArgs, sc1, .assumedExpr tag argEs [effTy])
      else
        -- Check UDVT `.wrap` / `.unwrap`
        let udvtWrap? : Option (SolType × SolType) :=
          if astNodeType? callee == some "MemberAccess" && args.length == 1 then
            let mName := (jsonStrField? callee "memberName").getD ""
            let baseSub := (jsonField? callee "expression").getD Json.null
            let baseSubTid := nodeTypeId baseSub
            if baseSubTid.startsWith "t_type$_t_userDefinedValueType$" &&
                (mName == "wrap" || mName == "unwrap") then
              let argNode := args.head!
              let fromTy := effectiveLeafType (nodeTypeId argNode)
                (reifyNodeType argNode ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
              some (fromTy, effTy)
            else none
          else none
        match udvtWrap? with
        | some (fromTy, toTy) =>
            let (preA, sc1, argE) := reifyExpr fuel' ctxSub sc inUnchecked args.head!
            (preA, sc1, .cast fromTy toTy argE)
        | none =>
            -- Check ERC-7201 getter or internal contract function call
            let refDeclId? : Option Nat :=
              match jsonIntField? callee "referencedDeclaration" with
              | some i => if i ≥ 0 then some i.toNat else none
              | none => none
            match refDeclId? >>= fun did => ctx.erc7201GetterMap[did]? with
            | some (slotWord, sName) =>
                ([], sc, .erc7201Root slotWord sName)
            | none =>
                -- Check if `this.fn(...)` external self-call vs genuine internal call.
                -- A callee of internal function type (`t_function_internal_*`) is an
                -- internal call (`JUMP`) whatever its receiver: `Lib.f(x)` and
                -- `x.f()` via `using Lib for T` on internal library or free functions.
                let isInternalFnTy := calleeTid.startsWith "t_function_internal"
                let isExternalOnContract :=
                  if astNodeType? callee == some "MemberAccess" && !isInternalFnTy then
                    let recv := (jsonField? callee "expression").getD Json.null
                    let recvTid := nodeTypeId recv
                    !(recvTid.startsWith "t_type$_t_super$" || recvTid.startsWith "t_type$_t_contract$")
                  else false
                -- `x.f(args)` through `using ... for`: the receiver is the first argument.
                let isAttached :=
                  isInternalFnTy && astNodeType? callee == some "MemberAccess" &&
                    (calleeTid.splitOn "$attached_to$").length > 1
                let callArgs : List Json :=
                  if isAttached then ((jsonField? callee "expression").getD Json.null) :: args
                  else args
                match if isExternalOnContract then none else refDeclId? >>= fun did => ctx.internalFnMap[did]? with
                | some (solFnName, retTys) =>
                    let (preArgs, sc1, argEs) := reifyExprList fuel' ctxSub sc inUnchecked callArgs
                    (preArgs, sc1, .internalCall solFnName argEs retTys)
                | none =>
                    -- Classify out-of-fragment call: `.dynamicAbi` vs `.externalCall`
                    let calleeName :=
                      (astNodeName? callee).getD ((jsonStrField? callee "memberName").getD "call")
                    let isDynAbi :=
                      calleeTid.startsWith "t_function_abi" ||
                      calleeTid.startsWith "t_function_keccak256" ||
                      calleeTid.startsWith "t_function_bytesconcat" ||
                      calleeTid.startsWith "t_function_stringconcat" ||
                      calleeName == "keccak256" ||
                      (astNodeType? callee == some "NewExpression")
                    let cat : AssumedCategory :=
                      if isDynAbi then .dynamicAbi
                      else if isInternalFnTy then .unresolvedInternalCall
                      else .externalCall
                    -- Include receiver expression if `MemberAccess` on a value (`token.transfer(...)`, `x.mulDiv(...)`, `addr.call{value: v}(...)`)
                    let extraRecv : List Json :=
                      if astNodeType? callee == some "MemberAccess" then
                        let recv := (jsonField? callee "expression").getD Json.null
                        let rTid := nodeTypeId recv
                        if rTid.startsWith "t_magic_" || rTid.startsWith "t_type$" then []
                        else [recv]
                      else if astNodeType? callee == some "FunctionCallOptions" then
                        let innerCallee := (jsonField? callee "expression").getD Json.null
                        let optVals := (jsonArrField callee "options").toList
                        let recvList :=
                          if astNodeType? innerCallee == some "MemberAccess" then
                            [(jsonField? innerCallee "expression").getD Json.null]
                          else []
                        recvList ++ optVals
                      else []
                    let ctx0 := { ctx with hoistExtCall := false }
                    let (preArgs, sc1, argEs) := reifyExprList fuel' ctx0 sc inUnchecked (extraRecv ++ args)
                    let retTys : List SolType :=
                      match refDeclId? >>= ctx.astIdx.findFunctionDef? with
                      | some fnDef =>
                          let rps := jsonArrField ((jsonField? fnDef "returnParameters").getD Json.null) "parameters"
                          rps.toList.map fun rp =>
                            effectiveLeafType (nodeTypeId rp)
                              (reifyNodeType rp ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                      | none =>
                          if tid == "t_tuple$__$" then []
                          else if tid.startsWith "t_tuple$" then [effTy]
                          else [effTy]
                    let tag := mkAssumedTag cat calleeName expr
                    -- A high-level `view` call `I(t).f(args)` returning one value word, as a
                    -- whole right-hand side: `__reify_call_N = I(t).f(args)` (`SolStmt.extCall`).
                    let hoisted? : Option (List SolStmt × ScopeState × SolExpr) :=
                      if ctx.hoistExtCall && cat == .externalCall &&
                          calleeTid.startsWith "t_function_external_" &&
                          astNodeType? callee == some "MemberAccess" then
                        match refDeclId? >>= ctx.astIdx.findFunctionDef? with
                        | some fnDef =>
                            let sel? := jsonStrField? fnDef "functionSelector" >>= parseHexNat?
                            let mutab := (jsonStrField? fnDef "stateMutability").getD ""
                            let ps := (jsonArrField ((jsonField? fnDef "parameters").getD Json.null)
                              "parameters").toList
                            let argTys := ps.map fun q =>
                              effectiveLeafType (nodeTypeId q)
                                (reifyNodeType q ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                            match sel?, retTys, argEs with
                            | some sel, [rt], recvE :: aEs =>
                                if argTys.all (·.isValueCore) && rt.isValueCore &&
                                    (mutab == "view" || mutab == "pure") &&
                                    aEs.length == argTys.length then
                                  let (tmp, sc2) := sc1.freshTmp "call"
                                  let sc3 := sc2.bindLocal tmp rt
                                  let spec : ExtCallSpec :=
                                    { selector := sel, argTys, retTys := [rt], isStatic := true }
                                  some (preArgs ++ [.extCall [tmp] spec recvE aEs], sc3, .var tmp rt)
                                else none
                            | _, _, _ => none
                        | none => none
                      else none
                    match hoisted? with
                    | some res => res
                    | none => (preArgs, sc1, .assumedExpr tag argEs retTys)

/-- Desugar `=` and compound assignments (`+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`)
    on locals, tuples, and packed/unpacked storage locations. -/
def reifyAssignment (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (opStr : String) (rawLhs rawRhs : Json) : List SolStmt × ScopeState × SolExpr :=
  let lhs := stripTupleParens rawLhs
  let tid := nodeTypeId lhs
  let effTy := effectiveLeafType tid (reifyNodeType lhs ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
  match fuel with
  | 0 => ([], sc, .lit Word.zero effTy)
  | fuel' + 1 =>
      if opStr == "=" && astNodeType? lhs == some "TupleExpression" then
        let comps := (jsonArrField lhs "components").toList
        let (preR, sc1, rhsE) := reifyExpr fuel' ctx sc inUnchecked rawRhs
        let allLocalIds := comps.all fun c =>
          c.isNull || (astNodeType? (stripTupleParens c) == some "Identifier" &&
            (tryReifyStorageRef fuel' ctx sc1 inUnchecked c).isNone)
        if allLocalIds then
          let names : List (Option String) := comps.map fun c =>
            if c.isNull then none else astNodeName? (stripTupleParens c)
          (preR ++ [.assignTuple names rhsE], sc1, rhsE)
        else
          -- General tuple assignment with storage targets: bind temps, then assign each component
          let (sc2, tmpOpts, targetSpecs) :=
            comps.foldl (init := (sc1, [], [])) fun (scAcc, tAcc, specAcc) comp =>
              if comp.isNull then
                (scAcc, none :: tAcc, none :: specAcc)
              else
                let cTid := nodeTypeId comp
                let cTy := effectiveLeafType cTid (reifyNodeType comp ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                let (tName, scNext) := scAcc.freshTmp "tup"
                let scBound := scNext.bindLocal tName cTy
                (scBound, some tName :: tAcc, some (comp, tName, cTy) :: specAcc)
          let declTmps : List SolStmt :=
            targetSpecs.reverse.filterMap fun
              | some (_, tName, cTy) => some (.declLocal tName cTy none)
              | none => none
          let tupStmt := SolStmt.assignTuple tmpOpts.reverse rhsE
          -- `solc 0.8.35` (measured): all right-hand components, then the left-hand slots left
          -- to right, then the writes right to left.
          let (slotStmts, revWrites, sc3) :=
            targetSpecs.reverse.foldl (init := ([], [], sc2)) fun (sAcc, wAcc, scAcc) spec? =>
              match spec? with
              | none => (sAcc, wAcc, scAcc)
              | some (comp, tName, cTy) =>
                  match reifyLVal fuel' ctx scAcc inUnchecked comp with
                  | some (preL, scL, .localVar vName vTy) =>
                      (sAcc ++ preL, SolStmt.assignLocal vName vTy (.var tName cTy) :: wAcc, scL)
                  | some (preL, scL, .storageLoc slotE packed sTy) =>
                      -- a slot that reads state is fixed before any write of the tuple
                      if solExprIsConstSlot slotE then
                        (sAcc ++ preL,
                         SolStmt.storageWrite slotE packed sTy (.var tName cTy) :: wAcc, scL)
                      else
                        let (sTmp, scT) := scL.freshTmp "slot"
                        (sAcc ++ preL ++ [SolStmt.declLocal sTmp (.uintN 256) (some slotE)],
                         SolStmt.storageWrite (.var sTmp (.uintN 256)) packed sTy (.var tName cTy)
                           :: wAcc,
                         scT.bindLocal sTmp (.uintN 256))
                  | none => (sAcc, wAcc, scAcc)
          (declTmps ++ preR ++ [tupStmt] ++ slotStmts ++ revWrites, sc3, rhsE)
      else
        match reifyLVal fuel' ctx sc inUnchecked lhs with
        | some (preL, sc1, .localVar vName vTy) =>
            let (preR, sc2, rhsE) := reifyExpr fuel' ctx sc1 inUnchecked rawRhs
            if opStr == "=" then
              (preL ++ preR ++ [.assignLocal vName vTy rhsE], sc2, .var vName vTy)
            else
              match mapCompoundAssignOp? opStr with
              | some bop =>
                  let isChecked :=
                    match bop with
                    | .add | .sub | .mul | .div | .mod | .exp => !inUnchecked
                    | _ => false
                  let comb := SolExpr.binOp bop vTy isChecked (.var vName vTy) rhsE
                  (preL ++ preR ++ [.assignLocal vName vTy comb], sc2, .var vName vTy)
              | none =>
                  (preL ++ preR ++ [.assignLocal vName vTy rhsE], sc2, .var vName vTy)
        | some (preL, sc1, .storageLoc slotE packed sTy) =>
            -- `solc 0.8.35` (legacy and via-IR, measured): the right-hand side first, then the
            -- left-hand side's slot (mapping keys left to right); for `op=`, then the read of the
            -- old value, the operation and the write. `storageWrite` evaluates its value before its
            -- slot, so the value is hoisted only when the slot has a prelude of its own or the old
            -- value must be read after an effectful right-hand side.
            let (preR, sc2, rhsE) := reifyExpr fuel' ctx sc1 inUnchecked rawRhs
            let simpleSlot := preL.isEmpty && solExprIsPure slotE
            if opStr == "=" || (mapCompoundAssignOp? opStr).isNone then
              if simpleSlot then
                (preR ++ [.storageWrite slotE packed sTy rhsE], sc2, .storageRead slotE packed sTy)
              else
                let (vTmp, sc3) := sc2.freshTmp "val"
                let sc4 := sc3.bindLocal vTmp sTy
                (preR ++ [.declLocal vTmp sTy (some rhsE)] ++ preL ++
                    [.storageWrite slotE packed sTy (.var vTmp sTy)],
                 sc4, .var vTmp sTy)
            else
              let bop := (mapCompoundAssignOp? opStr).getD .add
              let isChecked :=
                match bop with
                | .add | .sub | .mul | .div | .mod | .exp => !inUnchecked
                | _ => false
              if simpleSlot && solExprIsPure rhsE then
                let comb := SolExpr.binOp bop sTy isChecked (.storageRead slotE packed sTy) rhsE
                (preR ++ [.storageWrite slotE packed sTy comb], sc2, .storageRead slotE packed sTy)
              else
                -- a shift amount keeps its own (unsigned) type; other operands convert to `sTy`
                let rTy : SolType :=
                  match bop with
                  | .shl | .shr => .uintN 256
                  | _ => sTy
                let (vTmp, sc3) := sc2.freshTmp "val"
                let sc4 := sc3.bindLocal vTmp rTy
                let (slotPre, sc5, safeSlot) :=
                  if solExprIsPure slotE then ([], sc4, slotE)
                  else
                    let (sTmp, scT) := sc4.freshTmp "slot"
                    ([SolStmt.declLocal sTmp (.uintN 256) (some slotE)],
                     scT.bindLocal sTmp (.uintN 256),
                     .var sTmp (.uintN 256))
                let comb := SolExpr.binOp bop sTy isChecked (.storageRead safeSlot packed sTy)
                  (.var vTmp rTy)
                (preR ++ [.declLocal vTmp rTy (some rhsE)] ++ preL ++ slotPre ++
                    [.storageWrite safeSlot packed sTy comb],
                 sc5, .storageRead safeSlot packed sTy)
        | none =>
            let (preR, sc1, rhsE) := reifyExpr fuel' ctx sc inUnchecked rawRhs
            let tag := mkAssumedTag .dynamicAbi "assign_dyn" lhs
            (preR ++ [.assumedStmt tag [rhsE] []], sc1, rhsE)

/-- Reify a list of statements sequentially, threading `ScopeState`. -/
def reifyStmtList (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (stmts : List Json) : List SolStmt × ScopeState :=
  match fuel, stmts with
  | 0, _ => ([], sc)
  | _, [] => ([], sc)
  | fuel' + 1, s :: rest =>
      let (ss1, sc1) := reifyStmt fuel' ctx sc inUnchecked s
      let (ss2, sc2) := reifyStmtList fuel' ctx sc1 inUnchecked rest
      (ss1 ++ ss2, sc2)

/-- Reify a single Solidity AST statement into `(List SolStmt, ScopeState)`. -/
def reifyStmt (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (stmt : Json) : List SolStmt × ScopeState :=
  match fuel with
  | 0 =>
      let tag := mkAssumedTag .dynamicAbi "stmt_fuel" stmt
      ([.assumedStmt tag [] []], sc)
  | fuel' + 1 =>
      match astNodeType? stmt with
      | some "Block" =>
          let inner := (jsonArrField stmt "statements").toList
          let (ss, sc1) := reifyStmtList fuel' ctx sc inUnchecked inner
          ([.block ss], { sc with nextTmpIdx := sc1.nextTmpIdx })

      | some "UncheckedBlock" =>
          let inner := (jsonArrField stmt "statements").toList
          let (ss, sc1) := reifyStmtList fuel' ctx sc true inner
          ([.uncheckedBlock ss], { sc with nextTmpIdx := sc1.nextTmpIdx })

      | some "PlaceholderStatement" =>
          ([.placeholder], sc)

      | some "VariableDeclarationStatement" =>
          let decls := (jsonArrField stmt "declarations").toList
          let initOpt := (jsonField? stmt "initialValue").filter (!·.isNull)
          match decls with
          | [d] =>
              if d.isNull then ([.skip], sc)
              else
                let vName := (astNodeName? d).getD ""
                let dTid := nodeTypeId d
                let vTy := effectiveLeafType dTid
                  (reifyNodeType d ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                match initOpt with
                | none =>
                    let sc1 := sc.bindLocal vName vTy
                    ([.declLocal vName vTy none], sc1)
                | some initNode =>
                    -- Track constant local if initialized from a 0-arg constant helper (e.g. Initializable)
                    let localConst? : Option Word :=
                      if astNodeType? initNode == some "FunctionCall" then
                        let callee := (jsonField? initNode "expression").getD Json.null
                        match jsonIntField? callee "referencedDeclaration" with
                        | some i => if i ≥ 0 then ctx.constFnMap[i.toNat]? else none
                        | none => none
                      else none
                    let ctxI := { ctx with
                      hoistExtCall := astNodeType? (stripTupleParens initNode) == some "FunctionCall" }
                    let (preI, sc1, initE) := reifyExpr fuel' ctxI sc inUnchecked initNode
                    let sc2 := sc1.bindLocal vName vTy localConst?
                    (preI ++ [.declLocal vName vTy (some initE)], sc2)
          | _ =>
              -- Multi-declaration tuple `VariableDeclarationStatement`
              let (declStmts, sc1, names) :=
                decls.foldl (init := ([], sc, [])) fun (dAcc, scAcc, nAcc) d =>
                  if d.isNull then
                    (dAcc, scAcc, none :: nAcc)
                  else
                    let vName := (astNodeName? d).getD ""
                    let dTid := nodeTypeId d
                    let vTy := effectiveLeafType dTid
                      (reifyNodeType d ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                    let scNext := scAcc.bindLocal vName vTy
                    (dAcc ++ [SolStmt.declLocal vName vTy none], scNext, some vName :: nAcc)
              match initOpt with
              | none => (declStmts, sc1)
              | some initNode =>
                  let (preI, sc2, initE) := reifyExpr fuel' ctx sc1 inUnchecked initNode
                  -- Ensure `assumedExpr` carries exact tuple arity if initE is an assumed expression
                  let adjustedInitE :=
                    match initE with
                    | .assumedExpr tag argEs _ =>
                        let tupTys := decls.map fun d =>
                          if d.isNull then SolType.uintN 256
                          else effectiveLeafType (nodeTypeId d)
                            (reifyNodeType d ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
                        SolExpr.assumedExpr tag argEs tupTys
                    | other => other
                  (declStmts ++ preI ++ [.assignTuple names.reverse adjustedInitE], sc2)

      | some "ExpressionStatement" =>
          let inner := stripTupleParens ((jsonField? stmt "expression").getD Json.null)
          match astNodeType? inner with
          | some "Assignment" =>
              let opStr := (jsonStrField? inner "operator").getD "="
              let lhsNode := (jsonField? inner "leftHandSide").getD Json.null
              let rhsNode := (jsonField? inner "rightHandSide").getD Json.null
              let ctxA := { ctx with
                hoistExtCall := opStr == "=" &&
                  astNodeType? (stripTupleParens rhsNode) == some "FunctionCall" }
              let (asgnStmts, sc1, _) := reifyAssignment fuel' ctxA sc inUnchecked opStr lhsNode rhsNode
              (asgnStmts, sc1)
          | some "UnaryOperation" =>
              let op := (jsonStrField? inner "operator").getD ""
              let sub := (jsonField? inner "subExpression").getD Json.null
              if op == "delete" then
                match reifyLVal fuel' ctx sc inUnchecked sub with
                | some (preL, sc1, .localVar vName vTy) =>
                    (preL ++ [.assignLocal vName vTy (.lit Word.zero vTy)], sc1)
                | some (preL, sc1, .storageLoc slotE packed sTy) =>
                    (preL ++ [.storageWrite slotE packed sTy (.lit Word.zero sTy)], sc1)
                | none =>
                    let tag := mkAssumedTag .dynamicAbi "delete_dyn" inner
                    ([.assumedStmt tag [] []], sc)
              else if op == "++" || op == "--" then
                let (preU, sc1, _) := reifyExpr fuel' ctx sc inUnchecked inner
                (preU, sc1)
              else
                let (preE, sc1, e) := reifyExpr fuel' ctx sc inUnchecked inner
                (preE ++ [.exprStmt e], sc1)
          | some "FunctionCall" =>
              reifyFunctionCallStmt fuel' ctx sc inUnchecked inner
          | _ =>
              let (preE, sc1, e) := reifyExpr fuel' ctx sc inUnchecked inner
              (preE ++ [.exprStmt e], sc1)

      | some "IfStatement" =>
          let condNode := (jsonField? stmt "condition").getD Json.null
          let trueNode := (jsonField? stmt "trueBody").getD Json.null
          let falseOpt := (jsonField? stmt "falseBody").filter (!·.isNull)
          let (preC, sc1, condE) := reifyExpr fuel' ctx sc inUnchecked condNode
          let (thenStmts, sc2) :=
            if astNodeType? trueNode == some "Block" then
              reifyStmtList fuel' ctx sc1 inUnchecked ((jsonArrField trueNode "statements").toList)
            else
              reifyStmt fuel' ctx sc1 inUnchecked trueNode
          let scMid := { sc1 with nextTmpIdx := sc2.nextTmpIdx }
          let (elseStmts, sc3) :=
            match falseOpt with
            | none => ([], scMid)
            | some fNode =>
                if astNodeType? fNode == some "Block" then
                  reifyStmtList fuel' ctx scMid inUnchecked ((jsonArrField fNode "statements").toList)
                else
                  reifyStmt fuel' ctx scMid inUnchecked fNode
          (preC ++ [.ifStmt condE thenStmts elseStmts], { sc1 with nextTmpIdx := sc3.nextTmpIdx })

      | some "Return" =>
          match (jsonField? stmt "expression").filter (!·.isNull) with
          | none => ([.returnStmts []], sc)
          | some retExpr =>
              let stripped := stripTupleParens retExpr
              if astNodeType? stripped == some "TupleExpression" && !(jsonBoolField stripped "isInlineArray" false) then
                let comps := (jsonArrField stripped "components").toList.filter (!·.isNull)
                let (preR, sc1, retEs) := reifyExprList fuel' ctx sc inUnchecked comps
                (preR ++ [.returnStmts retEs], sc1)
              else
                let ctxR := { ctx with
                  hoistExtCall := astNodeType? stripped == some "FunctionCall" }
                let (preR, sc1, retE) := reifyExpr fuel' ctxR sc inUnchecked stripped
                (preR ++ [.returnStmts [retE]], sc1)

      | some "EmitStatement" =>
          let evCall := (jsonField? stmt "eventCall").getD Json.null
          let evCallee := (jsonField? evCall "expression").getD Json.null
          let evName :=
            (astNodeName? evCallee).getD ((jsonStrField? evCallee "memberName").getD "Event")
          let args := (jsonArrField evCall "arguments").toList
          let (preArgs, sc1, argEs) := reifyExprList fuel' ctx sc inUnchecked args
          (preArgs ++ [.emitEvent evName argEs], sc1)

      | some "RevertStatement" =>
          let errCall := (jsonField? stmt "errorCall").getD Json.null
          let errCallee := (jsonField? errCall "expression").getD Json.null
          let errName :=
            (astNodeName? errCallee).getD ((jsonStrField? errCallee "memberName").getD "Error")
          let args := (jsonArrField errCall "arguments").toList
          let (preArgs, sc1, argEs) := reifyExprList fuel' ctx sc inUnchecked args
          (preArgs ++ [.revertError errName argEs], sc1)

      | some "InlineAssembly" =>
          match matchErc7201InlineAssembly? stmt ctx.constMap sc.localConsts with
          | some (varName, slotWord) =>
              let structName :=
                match sc.localTypes[varName]? with
                | some (.storagePtr sn) => sn
                | _ => "Storage"
              ([.assignLocal varName (.storagePtr structName) (.erc7201Root slotWord structName)], sc)
          | none =>
              -- Collect referenced local inputs / assigned outputs from `externalReferences`
              let extRefs := (jsonArrField stmt "externalReferences").toList
              let refLocals : List (String × SolType) :=
                extRefs.filterMap fun r =>
                  match jsonNatField? r "declaration" >>= ctx.astIdx.findById? with
                  | some dNode =>
                      let nm := (astNodeName? dNode).getD ""
                      match sc.localTypes[nm]? with
                      | some ty => some (nm, ty)
                      | none => none
                  | none => none
              let inArgs := refLocals.map fun (nm, ty) => SolExpr.var nm ty
              let outNames := refLocals.map (·.1)
              let tag := mkAssumedTag .inlineAssembly "yul" stmt
              ([.assumedStmt tag inArgs outNames], sc)

      | some "ForStatement" | some "WhileStatement" | some "DoWhileStatement" =>
          let kindName := (astNodeType? stmt).getD "loop"
          let tag := mkAssumedTag .loop kindName stmt
          ([.assumedStmt tag [] []], sc)

      | some "TryStatement" =>
          let extCall := (jsonField? stmt "externalCall").getD Json.null
          let args := (jsonArrField extCall "arguments").toList
          let (preArgs, sc1, argEs) := reifyExprList fuel' ctx sc inUnchecked args
          let tag := mkAssumedTag .externalCall "try_call" stmt
          (preArgs ++ [.assumedStmt tag argEs []], sc1)

      | some "Break" | some "Continue" =>
          let tag := mkAssumedTag .loop "loop_ctrl" stmt
          ([.assumedStmt tag [] []], sc)

      | _ =>
          let tag := mkAssumedTag .dynamicAbi "stmt" stmt
          ([.assumedStmt tag [] []], sc)

/-- Reify `ExpressionStatement(FunctionCall)` (`require`, `assert`, `revert`, void internal/external calls). -/
def reifyFunctionCallStmt (fuel : Nat) (ctx : ReifyCtx) (sc : ScopeState) (inUnchecked : Bool)
    (callNode : Json) : List SolStmt × ScopeState :=
  match fuel with
  | 0 =>
      let tag := mkAssumedTag .externalCall "call_stmt" callNode
      ([.assumedStmt tag [] []], sc)
  | fuel' + 1 =>
      let callee := stripTupleParens ((jsonField? callNode "expression").getD Json.null)
      let calleeTid := nodeTypeId callee
      let calleeName := (astNodeName? callee).getD ""
      let args := (jsonArrField callNode "arguments").toList
      if calleeName == "require" && calleeTid.startsWith "t_function_require_" then
        match args with
        | [condNode] =>
            let (preC, sc1, condE) := reifyExpr fuel' ctx sc inUnchecked condNode
            (preC ++ [.reqEmpty condE], sc1)
        | [condNode, sndNode] =>
            let sndStripped := stripTupleParens sndNode
            let sndTid := nodeTypeId sndStripped
            if sndTid == "t_error" && astNodeType? sndStripped == some "FunctionCall" then
              let errCallee := (jsonField? sndStripped "expression").getD Json.null
              let errName :=
                (astNodeName? errCallee).getD ((jsonStrField? errCallee "memberName").getD "Error")
              let errArgs := (jsonArrField sndStripped "arguments").toList
              let (preC, sc1, condE) := reifyExpr fuel' ctx sc inUnchecked condNode
              let (preE, sc2, errArgEs) := reifyExprList fuel' ctx sc1 inUnchecked errArgs
              -- `solc 0.8.35` evaluates `cond`, then the error arguments (even when
              -- `cond` holds), then tests; `SolStmt.reqError` has that order. Hoisted
              -- argument statements must run after `cond`, so `cond` is first saved.
              if preE.isEmpty then
                (preC ++ [.reqError condE errName errArgEs], sc2)
              else
                let (tmp, sc3) := sc2.freshTmp "reqcond"
                let sc4 := sc3.bindLocal tmp .bool
                (preC ++ [.declLocal tmp .bool (some condE)] ++ preE ++
                  [.reqError (.var tmp .bool) errName errArgEs], sc4)
            else if astNodeType? sndStripped == some "Literal" then
              let msg := (jsonStrField? sndStripped "value").getD ""
              let (preC, sc1, condE) := reifyExpr fuel' ctx sc inUnchecked condNode
              (preC ++ [.reqString condE msg], sc1)
            else
              -- A computed message is evaluated (with its effects) even when `cond`
              -- holds and is a dynamic `string`: not expressible in `SolAST`.
              let tag := mkAssumedTag .dynamicAbi "require_msg" callNode
              ([.assumedStmt tag [] []], sc)
        | _ =>
            let tag := mkAssumedTag .dynamicAbi "require" callNode
            ([.assumedStmt tag [] []], sc)
      else if calleeName == "assert" && calleeTid.startsWith "t_function_assert_" && args.length == 1 then
        let (preC, sc1, condE) := reifyExpr fuel' ctx sc inUnchecked args.head!
        (preC ++ [.assertStmt condE], sc1)
      else if calleeName == "revert" && calleeTid.startsWith "t_function_revert_" then
        match args with
        | [] => ([.reqEmpty (.lit Word.zero .bool)], sc)
        | [msgNode] =>
            let msgStripped := stripTupleParens msgNode
            if astNodeType? msgStripped == some "Literal" then
              let msg := (jsonStrField? msgStripped "value").getD ""
              ([.reqString (.lit Word.zero .bool) msg], sc)
            else
              let tag := mkAssumedTag .dynamicAbi "revert_msg" callNode
              ([.assumedStmt tag [] []], sc)
        | _ => ([.reqString (.lit Word.zero .bool) ""], sc)
      else
        let (preE, sc1, callE) := reifyFunctionCallExpr fuel' ctx sc inUnchecked callNode
        match callE with
        | .assumedExpr tag argEs [] =>
            (preE ++ [.assumedStmt tag argEs []], sc1)
        | _ =>
            (preE ++ [.exprStmt callE], sc1)

end

/-! ## 7. Contract-Level Inheritance Resolution & `reifyStandardJson` -/

private def reifyVisibility : String → SolVisibility
  | "external" => .external_
  | "public" => .public_
  | "internal" => .internal_
  | "private" => .private_
  | _ => .public_

private def reifyParamList (ctx : ReifyCtx) (paramListNode : Option Json) : List SolParam :=
  match paramListNode with
  | none => []
  | some pl =>
      (jsonArrField pl "parameters").toList.map fun p =>
        let pName := (astNodeName? p).getD ""
        let pTid := nodeTypeId p
        let pTy := effectiveLeafType pTid (reifyNodeType p ctx.enumMaxMap ctx.udvtMap ctx.structNameMap)
        { name := pName, ty := pTy }

/-- Collect all `referencedDeclaration` IDs invoked via `super.<fn>` inside `node` (bounded by fuel). -/
private def collectSuperCalledIds : Nat → Json → List Nat
  | 0, _ => []
  | fuel + 1, j =>
      match j with
      | .obj kvs =>
          let here : List Nat :=
            if astNodeType? j == some "MemberAccess" then
              let sub := (jsonField? j "expression").getD Json.null
              if (nodeTypeId sub).startsWith "t_type$_t_super$" then
                match jsonIntField? j "referencedDeclaration" with
                | some i => if i ≥ 0 then [i.toNat] else []
                | none => []
              else []
            else []
          kvs.foldl (fun acc _ v => acc ++ collectSuperCalledIds fuel v) here
      | .arr xs =>
          xs.foldl (fun acc v => acc ++ collectSuperCalledIds fuel v) []
      | _ => []

/-- All `referencedDeclaration` ids of `Identifier` / `MemberAccess` nodes under `j`. -/
private def collectReferencedDeclIds : Nat → Json → List Nat
  | 0, _ => []
  | fuel + 1, j =>
      match j with
      | .obj kvs =>
          let here : List Nat :=
            if astNodeType? j == some "Identifier" || astNodeType? j == some "MemberAccess" then
              match jsonIntField? j "referencedDeclaration" with
              | some i => if i ≥ 0 then [i.toNat] else []
              | none => []
            else []
          kvs.foldl (fun acc _ v => acc ++ collectReferencedDeclIds fuel v) here
      | .arr xs =>
          xs.foldl (fun acc v => acc ++ collectReferencedDeclIds fuel v) []
      | _ => []

/-- An implemented, modifier-free function that compiles to an internal `JUMP` target
    outside the contract's inheritance chain: a free function (owner `"free"`), or an
    `internal`/`private` function of a `library` (owner: the library's name). Public and
    external library functions are `DELEGATECALL`s and are not returned. -/
private def inlinableOutsideFn? (astIdx : AstNodeIndex) (fid : Nat) : Option (String × Json) := do
  let fnNode ← astIdx.findByIdWithNodeType? "FunctionDefinition" fid
  let kind := (jsonStrField? fnNode "kind").getD "function"
  let impl := jsonBoolField fnNode "implemented" false && (jsonField? fnNode "body").any (!·.isNull)
  guard (impl && (jsonArrField fnNode "modifiers").isEmpty)
  if kind == "freeFunction" then
    pure ("free", fnNode)
  else
    let vis := (jsonStrField? fnNode "visibility").getD ""
    guard (kind == "function" && (vis == "internal" || vis == "private"))
    let scopeId ← jsonIntField? fnNode "scope"
    guard (scopeId ≥ 0)
    let lib ← astIdx.findByIdWithNodeType? "ContractDefinition" scopeId.toNat
    guard (jsonStrField? lib "contractKind" == some "library")
    pure ((astNodeName? lib).getD "Library", fnNode)

/-- Rewrite a trailing top-level `return e;` of an internal-only function into an
    assignment to its (single) return variable, naming an unnamed return `__ret0`;
    a trailing `return;` is dropped. In `evalInternalCall` both forms yield the
    cleaned value of `e` (named returns are cleaned on collection, `assignLocal`
    cleans on write, and `SolType.clean` is idempotent), so this is a desugaring. It
    puts library-style bodies in the named-return shape that inlined-call
    certificates require. Applied only to functions without modifiers (a `return`
    inside a modifier-wrapped body is not the same as falling through). -/
private def normalizeTrailingReturn (fn : SolFunction) : SolFunction :=
  match fn.body.reverse, fn.returns with
  | .returnStmts [] :: revRest, [] => { fn with body := revRest.reverse }
  | .returnStmts [e] :: revRest, [r] =>
      let r' : SolParam := if r.name.isEmpty then { r with name := "__ret0" } else r
      { fn with returns := [r'], body := revRest.reverse ++ [.assignLocal r'.name r'.ty e] }
  | _, _ => fn

/-- Extract pragma solc version if present in `sources`, defaulting to `"0.8.35"`. -/
private def detectSolcVersion (astIdx : AstNodeIndex) : String :=
  let pragmas := astIdx.idsOfNodeType "PragmaDirective"
  let found? := pragmas.findSome? fun pid => do
    let pNode ← astIdx.findById? pid
    let lits := (jsonArrField pNode "literals").toList.filterMap (·.getStr?.toOption)
    match lits with
    | "solidity" :: rest =>
        let joined := String.intercalate "" rest
        let verDigits := String.ofList (joined.toList.filter (fun c => c.isDigit || c == '.'))
        if verDigits == "0.8.35" then some "0.8.35" else none
    | _ => none
  found?.getD "0.8.35"

/-- Parse top-level state variable layout from `contracts[*][contractName].storageLayout.storage`
    (with deterministic sequential packing fallback over `linearizedBaseContracts`). -/
private def buildTopStateVarMap
    (rootJson : Json)
    (contractName : String)
    (baseContractNodes : List Json)
    (astIdx : AstNodeIndex)
    (enumMaxMap : Std.HashMap Nat Nat)
    (udvtMap : Std.HashMap Nat (String × SolType))
    (structNameMap : Std.HashMap Nat String) : Std.HashMap Nat TopStateVarInfo :=
  let layoutEntries : Array Json :=
    match jsonField? rootJson "contracts" with
    | some (.obj srcKvs) =>
        srcKvs.foldl (init := #[]) fun acc _ cObj =>
          if !acc.isEmpty then acc
          else
            match jsonField? cObj contractName >>= (jsonField? · "storageLayout") with
            | some sl => jsonArrField sl "storage"
            | none => #[]
    | _ => #[]
  if !layoutEntries.isEmpty then
    layoutEntries.foldl (init := {}) fun acc entry =>
      match jsonNatField? entry "astId" with
      | some aid =>
          let slotNat := (jsonNatField? entry "slot").getD 0
          let byteOff := (jsonNatField? entry "offset").getD 0
          match astIdx.findById? aid with
          | some vDecl =>
              let vTid := nodeTypeId vDecl
              let rawTy := reifyNodeType vDecl enumMaxMap udvtMap structNameMap
              let vTy := effectiveLeafType vTid rawTy
              let width := if vTid.startsWith "t_contract$" then 160 else vTy.bitWidth
              let packed : Option PackedBits :=
                if isStorageLeafValue vTid vTy && (byteOff > 0 || width < 256) then
                  some { offset := byteOff * 8, width := width }
                else none
              acc.insert aid { slot := Word.ofNatModulo slotNat, packed := packed, ty := vTy }
          | none => acc
      | none => acc
  else
    -- Base-to-derived sequential slot assignment fallback for non-constant, non-immutable state vars
    let (resMap, _, _) :=
      baseContractNodes.reverse.foldl (init := ({}, 0, 0)) fun st bn =>
        (jsonArrField bn "nodes").foldl (init := st) fun (acc, curSlot, curBit) sub =>
          if astNodeType? sub != some "VariableDeclaration" then (acc, curSlot, curBit)
          else
            let mutab := (jsonStrField? sub "mutability").getD "mutable"
            let isConst := jsonBoolField sub "constant" false || mutab == "constant"
            if isConst || mutab == "immutable" then (acc, curSlot, curBit)
            else
              match astNodeId? sub with
              | none => (acc, curSlot, curBit)
              | some vid =>
                  let vTid := nodeTypeId sub
                  let rawTy := reifyNodeType sub enumMaxMap udvtMap structNameMap
                  let vTy := effectiveLeafType vTid rawTy
                  if !isStorageLeafValue vTid vTy then
                    let s := if curBit > 0 then curSlot + 1 else curSlot
                    (acc.insert vid { slot := Word.ofNatModulo s, packed := none, ty := vTy }, s + 1, 0)
                  else
                    let w := if vTid.startsWith "t_contract$" then 160 else vTy.bitWidth
                    if w ≥ 256 || w == 0 then
                      let s := if curBit > 0 then curSlot + 1 else curSlot
                      (acc.insert vid { slot := Word.ofNatModulo s, packed := none, ty := vTy }, s + 1, 0)
                    else if curBit + w > 256 then
                      let s := curSlot + 1
                      let pb : PackedBits := { offset := 0, width := w }
                      (acc.insert vid { slot := Word.ofNatModulo s, packed := some pb, ty := vTy }, s, w)
                    else
                      let pb : PackedBits := { offset := curBit, width := w }
                      let nb := curBit + w
                      let (ns, nbit) := if nb == 256 then (curSlot + 1, 0) else (curSlot, nb)
                      (acc.insert vid { slot := Word.ofNatModulo curSlot, packed := some pb, ty := vTy }, ns, nbit)
    resMap

/-- Reify a target contract from `solc 0.8.35 --standard-json` output into `SolContract`. -/
def reifyStandardJson (json : Lean.Json) (contractName : String) : Except String SolContract := do
  let sourcesJson ←
    match jsonField? json "sources" with
    | some s => .ok s
    | none => .error "missing top-level 'sources' field in standard-json output"
  let astIdx := AstNodeIndex.ofRootJson sourcesJson 512

  -- Locate target `ContractDefinition` matching `contractName`
  let candidateIds := astIdx.idsOfName contractName
  let targetContract? := candidateIds.findSome? fun cid =>
    astIdx.findByIdWithNodeType? "ContractDefinition" cid
  let cNode ←
    match targetContract? with
    | some n => .ok n
    | none => .error s!"ContractDefinition '{contractName}' not found in AST sources"

  -- Resolve `linearizedBaseContracts` (most-derived first: `[targetId, ..., rootBaseId]`)
  let baseIdsJson := jsonArrField cNode "linearizedBaseContracts"
  let baseIds : List Nat :=
    if baseIdsJson.isEmpty then
      match astNodeId? cNode with | some id => [id] | none => []
    else
      baseIdsJson.toList.filterMap (·.getNat?.toOption)
  let baseNodes : List Json := baseIds.filterMap astIdx.findById?

  -- 1. Index all `EnumDefinition`s & enum member literals across all AST sources
  let (enumMaxMap, enumMemberMap) :=
    (astIdx.idsOfNodeType "EnumDefinition").foldl (init := ({}, {})) fun (eMax, eMem) eid =>
      match astIdx.findById? eid with
      | some eNode =>
          let members := jsonArrField eNode "members"
          let maxVal := if members.size > 0 then members.size - 1 else 0
          let eTy := SolType.enumTy maxVal
          let eMem' :=
            (List.range members.size).foldl (init := eMem) fun acc idx =>
              let mName := (astNodeName? members[idx]!).getD ""
              if mName.isEmpty then acc else acc.insert (eid, mName) (Word.ofNatModulo idx, eTy)
          (eMax.insert eid maxVal, eMem')
      | none => (eMax, eMem)

  -- 2. Index all `StructDefinition`s by a unique key: solc's `canonicalName` (`Lib.S`), with
  --    `#id` appended when two definitions share it. Keying by the bare name let two structs
  --    named alike in different scopes collide, and the wrong layout be used silently.
  let structIds := (astIdx.idsOfNodeType "StructDefinition").toList
  let canonOf (sid : Nat) : String :=
    match astIdx.findById? sid with
    | some n => (jsonStrField? n "canonicalName").getD ((astNodeName? n).getD "Struct")
    | none => "Struct"
  let structNameMap : Std.HashMap Nat String :=
    structIds.foldl (init := {}) fun acc sid =>
      let canon := canonOf sid
      let dup := structIds.any fun other => other != sid && canonOf other == canon
      acc.insert sid (if dup then canon ++ "#" ++ toString sid else canon)

  -- 3. Index all `UserDefinedValueTypeDefinition`s
  let udvtMap : Std.HashMap Nat (String × SolType) :=
    (astIdx.idsOfNodeType "UserDefinedValueTypeDefinition").foldl (init := {}) fun acc uid =>
      match astIdx.findById? uid with
      | some uNode =>
          let uName := (astNodeName? uNode).getD "UDVT"
          let underNode := (jsonField? uNode "underlyingType").getD Json.null
          let underTy := reifyNodeType underNode enumMaxMap {} structNameMap
          acc.insert uid (uName, underTy)
      | none => acc

  -- 4. Compute `SolStructLayout`s (prioritizing `linearizedBaseContracts`, then all AST structs)
  let orderedStructIds : List Nat :=
    let fromBases := baseNodes.flatMap fun bn =>
      (jsonArrField bn "nodes").toList.filterMap fun sub =>
        if astNodeType? sub == some "StructDefinition" then astNodeId? sub else none
    fromBases ++ (astIdx.idsOfNodeType "StructDefinition").toList
  let (revStructs, structLayouts) :=
    orderedStructIds.foldl (init := ([], ({} : Std.HashMap String SolStructLayout)))
      fun (sList, sMap) sid =>
        match astIdx.findStructDef? sid with
        | some sNode =>
            let (layout, _) := computeStructLayoutAux 32 astIdx enumMaxMap udvtMap structNameMap sNode
            if sMap.contains layout.structName then
              (sList, sMap)
            else
              (layout :: sList, sMap.insert layout.structName layout)
        | none => (sList, sMap)

  -- 5. Evaluate all `constant` declarations across all AST sources
  let constMap : Std.HashMap Nat Word :=
    (astIdx.idsOfNodeType "VariableDeclaration").foldl (init := {}) fun acc vid =>
      match astIdx.findById? vid with
      | some vNode =>
          let mutab := (jsonStrField? vNode "mutability").getD ""
          let isConst := jsonBoolField vNode "constant" false || mutab == "constant"
          if !isConst then acc
          else
            match jsonField? vNode "value" >>=
                evalConstExpr? 24 astIdx enumMaxMap udvtMap structNameMap enumMemberMap with
            | some w => acc.insert vid w
            | none => acc
      | none => acc

  -- 6. Collect `immutable` declarations across `linearizedBaseContracts` (base-to-derived)
  let (revImms, immutableSet, _) :=
    baseNodes.reverse.foldl (init := ([], ({} : Std.HashMap Nat (String × SolType)), ([] : List String)))
      fun st bn =>
        (jsonArrField bn "nodes").foldl (init := st) fun (iList, iMap, seenNames) sub =>
          if astNodeType? sub == some "VariableDeclaration" &&
              jsonStrField? sub "mutability" == some "immutable" then
            let nm := (astNodeName? sub).getD ""
            let tid := nodeTypeId sub
            let ty := effectiveLeafType tid (reifyNodeType sub enumMaxMap udvtMap structNameMap)
            let iMap' :=
              match astNodeId? sub with
              | some vid => iMap.insert vid (nm, ty)
              | none => iMap
            if nm.isEmpty || seenNames.contains nm then
              (iList, iMap', seenNames)
            else
              ({ name := nm, ty := ty } :: iList, iMap', nm :: seenNames)
          else
            (iList, iMap, seenNames)

  -- 7. Collect `ErrorDefinition`s (deduplicated by error name)
  let orderedErrorIds : List Nat :=
    let fromBases := baseNodes.flatMap fun bn =>
      (jsonArrField bn "nodes").toList.filterMap fun sub =>
        if astNodeType? sub == some "ErrorDefinition" then astNodeId? sub else none
    fromBases ++ (astIdx.idsOfNodeType "ErrorDefinition").toList
  let (revErrors, _) :=
    orderedErrorIds.foldl (init := ([], ([] : List String))) fun (eList, seen) eid =>
      match astIdx.findByIdWithNodeType? "ErrorDefinition" eid with
      | some eNode =>
          let eName := (astNodeName? eNode).getD ""
          if eName.isEmpty || seen.contains eName then (eList, seen)
          else
            let pNodes := jsonArrField ((jsonField? eNode "parameters").getD Json.null) "parameters"
            let pTys := pNodes.toList.map fun p =>
              let pTid := nodeTypeId p
              let sTy := reifyNodeType p enumMaxMap udvtMap structNameMap
              solTypeToParamType pTid sTy
            ({ name := eName, params := pTys } :: eList, eName :: seen)
      | none => (eList, seen)

  -- 8. Resolve functions & modifiers across `linearizedBaseContracts` (most-derived wins!)
  let stateVarMap :=
    buildTopStateVarMap json contractName baseNodes astIdx enumMaxMap udvtMap structNameMap

  -- Build selector map across all FunctionDefinitions (for `.selector` expressions)
  let selectorMap : Std.HashMap Nat Nat :=
    (astIdx.idsOfNodeType "FunctionDefinition").foldl (init := {}) fun acc fid =>
      match astIdx.findById? fid >>= (jsonStrField? · "functionSelector") >>= parseHexNat? with
      | some sel => acc.insert fid sel
      | none => acc

  -- Select winning `ModifierDefinition`s (most-derived first)
  let (selectedModNodes, _) :=
    baseNodes.foldl (init := ([], ([] : List String))) fun (mAcc, seenMods) bn =>
      (jsonArrField bn "nodes").foldl (init := (mAcc, seenMods)) fun (acc, seen) sub =>
        if astNodeType? sub != some "ModifierDefinition" then (acc, seen)
        else
          let mName := (astNodeName? sub).getD ""
          let hasBody := (jsonField? sub "body").any (!·.isNull)
          if mName.isEmpty || !hasBody || seen.contains mName then (acc, seen)
          else (acc ++ [sub], mName :: seen)

  -- Select winning `FunctionDefinition`s (`kind == "function" | "receive" | "fallback"`, implemented)
  let fnSigKey (fnNode : Json) : String × List String :=
    let kind := (jsonStrField? fnNode "kind").getD "function"
    let rawName := (astNodeName? fnNode).getD ""
    let effName := if rawName.isEmpty then kind else rawName
    let pTids := (jsonArrField ((jsonField? fnNode "parameters").getD Json.null) "parameters").toList.map nodeTypeId
    (effName, pTids)

  let (primaryFns, overriddenFns, _) :=
    baseNodes.foldl (init := ([], [], ([] : List (String × List String))))
      fun st bn =>
        let ownerName := (astNodeName? bn).getD "Base"
        (jsonArrField bn "nodes").foldl (init := st) fun (winAcc, ovAcc, seenSigs) sub =>
          if astNodeType? sub != some "FunctionDefinition" then (winAcc, ovAcc, seenSigs)
          else
            let kind := (jsonStrField? sub "kind").getD "function"
            let impl := jsonBoolField sub "implemented" false && (jsonField? sub "body").any (!·.isNull)
            if !impl || kind == "constructor" then (winAcc, ovAcc, seenSigs)
            else
              let sig := fnSigKey sub
              if seenSigs.contains sig then
                (winAcc, ovAcc ++ [(ownerName, sub)], seenSigs)
              else
                (winAcc ++ [(ownerName, sub)], ovAcc, sig :: seenSigs)

  -- Transitively include overridden base implementations that are explicitly called via `super.<fn>`
  let rec collectNeededSuperFns : Nat → List (String × Json) → List Nat → List (String × Json)
    | 0, chosen, _ => chosen
    | fuel + 1, chosen, prevIds =>
        let superIds :=
          (chosen.flatMap fun (_, fnNode) => collectSuperCalledIds 256 fnNode) ++
          (selectedModNodes.flatMap (collectSuperCalledIds 256))
        let newlyNeeded := overriddenFns.filter fun (_, fnNode) =>
          match astNodeId? fnNode with
          | some fid => superIds.contains fid && !prevIds.contains fid
          | none => false
        if newlyNeeded.isEmpty then chosen
        else
          let nextIds := prevIds ++ newlyNeeded.filterMap (astNodeId? ·.2)
          collectNeededSuperFns fuel (chosen ++ newlyNeeded) nextIds

  let chainFns := collectNeededSuperFns 16 primaryFns (primaryFns.filterMap (astNodeId? ·.2))
  let primaryIds : List Nat := primaryFns.filterMap (astNodeId? ·.2)

  -- Transitively include the internal library functions and free functions that the
  -- chosen functions and modifiers reference, so that calls to them reify as
  -- `SolExpr.internalCall` (resolved by `referencedDeclaration`, hence overload-exact).
  let rec collectOutsideFns : Nat → List (String × Json) → List (String × Json) →
      List Nat → List (String × Json)
    | 0, _, acc, _ => acc
    | fuel + 1, frontier, acc, seen =>
        let refs :=
          (frontier.flatMap fun (_, fnNode) => collectReferencedDeclIds 256 fnNode)
        let (fresh, seen') :=
          refs.foldl (init := (([] : List (String × Json)), seen)) fun (fr, sn) fid =>
            if sn.contains fid then (fr, sn)
            else
              match inlinableOutsideFn? astIdx fid with
              | some entry => (fr ++ [entry], fid :: sn)
              | none => (fr, sn)
        if fresh.isEmpty then acc
        else collectOutsideFns fuel fresh (acc ++ fresh) seen'
  let modRoots : List (String × Json) := selectedModNodes.map fun m => ("", m)
  let allChosenFns :=
    collectOutsideFns 64 (chainFns ++ modRoots) chainFns
      (chainFns.filterMap (astNodeId? ·.2))

  -- Assign unique `SolFunction.name`s (preserving exact names for primary functions, disambiguating
  -- overloaded internal functions and `super` base functions)
  let (namedChosenFns, internalFnMap, _) :=
    allChosenFns.foldl
      (init := ([], ({} : Std.HashMap Nat (String × List SolType)), ([] : List String)))
      fun (acc, fnMap, usedNames) (ownerName, fnNode) =>
        let fid := (astNodeId? fnNode).getD 0
        let kind := (jsonStrField? fnNode "kind").getD "function"
        let rawName := (astNodeName? fnNode).getD ""
        let baseName := if rawName.isEmpty then kind else rawName
        let isPrimary := primaryIds.contains fid
        let pCount := (jsonArrField ((jsonField? fnNode "parameters").getD Json.null) "parameters").size
        let candidate1 := if isPrimary then baseName else s!"{ownerName}__{baseName}"
        let resolvedName :=
          if !usedNames.contains candidate1 then candidate1
          else
            let candidate2 := s!"{candidate1}__{pCount}"
            if !usedNames.contains candidate2 then candidate2
            else s!"{candidate1}__{fid}"
        let rps := jsonArrField ((jsonField? fnNode "returnParameters").getD Json.null) "parameters"
        let retTys := rps.toList.map fun rp =>
          effectiveLeafType (nodeTypeId rp) (reifyNodeType rp enumMaxMap udvtMap structNameMap)
        (acc ++ [(resolvedName, isPrimary, fnNode)],
         fnMap.insert fid (resolvedName, retTys),
         resolvedName :: usedNames)

  -- Detect 0-arg constant helper functions and ERC-7201 storage getters
  let constFnMap : Std.HashMap Nat Word :=
    namedChosenFns.foldl (init := {}) fun acc (_, _, fnNode) =>
      match astNodeId? fnNode,
            matchZeroArgConstGetter? fnNode astIdx enumMaxMap udvtMap structNameMap enumMemberMap constMap with
      | some fid, some w => acc.insert fid w
      | _, _ => acc

  let erc7201GetterMap : Std.HashMap Nat (Word × String) :=
    namedChosenFns.foldl (init := {}) fun acc (_, _, fnNode) =>
      match astNodeId? fnNode,
            matchErc7201GetterFn? fnNode enumMaxMap udvtMap structNameMap constMap constFnMap with
      | some fid, some info => acc.insert fid info
      | _, _ => acc

  let ctx : ReifyCtx :=
    { astIdx := astIdx
      enumMaxMap := enumMaxMap
      udvtMap := udvtMap
      structNameMap := structNameMap
      structLayouts := structLayouts
      enumMemberMap := enumMemberMap
      constMap := constMap
      immutableSet := immutableSet
      stateVarMap := stateVarMap
      erc7201GetterMap := erc7201GetterMap
      constFnMap := constFnMap
      internalFnMap := internalFnMap
      selectorMap := selectorMap }

  -- 9. Reify `ModifierDefinition`s
  let reifiedModifiers : List SolModifier :=
    selectedModNodes.map fun mNode =>
      let mName := (astNodeName? mNode).getD ""
      let params := reifyParamList ctx (jsonField? mNode "parameters")
      let initScope := params.foldl (fun sc p => sc.bindLocal p.name p.ty) {}
      let bodyStmts :=
        match jsonField? mNode "body" with
        | some bNode =>
            if astNodeType? bNode == some "Block" then
              (reifyStmtList 512 ctx initScope false ((jsonArrField bNode "statements").toList)).1
            else
              (reifyStmt 512 ctx initScope false bNode).1
        | none => []
      { name := mName, params := params, body := bodyStmts }

  let knownModNames : List String := reifiedModifiers.map (·.name)

  -- 10. Reify `FunctionDefinition`s
  let reifiedFunctions : List SolFunction :=
    namedChosenFns.map fun (resolvedName, isPrimary, fnNode) =>
      let visStr := (jsonStrField? fnNode "visibility").getD "public"
      let vis := if isPrimary then reifyVisibility visStr else .internal_
      let selOpt : Option Nat :=
        if isPrimary then
          jsonStrField? fnNode "functionSelector" >>= parseHexNat?
        else none
      let mutab := (jsonStrField? fnNode "stateMutability").getD "nonpayable"
      let params := reifyParamList ctx (jsonField? fnNode "parameters")
      let returns := reifyParamList ctx (jsonField? fnNode "returnParameters")
      let initScope :=
        (params ++ returns).foldl (fun sc p => sc.bindLocal p.name p.ty) {}
      -- Reify modifier invocations (skipping base constructor invocations)
      let (modPreStmts, scAfterMods, modCalls) :=
        (jsonArrField fnNode "modifiers").foldl (init := ([], initScope, ([] : List SolModifierCall)))
          fun (pAcc, scAcc, mAcc) mInv =>
            let mKind := (jsonStrField? mInv "kind").getD "modifierInvocation"
            let mCallee := (jsonField? mInv "modifierName").getD Json.null
            let rawModName :=
              (astNodeName? mCallee).getD
                (((jsonStrField? mCallee "name").getD "").splitOn "." |>.getLastD "")
            if mKind != "modifierInvocation" || !knownModNames.contains rawModName then
              (pAcc, scAcc, mAcc)
            else
              let mArgsJson := (jsonArrField mInv "arguments").toList
              let (preM, scNext, argEs) := reifyExprList 512 ctx scAcc false mArgsJson
              (pAcc ++ preM, scNext, mAcc ++ [{ modName := rawModName, args := argEs }])
      let bodyStmts :=
        match jsonField? fnNode "body" with
        | some bNode =>
            if astNodeType? bNode == some "Block" then
              (reifyStmtList 512 ctx scAfterMods false ((jsonArrField bNode "statements").toList)).1
            else
              (reifyStmt 512 ctx scAfterMods false bNode).1
        | none => []
      let fnRaw : SolFunction :=
      { name := resolvedName
        selector := selOpt
        visibility := vis
        isPayable := mutab == "payable"
        isView := mutab == "view"
        isPure := mutab == "pure"
        params := params
        returns := returns
        modifiers := modCalls
        body := modPreStmts ++ bodyStmts }
      if (vis == .internal_ || vis == .private_) && modCalls.isEmpty then
        normalizeTrailingReturn fnRaw
      else fnRaw

  let solcVer := detectSolcVersion astIdx
  pure
    { name := contractName
      solcVersion := solcVer
      structs := revStructs.reverse
      errors := revErrors.reverse
      immutables := revImms.reverse
      modifiers := reifiedModifiers
      functions := reifiedFunctions }

/-- Read a `solc 0.8.35 --standard-json` output file from disk and reify `contractName`. -/
def reifyStandardJsonFile (path : System.FilePath) (contractName : String) :
    IO (Except String SolContract) := do
  let raw ← IO.FS.readFile path
  match Lean.Json.parse raw with
  | .error err => pure (.error s!"JSON parse error in {path}: {err}")
  | .ok json => pure (reifyStandardJson json contractName)

/-! ## 8. Standalone Lean 4 `SolContract` Pretty-Printer (`renderSolContractLean`) -/

private def renderStr (s : String) : String :=
  s.quote

private def renderWord (w : Word) : String :=
  s!"(Word.ofNatModulo {w.val})"

private def renderPackedOpt : Option PackedBits → String
  | none => "none"
  | some pb => s!"(some \{ offset := {pb.offset}, width := {pb.width} })"

private def renderSolType : SolType → String
  | .uintN b => s!"(.uintN {b})"
  | .intN b => s!"(.intN {b})"
  | .address => ".address"
  | .bool => ".bool"
  | .bytesN n => s!"(.bytesN {n})"
  | .enumTy m => s!"(.enumTy {m})"
  | .udvt nm u => s!"(.udvt {renderStr nm} {renderSolType u})"
  | .storagePtr sn => s!"(.storagePtr {renderStr sn})"
  | .opaqueDynamic ts => s!"(.opaqueDynamic {renderStr ts})"

private def renderParamType : ParamType → String
  | .uint256 => ".uint256"
  | .int256 => ".int256"
  | .uint8 => ".uint8"
  | .uint16 => ".uint16"
  | .uintN b => s!"(.uintN {b})"
  | .intN b => s!"(.intN {b})"
  | .bytesN n => s!"(.bytesN {n})"
  | .address => ".address"
  | .bool => ".bool"
  | .bytes32 => ".bytes32"
  | .string => ".string"
  | .bytes => ".bytes"
  | .tuple ts => s!"(.tuple [{String.intercalate ", " (ts.map renderParamType)}])"
  | .array t => s!"(.array {renderParamType t})"
  | .fixedArray t sz => s!"(.fixedArray {renderParamType t} {sz})"
  | .adt nm mf => s!"(.adt {renderStr nm} {mf})"
  | .newtypeOf nm b => s!"(.newtypeOf {renderStr nm} {renderParamType b})"

private def renderEnvVar : SolEnvVar → String
  | .msgSender => ".msgSender"
  | .msgValue => ".msgValue"
  | .thisAddress => ".thisAddress"
  | .txOrigin => ".txOrigin"
  | .blockTimestamp => ".blockTimestamp"
  | .blockNumber => ".blockNumber"
  | .chainId => ".chainId"
  | .baseFee => ".baseFee"
  | .gasPrice => ".gasPrice"
  | .selfBalance => ".selfBalance"

private def renderUnOp : SolUnOp → String
  | .neg => ".neg"
  | .bitNot => ".bitNot"
  | .logNot => ".logNot"

private def renderBinOp : SolBinOp → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .div => ".div" | .mod => ".mod"
  | .exp => ".exp" | .bitAnd => ".bitAnd" | .bitOr => ".bitOr" | .bitXor => ".bitXor"
  | .shl => ".shl" | .shr => ".shr" | .eq => ".eq" | .neq => ".neq"
  | .lt => ".lt" | .le => ".le" | .gt => ".gt" | .ge => ".ge"
  | .logAnd => ".logAnd" | .logOr => ".logOr"

private def renderAssumedCategory : AssumedCategory → String
  | .inlineAssembly => ".inlineAssembly"
  | .externalCall => ".externalCall"
  | .dynamicAbi => ".dynamicAbi"
  | .loop => ".loop"
  | .unresolvedInternalCall => ".unresolvedInternalCall"

private def renderProofStatus : Compiler.ProofStatus → String
  | .proved => ".proved"
  | .assumed => ".assumed"
  | .unchecked => ".unchecked"

private def renderAssumedTag (t : AssumedTag) : String :=
  s!"\{ id := {renderStr t.id}, category := {renderAssumedCategory t.category}, solcNodeId := {t.solcNodeId}, status := {renderProofStatus t.status} }"

mutual

private def renderSolExpr : SolExpr → String
  | .lit val ty => s!"(.lit {renderWord val} {renderSolType ty})"
  | .var nm ty => s!"(.var {renderStr nm} {renderSolType ty})"
  | .immutable nm ty => s!"(.immutable {renderStr nm} {renderSolType ty})"
  | .env v => s!"(.env {renderEnvVar v})"
  | .erc7201Root w sn => s!"(.erc7201Root {renderWord w} {renderStr sn})"
  | .topSlot w ty => s!"(.topSlot {renderWord w} {renderSolType ty})"
  | .mapIndex b k kt vt =>
      s!"(.mapIndex {renderSolExpr b} {renderSolExpr k} {renderSolType kt} {renderSolType vt})"
  | .structFieldSlot b off ty =>
      s!"(.structFieldSlot {renderSolExpr b} {off} {renderSolType ty})"
  | .storageRead s pk ty =>
      s!"(.storageRead {renderSolExpr s} {renderPackedOpt pk} {renderSolType ty})"
  | .unOp op ty chk a =>
      s!"(.unOp {renderUnOp op} {renderSolType ty} {chk} {renderSolExpr a})"
  | .binOp op ty chk l r =>
      s!"(.binOp {renderBinOp op} {renderSolType ty} {chk} {renderSolExpr l} {renderSolExpr r})"
  | .cast f t a =>
      s!"(.cast {renderSolType f} {renderSolType t} {renderSolExpr a})"
  | .cond c t f =>
      s!"(.cond {renderSolExpr c} {renderSolExpr t} {renderSolExpr f})"
  | .internalCall cal args rts =>
      s!"(.internalCall {renderStr cal} [{renderSolExprList args}] [{String.intercalate ", " (rts.map renderSolType)}])"
  | .assumedExpr tag args rts =>
      s!"(.assumedExpr {renderAssumedTag tag} [{renderSolExprList args}] [{String.intercalate ", " (rts.map renderSolType)}])"

private def renderSolExprList : List SolExpr → String
  | [] => ""
  | [e] => renderSolExpr e
  | e :: rest => s!"{renderSolExpr e}, {renderSolExprList rest}"

end

mutual

private def renderSolStmt (ind : String) : SolStmt → String
  | .skip => s!"{ind}.skip"
  | .placeholder => s!"{ind}.placeholder"
  | .block ss =>
      if ss.isEmpty then s!"{ind}(.block [])"
      else s!"{ind}(.block [\n{renderSolStmtList (ind ++ "  ") ss}\n{ind}])"
  | .uncheckedBlock ss =>
      if ss.isEmpty then s!"{ind}(.uncheckedBlock [])"
      else s!"{ind}(.uncheckedBlock [\n{renderSolStmtList (ind ++ "  ") ss}\n{ind}])"
  | .declLocal nm ty none =>
      s!"{ind}(.declLocal {renderStr nm} {renderSolType ty} none)"
  | .declLocal nm ty (some e) =>
      s!"{ind}(.declLocal {renderStr nm} {renderSolType ty} (some {renderSolExpr e}))"
  | .assignLocal nm ty e =>
      s!"{ind}(.assignLocal {renderStr nm} {renderSolType ty} {renderSolExpr e})"
  | .assignTuple nms e =>
      let ns := nms.map fun | none => "none" | some s => s!"(some {renderStr s})"
      s!"{ind}(.assignTuple [{String.intercalate ", " ns}] {renderSolExpr e})"
  | .storageWrite s pk ty v =>
      s!"{ind}(.storageWrite {renderSolExpr s} {renderPackedOpt pk} {renderSolType ty} {renderSolExpr v})"
  | .ifStmt c t f =>
      let tStr := if t.isEmpty then "[]" else s!"[\n{renderSolStmtList (ind ++ "  ") t}\n{ind}]"
      let fStr := if f.isEmpty then "[]" else s!"[\n{renderSolStmtList (ind ++ "  ") f}\n{ind}]"
      s!"{ind}(.ifStmt {renderSolExpr c} {tStr} {fStr})"
  | .reqString c msg =>
      s!"{ind}(.reqString {renderSolExpr c} {renderStr msg})"
  | .reqEmpty c =>
      s!"{ind}(.reqEmpty {renderSolExpr c})"
  | .reqError c en args =>
      s!"{ind}(.reqError {renderSolExpr c} {renderStr en} [{renderSolExprList args}])"
  | .revertError en args =>
      s!"{ind}(.revertError {renderStr en} [{renderSolExprList args}])"
  | .assertStmt c =>
      s!"{ind}(.assertStmt {renderSolExpr c})"
  | .emitEvent ev args =>
      s!"{ind}(.emitEvent {renderStr ev} [{renderSolExprList args}])"
  | .exprStmt e =>
      s!"{ind}(.exprStmt {renderSolExpr e})"
  | .returnStmts vs =>
      s!"{ind}(.returnStmts [{renderSolExprList vs}])"
  | .assumedStmt tag args outs =>
      let os := outs.map renderStr
      s!"{ind}(.assumedStmt {renderAssumedTag tag} [{renderSolExprList args}] [{String.intercalate ", " os}])"
  | .extCall outs spec t args =>
      let os := outs.map renderStr
      let tys (xs : List SolType) := String.intercalate ", " (xs.map renderSolType)
      let sp := s!"\{ selector := {spec.selector}, argTys := [{tys spec.argTys}], retTys := [{tys spec.retTys}], isStatic := {spec.isStatic} }"
      s!"{ind}(.extCall [{String.intercalate ", " os}] {sp} {renderSolExpr t} [{renderSolExprList args}])"

private def renderSolStmtList (ind : String) : List SolStmt → String
  | [] => ""
  | [s] => renderSolStmt ind s
  | s :: rest => s!"{renderSolStmt ind s},\n{renderSolStmtList ind rest}"

end

private def renderSolVisibility : SolVisibility → String
  | .external_ => ".external_"
  | .public_ => ".public_"
  | .internal_ => ".internal_"
  | .private_ => ".private_"

private def renderSolParam (p : SolParam) : String :=
  s!"\{ name := {renderStr p.name}, ty := {renderSolType p.ty} }"

/-- Pretty-print a reified `SolContract` as a standalone Lean 4 `def` file for Stage 4/5. -/
def renderSolContractLean (c : SolContract) (defName : String) : String :=
  let structsStr :=
    c.structs.map fun s =>
      let mems := s.members.map fun m =>
        s!"      \{ memberName := {renderStr m.memberName}, ty := {renderSolType m.ty}, wordOffset := {m.wordOffset}, packed := {renderPackedOpt m.packed} }"
      s!"    \{ structName := {renderStr s.structName}\n      members := [\n{String.intercalate ",\n" mems}\n      ] }"
  let errorsStr :=
    c.errors.map fun e =>
      s!"    \{ name := {renderStr e.name}, params := [{String.intercalate ", " (e.params.map renderParamType)}] }"
  let immsStr := c.immutables.map fun p => s!"    {renderSolParam p}"
  let modsStr :=
    c.modifiers.map fun m =>
      let ps := String.intercalate ", " (m.params.map renderSolParam)
      let bStr := if m.body.isEmpty then "[]" else s!"[\n{renderSolStmtList "        " m.body}\n      ]"
      s!"    \{ name := {renderStr m.name}\n      params := [{ps}]\n      body := {bStr} }"
  let fnsStr :=
    c.functions.map fun f =>
      let selStr := match f.selector with | none => "none" | some n => s!"(some {n})"
      let ps := String.intercalate ", " (f.params.map renderSolParam)
      let rs := String.intercalate ", " (f.returns.map renderSolParam)
      let mcs := f.modifiers.map fun mc =>
        s!"\{ modName := {renderStr mc.modName}, args := [{renderSolExprList mc.args}] }"
      let bStr := if f.body.isEmpty then "[]" else s!"[\n{renderSolStmtList "        " f.body}\n      ]"
      s!"    \{ name := {renderStr f.name}\n      selector := {selStr}\n      visibility := {renderSolVisibility f.visibility}\n      isPayable := {f.isPayable}\n      isView := {f.isView}\n      isPure := {f.isPure}\n      params := [{ps}]\n      returns := [{rs}]\n      modifiers := [{String.intercalate ", " mcs}]\n      body := {bStr} }"
  String.intercalate "\n"
    [ "import Compiler.Proofs.SolidityImport.SolAST.Syntax"
    , ""
    , "set_option autoImplicit false"
    , ""
    , "open Compiler.Proofs.SolidityImport.Solcore.Core (Word)"
    , "open Compiler.Proofs.SolidityImport.SolAST"
    , ""
    , s!"def {defName} : SolContract :="
    , s!"  \{ name := {renderStr c.name}"
    , s!"    solcVersion := {renderStr c.solcVersion}"
    , s!"    structs := [\n{String.intercalate ",\n" structsStr}\n    ]"
    , s!"    errors := [\n{String.intercalate ",\n" errorsStr}\n    ]"
    , s!"    immutables := [\n{String.intercalate ",\n" immsStr}\n    ]"
    , s!"    modifiers := [\n{String.intercalate ",\n" modsStr}\n    ]"
    , s!"    functions := [\n{String.intercalate ",\n" fnsStr}\n    ] }"
    , "" ]

end Compiler.Proofs.SolidityImport.SolAST.ReifyJson
