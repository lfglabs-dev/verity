import VeritySolidCore.Direct.Bytes.CallTransport
import VeritySolidCore.Direct.ErrorLemmas

/-!
# External code size, custom errors, and `Panic.panic` encodings (`ExtCodeAndErrors`)

Model-side and cross-semantics rules for:
- `Compiler.ECM.SolidityExtCodeSize` ECM (`exec_extCodeSize_ecm`) and `Expr.extcodesize` under
  explicit `CodeChannelAgrees`, matched against SolidCore's `State.envAccountHasCode` under
  `WorldRel`.
- Custom-error revert encodings (`ErrorAgrees` and `ABI.Contract.encodeRevertData?`) for 0-arg,
  1-arg `address`/`uint256`, and arbitrary multi-word scalar (`uint256`/`address`/`bool`) custom
  errors under explicit 4-byte Keccak selector hypotheses.
- `Panic.panic(code)` revert-byte agreement (`0x4e487b71 ‖ w32 code`) for both `RevertData.panic`
  and `RevertData.raw` (`revertBytes`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Bridge
open Verity.Core
open EvmCompiler.Simulation (OpenWorld)

/-! ## `solidityExtCodeSize` ECM, `Expr.extcodesize`, and `envAccountHasCode` -/

/-- Explicit consistency hypothesis between the model's two code channels (`ContractState.codeSize`
    used by `Expr.extcodesize` and `ContractState.accountWorld` used by the `solidityExtCodeSize`
    ECM). -/
def CodeChannelAgrees (w : Verity.ContractState) : Prop :=
  ∀ a : Nat, a < 2 ^ 160 →
    (w.codeSize a).val = (w.accountWorld (Verity.Core.Address.ofNat a)).code.length

/-- Helper: `Compiler.ECM.SolidityExtCodeSize.module` is reflexive under `==`. -/
private theorem extCodeSize_mod_beq (rv : String) :
    (Compiler.ECM.SolidityExtCodeSize.module rv ==
      Compiler.ECM.SolidityExtCodeSize.module rv) = true := by
  simp [BEq.beq, Compiler.ECM.SolidityExtCodeSize.module, List.beq]
  exact ⟨beq_self_eq_true (some (Compiler.ECM.ByteTransport.extCodeSize rv)),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Executing `Stmt.ecm (SolidityExtCodeSize.module rv) [targetExpr]` binds `rv` to the
    account's code length in `st.world.accountWorld`. -/
theorem exec_extCodeSize_ecm {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {rv : String} {targetExpr : Compiler.CompilationModel.Expr} {a : Nat}
    (ht : evalExpr oracle fields st targetExpr = some a) :
    execStmt oracle fields st (.ecm (Compiler.ECM.SolidityExtCodeSize.module rv) [targetExpr]) =
      .continue { st with
        bindings := bindValue st.bindings rv
          (st.world.accountWorld (Verity.Core.Address.ofNat a)).code.length } := by
  have hlist : evalExprList oracle fields st [targetExpr] = some [a] := by
    simp [evalExprList, ht]
  unfold execStmt
  change (match executeByteExtCodeSize oracle fields st
      (Compiler.ECM.SolidityExtCodeSize.module rv) rv [targetExpr] with
      | .ok outcome => outcome | .error _ => .revert) = _
  simp [executeByteExtCodeSize, extCodeSize_mod_beq, hlist, DenoteExternalCode.extCodeSize,
    bind, Except.bind, pure, Except.pure]

/-- Evaluating `Expr.extcodesize` agrees with `accountWorld.code.length` under
    `CodeChannelAgrees`. -/
theorem eval_extcodesize_agrees {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {targetExpr : Compiler.CompilationModel.Expr} {a : Nat}
    (ht : evalExpr oracle fields st targetExpr = some a)
    (ha : a < 2 ^ 160) (hch : CodeChannelAgrees st.world) :
    evalExpr oracle fields st (.extcodesize targetExpr) =
      some (st.world.accountWorld (Verity.Core.Address.ofNat a)).code.length := by
  unfold evalExpr
  rw [ht]
  have hmod : a % Compiler.Constants.addressModulus = a := by
    have : Compiler.Constants.addressModulus = 2 ^ 160 := by decide
    rw [this]; exact Nat.mod_eq_of_lt ha
  change some (st.world.codeSize (a % Compiler.Constants.addressModulus)).val = _
  rw [hmod, hch a ha]

private theorem byteArray_toList_loop_eq (ba : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop ba i r = r.reverse ++ ba.data.toList.drop i := by
  unfold ByteArray.toList.loop
  split
  · rename_i h
    have hi : i < ba.data.size := h
    rw [byteArray_toList_loop_eq ba (i + 1) (ba.get! i :: r)]
    have hget : ba.get! i = ba.data.toList[i]'(by simpa using hi) := by
      change ba.data[i]! = ba.data.toList[i]'(by simpa using hi)
      rw [getElem!_pos (c := ba.data) (i := i) hi]; rfl
    rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.getElem_cons_drop]
  · rename_i h
    have hge : ba.data.toList.length ≤ i := by
      have : ba.size = ba.data.toList.length := Array.size_eq_length_toList
      omega
    rw [List.drop_of_length_le hge, List.append_nil]
termination_by ba.data.size - i

/-- `ByteArray.toList` equals `ba.data.toList`. -/
theorem byteArray_toList_eq (ba : ByteArray) : ba.toList = ba.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq ba 0 []

/-- `byteArrayToBytes ba` equals `ba.data.toList.map UInt8.toNat`. -/
theorem byteArrayToBytes_eq (ba : ByteArray) :
    byteArrayToBytes ba = ba.data.toList.map UInt8.toNat := by
  simp [byteArrayToBytes, byteArray_toList_eq]

/-- Under `WorldRel` on an adopted `OpenWorld`, SolidCore's `envAccountHasCode` agrees with
    non-emptiness of `w.accountWorld (Address.ofNat a).code`. -/
theorem envAccountHasCode_of_worldRel_adopted {w : Verity.ContractState} {ow : OpenWorld}
    {ctx : Context} {cs : State} {a : Nat}
    (henv : cs.envWorld? = some ow) (hrel : WorldRel ctx.self w ow) (ha : a < 2 ^ 160) :
    cs.envAccountHasCode ctx a =
      decide (0 < (w.accountWorld (Verity.Core.Address.ofNat a)).code.length) := by
  obtain ⟨_, hcodeFn⟩ := hrel
  have hcode := hcodeFn a ha
  unfold State.envAccountHasCode State.envAccountCode State.envAccount?
  rw [henv]
  change (!(match ow.accounts.get? (wordToAddress a) with
    | some account => byteArrayToBytes account.codeBytes
    | none => []).isEmpty) = _
  cases hget : ow.accounts.get? (wordToAddress a) with
  | none =>
      simp only [hget, Option.getD_none] at hcode
      have hnil : (w.accountWorld (Verity.Core.Address.ofNat a)).code = [] := by
        have hlen := congrArg List.length hcode
        simp [default] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      simp [hnil]
  | some acct =>
      simp only [hget, Option.getD_some] at hcode
      simp only [byteArrayToBytes_eq, hcode]
      cases (w.accountWorld (Verity.Core.Address.ofNat a)).code <;> simp

/-- Pre-adoption (`cs.envWorld? = none`), `envAccountHasCode` agrees with `accountWorld.code`
    when `ctx.accountCodes` matches `w.accountWorld`. -/
theorem envAccountHasCode_of_seed {w : Verity.ContractState} {ctx : Context} {cs : State} {a : Nat}
    (henv : cs.envWorld? = none)
    (hseed : SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
      (w.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val) :
    cs.envAccountHasCode ctx a =
      decide (0 < (w.accountWorld (Verity.Core.Address.ofNat a)).code.length) := by
  unfold State.envAccountHasCode State.envAccountCode
  rw [henv, hseed]
  cases (w.accountWorld (Verity.Core.Address.ofNat a)).code <;> simp

/-! ## Scalar custom-error revert encodings (`ErrorAgrees` and `encodeRevertData?`) -/

/-- Supported scalar field kinds for custom errors (`uint256`, `address`, `bool`). -/
inductive ErrorScalar where
  | uint256
  | address
  | bool
  deriving DecidableEq, Repr

/-- Model `ParamType` corresponding to an `ErrorScalar`. -/
def ErrorScalar.toParamType : ErrorScalar → ParamType
  | .uint256 => .uint256
  | .address => .address
  | .bool => .bool

/-- SolidCore `Ty` corresponding to an `ErrorScalar`. -/
def ErrorScalar.toTy : ErrorScalar → Ty
  | .uint256 => .uint256
  | .address => .address
  | .bool => .bool

/-- Bit width of an `ErrorScalar`. -/
def ErrorScalar.bits : ErrorScalar → Nat
  | .uint256 => 256
  | .address => 160
  | .bool => 1

/-- Canonical ABI type string of an `ErrorScalar`. -/
def ErrorScalar.typeName : ErrorScalar → String
  | .uint256 => "uint256"
  | .address => "address"
  | .bool => "bool"

/-- Canonical error signature `name(t₁,t₂,...)` for a list of `ErrorScalar`s. -/
def scalarErrorSig (name : String) (ks : List ErrorScalar) : String :=
  name ++ "(" ++ String.intercalate "," (ks.map ErrorScalar.typeName) ++ ")"

/-- `ABI.wordToBytesBE` coincides with `Source.wordToBytesBE`. -/
theorem abi_wordToBytesBE_eq : ∀ (n v : Nat), ABI.wordToBytesBE n v = wordToBytesBE n v
  | 0, _ => rfl
  | n + 1, v => by simp [ABI.wordToBytesBE, wordToBytesBE, abi_wordToBytesBE_eq n]

/-- `ABI.encodeWord v` equals `w32 v` for `v < 2^256`. -/
theorem abi_encodeWord_eq_w32 {v : Nat} (hv : v < 2 ^ 256) : ABI.encodeWord v = w32 v := by
  simp [ABI.encodeWord, ABI.wordBytes, w32, SolidCore.Solidity.Source.wordBytes,
    abi_wordToBytesBE_eq, VeritySolidCore.Core.norm_of_lt hv]

private theorem mapM_scalarType : ∀ (ks : List ErrorScalar),
    (ks.map ErrorScalar.toParamType).mapM customErrorScalarType =
      some (ks.map ErrorScalar.typeName)
  | [] => rfl
  | k :: ks => by
      rw [List.map_cons, List.mapM_cons, mapM_scalarType ks]
      cases k <;> rfl

private theorem customErrorArgWord_scalar (k : ErrorScalar) {w : Nat} (hw : w < 2 ^ k.bits) :
    customErrorArgWord k.toParamType w = w := by
  cases k with
  | uint256 => exact Nat.mod_eq_of_lt hw
  | address =>
      have h160 : w < 2 ^ 160 := hw
      have hmask : Compiler.Constants.addressMask = 2 ^ 160 - 1 := by decide
      simp only [ErrorScalar.toParamType, customErrorArgWord]
      rw [Nat.mod_eq_of_lt (by omega : w < 2 ^ 256), hmask,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h160]
  | bool =>
      have h : w = 0 ∨ w = 1 := by simp [ErrorScalar.bits] at hw; omega
      rcases h with rfl | rfl <;> rfl

private theorem flatMap_zip_scalars : ∀ (ks : List ErrorScalar) (ws : List Nat),
    WordsFit (ks.map ErrorScalar.bits) ws →
    ((ks.map ErrorScalar.toParamType).zip ws).flatMap
      (fun pair => wordBytes (customErrorArgWord pair.1 pair.2)) = ws.flatMap wordBytes
  | [], [], _ => rfl
  | k :: ks, w :: ws, ⟨hw, hrest⟩ => by
      rw [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.flatMap_cons,
        customErrorArgWord_scalar k hw, flatMap_zip_scalars ks ws hrest]
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem abiEncode_scalars_aux : ∀ (ks : List ErrorScalar) (ws : List Nat) (o : Nat),
    WordsFit (ks.map ErrorScalar.bits) ws →
    ABI.encodeValuesAux? (ks.map ErrorScalar.toTy) (ws.map Value.word) o =
      some (ws.flatMap ABI.encodeWord, [], o)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
  | k :: ks, w :: ws, o, ⟨hw, hrest⟩ => by
      have ih := abiEncode_scalars_aux ks ws o hrest
      have hsc : ABI.encodeStaticValue? k.toTy (Value.word w) = some (ABI.encodeWord w) := by
        cases k with
        | uint256 => simp [ErrorScalar.toTy, ABI.encodeStaticValue?]
        | address =>
            have hn : SolidCore.Solidity.Shared.norm w <
                1461501637330902918203684832716283019655932542976 := by
              rw [VeritySolidCore.Core.norm_of_lt (by simp [ErrorScalar.bits] at hw; omega)]
              simp [ErrorScalar.bits] at hw; omega
            simp [ErrorScalar.toTy, ABI.encodeStaticValue?, ABI.addressFits, hn]
        | bool =>
            have h : w = 0 ∨ w = 1 := by simp [ErrorScalar.bits] at hw; omega
            rcases h with rfl | rfl <;>
              simp [ErrorScalar.toTy, ABI.encodeStaticValue?, wordEq,
                SolidCore.Solidity.Shared.norm, VeritySolidCore.Core.wordModulus_eq]
      have hd : ABI.Ty.isDynamicAbi k.toTy = false := by cases k <;> rfl
      simp [ABI.encodeValuesAux?, hd, hsc, ih, List.flatMap_cons]

private theorem abiHeadWords_scalars : ∀ (ks : List ErrorScalar),
    ABI.Ty.listAbiHeadWords? (ks.map ErrorScalar.toTy) = some ks.length
  | [] => rfl
  | k :: ks => by
      cases k <;> simp [ABI.Ty.listAbiHeadWords?, ABI.Ty.abiHeadWords?, ABI.Ty.isDynamicAbi,
        ABI.Ty.staticAbiHeadWords?, ErrorScalar.toTy, abiHeadWords_scalars ks, Nat.add_comm]

private theorem abiEncode_scalars (ks : List ErrorScalar) (ws : List Nat)
    (hfit : WordsFit (ks.map ErrorScalar.bits) ws) :
    ABI.encodeValues? (ks.map ErrorScalar.toTy) (ws.map Value.word) =
      some (ws.flatMap ABI.encodeWord) := by
  simp [ABI.encodeValues?, abiHeadWords_scalars ks, abiEncode_scalars_aux ks ws _ hfit]

/-- **General scalar custom-error agreement**: any custom error with `uint256`/`address`/`bool`
    fields agrees between the model and SolidCore given the 4-byte Keccak selector hypothesis. -/
theorem errorAgrees_scalars {X : DCtx} {name : String} {ks : List ErrorScalar} {sel : Nat}
    {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, ks.map ErrorScalar.toParamType⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d)
    (hsel : d.selector = sel) (hf : d.fields = ks.map ErrorScalar.toTy)
    (hSel : ErrorSelectorAgrees X.oracle (scalarErrorSig name ks) sel) :
    ErrorAgrees X name (ks.map ErrorScalar.bits) := by
  intro ws hfit
  have hlen : ks.length = ws.length := by
    clear hm hd hsel hf hSel
    induction ks generalizing ws with
    | nil => cases ws with | nil => rfl | cons _ _ => exact hfit.elim
    | cons k ks ih => cases ws with | nil => exact hfit.elim | cons w ws => simp [ih ws hfit.2]
  refine ⟨(wordBytes (oracleBytesHash X.oracle
      (scalarErrorSig name ks).toUTF8.data.toList)).take 4 ++ ws.flatMap wordBytes, ?_, ?_⟩
  · simp only [customErrorBytes, hm, List.length_map, hlen, bne_self_eq_false,
      Bool.false_eq_true, if_false, mapM_scalarType, flatMap_zip_scalars ks ws hfit,
      oracleBytesHash, scalarErrorSig, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · show ABI.Contract.encodeRevertData? X.P
      (RevertData.custom name (ws.map Value.word)).untagFixedBytes = _
    rw [untag_custom]
    simp only [ABI.Contract.encodeRevertData?, hd, hf, abiEncode_scalars ks ws hfit,
      bind, Option.bind]
    unfold ErrorSelectorAgrees at hSel
    have hb : ws.flatMap ABI.encodeWord = (ws.flatMap wordBytes).map UInt8.toNat := by
      rw [List.map_flatMap]
      exact List.flatMap_congr (fun w _ => encodeWord_wordBytes w)
    rw [hsel, ← hSel, hb, List.map_append]

/-- 0-arg custom-error agreement. -/
theorem errorAgrees_zero {X : DCtx} {name : String} {sel : Nat} {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, []⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d)
    (hsel : d.selector = sel) (hf : d.fields = [])
    (hSel : ErrorSelectorAgrees X.oracle (name ++ "()") sel) :
    ErrorAgrees X name [] := by
  have hsig : scalarErrorSig name [] = name ++ "()" := by
    unfold scalarErrorSig
    have h0 : String.intercalate "," ([] : List String) = "" := rfl
    rw [List.map_nil, h0, String.append_assoc, String.append_assoc]; rfl
  exact errorAgrees_scalars (ks := []) hm hd hsel hf (hsig ▸ hSel)

/-- 1-arg `address` custom-error agreement (e.g., `Unauthorized(address)`). -/
theorem errorAgrees_address {X : DCtx} {name : String} {sel : Nat} {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, [.address]⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d)
    (hsel : d.selector = sel) (hf : d.fields = [.address])
    (hSel : ErrorSelectorAgrees X.oracle (name ++ "(address)") sel) :
    ErrorAgrees X name [160] := by
  have hsig : scalarErrorSig name [.address] = name ++ "(address)" := by
    unfold scalarErrorSig
    have h1 : String.intercalate "," ["address"] = "address" := rfl
    rw [List.map_cons, List.map_nil, ErrorScalar.typeName, h1, String.append_assoc,
      String.append_assoc]; rfl
  exact errorAgrees_scalars (ks := [.address]) hm hd hsel hf (hsig ▸ hSel)

/-- 1-arg `uint256` custom-error agreement. -/
theorem errorAgrees_uint256 {X : DCtx} {name : String} {sel : Nat} {d : ErrorDecl}
    (hm : X.errs.filter (·.name == name) = [⟨name, [.uint256]⟩])
    (hd : ABI.Contract.findErrorDecl? X.P name = some d)
    (hsel : d.selector = sel) (hf : d.fields = [.uint256])
    (hSel : ErrorSelectorAgrees X.oracle (name ++ "(uint256)") sel) :
    ErrorAgrees X name [256] := by
  have hsig : scalarErrorSig name [.uint256] = name ++ "(uint256)" := by
    unfold scalarErrorSig
    have h1 : String.intercalate "," ["uint256"] = "uint256" := rfl
    rw [List.map_cons, List.map_nil, ErrorScalar.typeName, h1, String.append_assoc,
      String.append_assoc]; rfl
  exact errorAgrees_scalars (ks := [.uint256]) hm hd hsel hf (hsig ▸ hSel)

/-- Direct `ABI.Contract.encodeRevertData?` equation for a 1-arg `address` custom error. -/
theorem encodeRevertData_custom_address {P : Contract} {name : String} {d : ErrorDecl} {a : Nat}
    (hd : ABI.Contract.findErrorDecl? P name = some d) (hf : d.fields = [.address])
    (ha : a < 2 ^ 160) :
    ABI.Contract.encodeRevertData? P (RevertData.custom name [Value.word a]) =
      some (ABI.encodeSelector d.selector ++ w32 a) := by
  have h1 : ABI.encodeValues? [Ty.address] [Value.word a] = some (ABI.encodeWord a) := by
    simpa [ErrorScalar.toTy] using abiEncode_scalars [.address] [a] ⟨ha, trivial⟩
  have hw32 : ABI.encodeWord a = w32 a := abi_encodeWord_eq_w32 (by omega)
  simp only [ABI.Contract.encodeRevertData?, hd, hf, bind, Option.bind, h1, hw32]

/-! ## `Panic.panic(code)` revert-byte encodings (`0x4e487b71 ‖ w32 code`) -/

/-- Executing `Stmt.panicCode codeExpr` reverts with `panicBytes code`. -/
theorem exec_panicCode {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {codeExpr : Compiler.CompilationModel.Expr} {code : Nat}
    (hc : evalExpr oracle fields st codeExpr = some code) :
    execStmt oracle fields st (.panicCode codeExpr) = .revertWithData (panicBytes code) := by
  unfold execStmt; rw [hc]

/-- SolidCore's `RevertData.panic code` encodes to `wordToBytesBE 4 0x4e487b71 ++ w32 code`. -/
theorem encodeRevertData_panic (P : Contract) (code : Nat) (hc : code < 2 ^ 256) :
    ABI.Contract.encodeRevertData? P (RevertData.panic code) =
      some (wordToBytesBE 4 0x4e487b71 ++ w32 code) := by
  have h1 : ABI.encodeValues? [Ty.uint256] [Value.word code] = some (ABI.encodeWord code) := by
    simpa [ErrorScalar.toTy] using abiEncode_scalars [.uint256] [code] ⟨hc, trivial⟩
  have hw32 : ABI.encodeWord code = w32 code := abi_encodeWord_eq_w32 hc
  have hsel : ABI.encodeSelector ABI.panicSelector = wordToBytesBE 4 0x4e487b71 := by decide
  simp only [ABI.Contract.encodeRevertData?, h1, hw32, hsel]

/-- Model's `panicBytes code` mapped to `Nat` equals `wordToBytesBE 4 0x4e487b71 ++ w32 code`. -/
theorem panicBytes_map_toNat (code : Nat) (hc : code < 2 ^ 256) :
    (panicBytes code).map UInt8.toNat = wordToBytesBE 4 0x4e487b71 ++ w32 code := by
  have hsel : ([78, 72, 123, 113] : List UInt8).map UInt8.toNat =
      wordToBytesBE 4 0x4e487b71 := by decide
  have hw : (wordBytes code).map UInt8.toNat = w32 code := by
    rw [← encodeWord_wordBytes code]
    exact abi_encodeWord_eq_w32 hc
  unfold panicBytes
  rw [List.map_append, hsel, hw]

/-- `RevertData.panic code` agrees with model `panicBytes code`. -/
theorem encodeRevertData_panic_agrees (P : Contract) (code : Nat) (hc : code < 2 ^ 256) :
    ABI.Contract.encodeRevertData? P (RevertData.panic code) =
      some ((panicBytes code).map UInt8.toNat) := by
  rw [encodeRevertData_panic P code hc, panicBytes_map_toNat code hc]

/-- `RevertData.raw (wordToBytesBE 4 0x4e487b71 ++ w32 code)` (emitted by `revertBytes` for
    assembly `Panic.panic(code)`) agrees with model `panicBytes code`. -/
theorem encodeRevertData_raw_panic_agrees (P : Contract) (code : Nat) (hc : code < 2 ^ 256) :
    ABI.Contract.encodeRevertData? P (RevertData.raw (wordToBytesBE 4 0x4e487b71 ++ w32 code)) =
      some ((panicBytes code).map UInt8.toNat) := by
  rw [panicBytes_map_toNat code hc]
  simp only [ABI.Contract.encodeRevertData?, ABI.normalizeBytes,
    SolidCore.Solidity.Shared.External.normalizeBytes, List.map_append]
  change some ((wordToBytesBE 4 0x4e487b71).map normByte ++ (w32 code).map normByte) = _
  rw [map_normByte_wordToBytesBE 4 0x4e487b71,
    map_normByte_wordToBytesBE SolidCore.Solidity.Source.wordBytes code]

end VeritySolidCore.Direct.Bytes
