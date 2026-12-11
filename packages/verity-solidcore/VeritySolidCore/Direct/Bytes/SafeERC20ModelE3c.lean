import VeritySolidCore.Direct.Bytes.SafeERC20MemE3c

/-!
# Rule E3c Model Side: `SafeERC20.safeTransfer` / `safeTransferFrom` (`SafeERC20ModelE3c`)

Proves `execStmtList_safeERC20`, giving the exact 3-way outcome of Verity's lowered
`SafeERC20.safeTransfer` (68B calldata) and `SafeERC20.safeTransferFrom` (100B calldata)
inline-assembly sequences under `EnvCorr`, `AdversaryPreservesEvents`, and
`AdversaryPreservesTxEnv`, with zero new hypotheses on `EnvCorr`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld CallResponse)

set_option autoImplicit false

/-- Model temporary variable names and custom error name for a lowered `SafeERC20` call. -/
structure SafeERC20Names where
  tVar : String
  sucVar : String
  selVar : String
  fmpVar : String
  rCall : String
  rCode : String
  tmpNot : String
  tmpAddr : String
  errName : String
  deriving DecidableEq, Repr

/-- All model local variables written by `safeERC20MStmts`. -/
def SafeERC20Names.writtenVars (n : SafeERC20Names) : List String :=
  [n.tVar, n.sucVar, n.selVar, n.fmpVar, n.rCall, n.rCode, n.tmpNot, n.tmpAddr]

/-- Pairwise distinctness check for the 8 model temporary variables. -/
def SafeERC20Names.distinct (n : SafeERC20Names) : Bool :=
  n.writtenVars.Nodup

/-- Pure calldata bytes for `SafeERC20`: `sel(4B) ++ w32(a0) ++ ... ++ w32(amt)`. -/
def safeERC20Calldata : SafeERC20Kind → List Nat → List Nat
  | .transfer, [dst, amt] => wordToBytesBE 4 (SafeERC20Kind.transfer.sel) ++ w32 dst ++ w32 amt
  | .transferFrom, [frm, dst, amt] =>
      wordToBytesBE 4 (SafeERC20Kind.transferFrom.sel) ++ w32 frm ++ w32 dst ++ w32 amt
  | _, _ => []

/-- Pure boolean success condition of `SafeERC20` (after an `ok = true` low-level `.call`). -/
def safeERC20PostOk (k : SafeERC20Kind) (a0 : Nat) (ret : List UInt8) (codeLen : Nat) : Bool :=
  decide (safeERC20ScW0 k.sel a0 ret = 1) || (decide (ret.length % 2 ^ 256 = 0) && decide (codeLen > 0))

/-- Computable predicate for memory-independent argument expressions avoiding `avoid`. -/
def isSimpleArgMExpr (avoid : List String) : MExpr → Bool
  | .literal _ | .caller | .contractAddress => true
  | .param x | .localVar x => !(x ∈ avoid)
  | .bitAnd e (.literal _) => isSimpleArgMExpr avoid e
  | _ => false

/-- Setup statements (`letVar` prefix + scratch `mstore`s) of `safeERC20MStmts`. -/
def safeERC20SetupMStmts (k : SafeERC20Kind) (n : SafeERC20Names) (tE : MExpr) (argEs : List MExpr) : List MStmt :=
  let maskExpr : MExpr := .shr (.literal 96) (.bitNot (.literal 0))
  [ .letVar n.tVar (.bitAnd tE (.literal (2 ^ 160 - 1))),
    .letVar n.sucVar (.literal 0),
    .letVar n.selVar (.literal (k.sel * 2 ^ 224)),
    .letVar n.fmpVar (.mload (.literal 64)) ] ++
  match k, argEs with
  | .transfer, [dstE, amtE] =>
      [ .mstore (.literal 0) (.localVar n.selVar),
        .mstore (.literal 4) (.bitAnd dstE maskExpr),
        .mstore (.literal 36) amtE ]
  | .transferFrom, [frmE, dstE, amtE] =>
      [ .mstore (.literal 0) (.localVar n.selVar),
        .mstore (.literal 4) (.bitAnd frmE maskExpr),
        .mstore (.literal 36) (.bitAnd dstE maskExpr),
        .mstore (.literal 68) amtE ]
  | _, _ => []

/-- Call + check + cleanup + revert-on-failure statements of `safeERC20MStmts`. -/
def safeERC20PostCleanMStmts (k : SafeERC20Kind) (n : SafeERC20Names) : List MStmt :=
  match k with
  | .transfer => [.mstore (.literal 64) (.localVar n.fmpVar)]
  | .transferFrom => [.mstore (.literal 64) (.localVar n.fmpVar), .mstore (.literal 96) (.literal 0)]

/-- Exact model statement list for `SafeERC20.safeTransfer` / `safeTransferFrom`. -/
def safeERC20MStmts (k : SafeERC20Kind) (n : SafeERC20Names) (tE : MExpr) (argEs : List MExpr) : List MStmt :=
  let mask160 : MExpr := .literal (2 ^ 160 - 1)
  safeERC20SetupMStmts k n tE argEs ++
  [ .ecm (Compiler.ECM.YulMemoryCall.module false n.rCall)
      [.localVar n.tVar, .literal 0, .literal k.inSize, .literal 0, .literal 32],
    .assignVar n.sucVar (.bitAnd (.localVar n.rCall) (.literal 1)),
    .ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar n.sucVar)
        (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
      [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar n.sucVar)) (.literal 1)) (.literal 0)))
          [.revertReturndata] [],
        .ecm (Compiler.ECM.SolidityExtCodeSize.module n.rCode) [.localVar n.tVar],
        .assignVar n.sucVar (.bitAnd (.localVar n.sucVar)
          (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar n.rCode) (.literal 0)))) ] [] ] ++
  safeERC20PostCleanMStmts k n ++
  [ .letVar n.tmpNot (.logicalNot (.localVar n.sucVar)),
    .ite (.localVar n.tmpNot)
      [ .letVar n.tmpAddr (.bitAnd (.bitAnd (.localVar n.tVar) mask160) mask160),
        .requireError (.literal 0) n.errName [.localVar n.tmpAddr] ] [] ]

/-! ## Small arithmetic & memory helpers -/

private theorem evalExpr_simpleArg_eq {oracle : DenoteOracle} {fields : List Field}
    {d1 d2 : DenoteState} {avoid : List String} {e : MExpr}
    (hs : isSimpleArgMExpr avoid e = true)
    (hbind : ∀ v, v ∉ avoid → lookupValue d2.bindings v = lookupValue d1.bindings v)
    (hsend : d2.world.sender = d1.world.sender) (hthis : d2.world.thisAddress = d1.world.thisAddress) :
    evalExpr oracle fields d2 e = evalExpr oracle fields d1 e := by
  match e, hs with
  | .param x, hs =>
      simp only [isSimpleArgMExpr, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      simp [Denote.evalExpr, hbind x hs]
  | .literal _, _ => rfl
  | .caller, _ => simp [Denote.evalExpr, hsend]
  | .contractAddress, _ => simp [Denote.evalExpr, hthis]
  | .localVar x, hs =>
      simp only [isSimpleArgMExpr, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      simp [Denote.evalExpr, hbind x hs]
  | .bitAnd a (.literal _), hs =>
      simp only [isSimpleArgMExpr] at hs
      simp only [Denote.evalExpr, evalExpr_simpleArg_eq hs hbind hsend hthis]

private theorem eval_maskExpr (oracle : DenoteOracle) (fields : List Field) (d : DenoteState) :
    evalExpr oracle fields d (.shr (.literal 96) (.bitNot (.literal 0))) = some (2 ^ 160 - 1) := by
  simp only [Denote.evalExpr, wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256),
    wordNormalize_eq_of_lt (by decide : 96 < 2 ^ 256)]
  rfl

private theorem eval_bitAnd_mask160 {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {e : MExpr} {v : Nat} (he : evalExpr oracle fields d e = some v) (hv : v < 2 ^ 160) :
    evalExpr oracle fields d (.bitAnd e (.literal (2 ^ 160 - 1))) = some v := by
  rw [eval_bitAnd he (eval_literal _), wordNormalize_eq_of_lt (by decide),
    uint256_and_val (Nat.lt_trans hv (by decide)) (by decide),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]

private theorem eval_bitAnd_maskExpr {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {e : MExpr} {v : Nat} (he : evalExpr oracle fields d e = some v) (hv : v < 2 ^ 160) :
    evalExpr oracle fields d (.bitAnd e (.shr (.literal 96) (.bitNot (.literal 0)))) = some v := by
  rw [eval_bitAnd he (eval_maskExpr oracle fields d),
    uint256_and_val (Nat.lt_trans hv (by decide)) (by decide),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]

private theorem eval_bitAnd_one {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {e : MExpr} {b : Bool} (he : evalExpr oracle fields d e = some (if b then 1 else 0)) :
    evalExpr oracle fields d (.bitAnd e (.literal 1)) = some (if b then 1 else 0) := by
  rw [eval_bitAnd he (eval_literal _), wordNormalize_eq_of_lt (by decide)]
  cases b <;> decide

private theorem mstore_96_keeps_mem64 (w : Verity.ContractState) (v : Verity.Core.Uint256)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent w) :
    (w.writePhysicalMemoryValue 96 v).memory 64 = w.memory 64 := by
  have hbyte : ∀ i : Fin 32,
      (w.writePhysicalMemoryValue 96 v).byteMemory.readWord 64 i = w.byteMemory.readWord 64 i := by
    intro i
    change (w.byteMemory.writeWord 96 (valueWord v)).readByte (64 + i.val) = w.byteMemory.readByte (64 + i.val)
    exact Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))
  rw [hcoh 64]
  exact congrArg DenoteMemory.wordValue (funext hbyte)

private theorem mstore_64_sets_mem64 (w : Verity.ContractState) (v : Verity.Core.Uint256) :
    (w.writePhysicalMemoryValue 64 v).memory 64 = v := by
  have hbyte : (w.byteMemory.writeWord 64 (valueWord v)).readWord 64 = valueWord v := by
    funext i; exact Memory.readByte_writeWord_at w.byteMemory 64 (valueWord v) i
  change DenoteMemory.wordValue ((w.byteMemory.writeWord 64 (valueWord v)).readWord 64) = v
  rw [hbyte, DenoteMemory.wordValue_valueWord]

private theorem envFixed_of_eq_all {d0 d1 d2 : DenoteState} (hEnv : EnvFixed d0 d1)
    (hs : d2.world.sender = d1.world.sender) (hth : d2.world.thisAddress = d1.world.thisAddress)
    (htx : d2.world.txOrigin = d1.world.txOrigin) (hch : d2.world.chainId = d1.world.chainId)
    (hmv : d2.world.msgValue = d1.world.msgValue) (hts : d2.world.blockTimestamp = d1.world.blockTimestamp)
    (hbn : d2.world.blockNumber = d1.world.blockNumber) (hbf : d2.world.baseFee = d1.world.baseFee)
    (hgp : d2.world.gasPrice = d1.world.gasPrice) (himm : d2.immutable = d1.immutable) :
    EnvFixed d0 d2 :=
  ⟨(congrArg (·.val) hs).trans hEnv.sender, (congrArg (·.val) hth).trans hEnv.this,
   (congrArg (·.val) htx).trans hEnv.origin, (congrArg (·.val) hch).trans hEnv.chain,
   (congrArg (·.val) hmv).trans hEnv.value, (congrArg (·.val) hts).trans hEnv.ts,
   (congrArg (·.val) hbn).trans hEnv.bn, (congrArg (·.val) hbf).trans hEnv.base,
   (congrArg (·.val) hgp).trans hEnv.gas, fun n => by rw [himm]; exact hEnv.imm n⟩

/-! ## Phase 1: Setup (`letVar` prefix + scratch `mstore`s) -/

private theorem exec_safeERC20_prefix {X : DCtx} {d : DenoteState} {k : SafeERC20Kind}
    {n : SafeERC20Names} {tE : MExpr} {tok : Nat}
    (ht : evalExpr X.oracle X.fields d tE = some tok) (ht160 : tok < 2 ^ 160) :
    let d4 := { d with bindings := bindValue (bindValue (bindValue (bindValue d.bindings
      n.tVar tok) n.sucVar 0) n.selVar (k.sel * 2 ^ 224)) n.fmpVar (d.world.memory 64).val }
    execStmtList X.oracle X.fields d
      [ .letVar n.tVar (.bitAnd tE (.literal (2 ^ 160 - 1))),
        .letVar n.sucVar (.literal 0),
        .letVar n.selVar (.literal (k.sel * 2 ^ 224)),
        .letVar n.fmpVar (.mload (.literal 64)) ] = .continue d4 := by
  have hselLt : k.sel * 2 ^ 224 < 2 ^ 256 := by cases k <;> decide
  have h1 : evalExpr X.oracle X.fields d (.bitAnd tE (.literal (2 ^ 160 - 1))) = some tok :=
    eval_bitAnd_mask160 ht ht160
  simp only [execStmtList_cons, execStmtList_nil, exec_letVar h1,
    exec_letVar (eval_literal 0), wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256),
    exec_letVar (eval_literal (k.sel * 2 ^ 224)), wordNormalize_eq_of_lt hselLt]
  have hml : evalExpr X.oracle X.fields
      ({ d with bindings := bindValue (bindValue (bindValue d.bindings n.tVar tok) n.sucVar 0) n.selVar (k.sel * 2 ^ 224) })
      (.mload (.literal 64)) = some (d.world.memory 64).val := by
    simp [Denote.evalExpr, wordNormalize_eq_of_lt (by decide : 64 < 2 ^ 256)]
  rw [exec_letVar hml]

private theorem exec_mstore_step {X : DCtx} {d : DenoteState} {off : Nat} {valE : MExpr} {v : Nat}
    (hoff : off < 2 ^ 256) (hv : evalExpr X.oracle X.fields d valE = some v) :
    execStmt X.oracle X.fields d (.mstore (.literal off) valE) =
      .continue { d with world := d.world.writePhysicalMemoryValue off (Verity.Core.Uint256.ofNat v) } := by
  simp [execStmt, Denote.evalExpr, wordNormalize_eq_of_lt hoff, hv]

private theorem writePhys_fields (w : Verity.ContractState) (off : Nat) (v : Verity.Core.Uint256) :
    let w' := w.writePhysicalMemoryValue off v
    w'.storageWords = w.storageWords ∧ w'.accountWorld = w.accountWorld ∧
    w'.events = w.events ∧ w'.sender = w.sender ∧ w'.thisAddress = w.thisAddress ∧
    w'.txOrigin = w.txOrigin ∧ w'.chainId = w.chainId ∧ w'.msgValue = w.msgValue ∧
    w'.blockTimestamp = w.blockTimestamp ∧ w'.blockNumber = w.blockNumber ∧
    w'.baseFee = w.baseFee ∧ w'.gasPrice = w.gasPrice :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem exec_safeTransfer_stores {X : DCtx} {d4 : DenoteState} {n : SafeERC20Names}
    {dstE amtE : MExpr} {dst amt : Nat}
    (hsel : lookupValue d4.bindings n.selVar = SafeERC20Kind.transfer.sel * 2 ^ 224)
    (hdst : evalExpr X.oracle X.fields d4 dstE = some dst) (hdst160 : dst < 2 ^ 160)
    (hamt : evalExpr X.oracle X.fields d4 amtE = some amt) (hamt256 : amt < 2 ^ 256)
    (hdstS : isSimpleArgMExpr n.writtenVars dstE = true) (hamtS : isSimpleArgMExpr n.writtenVars amtE = true) :
    ∃ w3, execStmtList X.oracle X.fields d4
      [ .mstore (.literal 0) (.localVar n.selVar),
        .mstore (.literal 4) (.bitAnd dstE (.shr (.literal 96) (.bitNot (.literal 0)))),
        .mstore (.literal 36) amtE ] = .continue { d4 with world := w3 } ∧
      BytesObs w3.byteMemory 0 (safeERC20Calldata .transfer [dst, amt]) ∧
      BytesObs w3.byteMemory 0 (w32 (safeERC20InitW0 SafeERC20Kind.transfer.sel dst)) ∧
      w3.storageWords = d4.world.storageWords ∧ w3.accountWorld = d4.world.accountWorld ∧
      w3.events = d4.world.events ∧ w3.sender = d4.world.sender ∧
      w3.thisAddress = d4.world.thisAddress ∧ w3.txOrigin = d4.world.txOrigin ∧
      w3.chainId = d4.world.chainId ∧ w3.msgValue = d4.world.msgValue ∧
      w3.blockTimestamp = d4.world.blockTimestamp ∧ w3.blockNumber = d4.world.blockNumber ∧
      w3.baseFee = d4.world.baseFee ∧ w3.gasPrice = d4.world.gasPrice := by
  set w1 := d4.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat (SafeERC20Kind.transfer.sel * 2 ^ 224))
  set w2 := w1.writePhysicalMemoryValue 4 (Verity.Core.Uint256.ofNat dst)
  set w3 := w2.writePhysicalMemoryValue 36 (Verity.Core.Uint256.ofNat amt)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := writePhys_fields d4.world 0 (Verity.Core.Uint256.ofNat (SafeERC20Kind.transfer.sel * 2 ^ 224))
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := writePhys_fields w1 4 (Verity.Core.Uint256.ofNat dst)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := writePhys_fields w2 36 (Verity.Core.Uint256.ofNat amt)
  have hm1 := exec_mstore_step (X := X) (d := d4) (off := 0) (by decide) (by rw [eval_localVar, hsel])
  have hdst1 : evalExpr X.oracle X.fields { d4 with world := w1 } dstE = some dst :=
    (evalExpr_simpleArg_eq (d1 := d4) (d2 := { d4 with world := w1 }) hdstS (fun _ _ => rfl) f4 f5).trans hdst
  have hm2 := exec_mstore_step (X := X) (d := { d4 with world := w1 }) (off := 4) (by decide)
    (eval_bitAnd_maskExpr hdst1 hdst160)
  have hamt2 : evalExpr X.oracle X.fields { d4 with world := w2 } amtE = some amt :=
    (evalExpr_simpleArg_eq (d1 := d4) (d2 := { d4 with world := w2 }) hamtS (fun _ _ => rfl) (g4.trans f4) (g5.trans f5)).trans hamt
  have hm3 := exec_mstore_step (X := X) (d := { d4 with world := w2 }) (off := 36) (by decide) hamt2
  obtain ⟨hcd, hw0⟩ := safeTransfer_scratch_obs d4.world.byteMemory (sel := SafeERC20Kind.transfer.sel) (by decide) hdst160 hamt256
  refine ⟨w3, ?_, hcd, hw0, h1.trans (g1.trans f1), h2.trans (g2.trans f2), h3.trans (g3.trans f3),
    h4.trans (g4.trans f4), h5.trans (g5.trans f5), h6.trans (g6.trans f6), h7.trans (g7.trans f7),
    h8.trans (g8.trans f8), h9.trans (g9.trans f9), h10.trans (g10.trans f10),
    h11.trans (g11.trans f11), h12.trans (g12.trans f12)⟩
  rw [execStmtList_cons, hm1]; dsimp only; rw [execStmtList_cons, hm2]; dsimp only; rw [execStmtList_singleton, hm3]

private theorem exec_safeTransferFrom_stores {X : DCtx} {d4 : DenoteState} {n : SafeERC20Names}
    {frmE dstE amtE : MExpr} {frm dst amt : Nat}
    (hsel : lookupValue d4.bindings n.selVar = SafeERC20Kind.transferFrom.sel * 2 ^ 224)
    (hfrm : evalExpr X.oracle X.fields d4 frmE = some frm) (hfrm160 : frm < 2 ^ 160)
    (hdst : evalExpr X.oracle X.fields d4 dstE = some dst) (hdst160 : dst < 2 ^ 160)
    (hamt : evalExpr X.oracle X.fields d4 amtE = some amt) (hamt256 : amt < 2 ^ 256)
    (hfrmS : isSimpleArgMExpr n.writtenVars frmE = true)
    (hdstS : isSimpleArgMExpr n.writtenVars dstE = true) (hamtS : isSimpleArgMExpr n.writtenVars amtE = true) :
    ∃ w4, execStmtList X.oracle X.fields d4
      [ .mstore (.literal 0) (.localVar n.selVar),
        .mstore (.literal 4) (.bitAnd frmE (.shr (.literal 96) (.bitNot (.literal 0)))),
        .mstore (.literal 36) (.bitAnd dstE (.shr (.literal 96) (.bitNot (.literal 0)))),
        .mstore (.literal 68) amtE ] = .continue { d4 with world := w4 } ∧
      BytesObs w4.byteMemory 0 (safeERC20Calldata .transferFrom [frm, dst, amt]) ∧
      BytesObs w4.byteMemory 0 (w32 (safeERC20InitW0 SafeERC20Kind.transferFrom.sel frm)) ∧
      w4.storageWords = d4.world.storageWords ∧ w4.accountWorld = d4.world.accountWorld ∧
      w4.events = d4.world.events ∧ w4.sender = d4.world.sender ∧
      w4.thisAddress = d4.world.thisAddress ∧ w4.txOrigin = d4.world.txOrigin ∧
      w4.chainId = d4.world.chainId ∧ w4.msgValue = d4.world.msgValue ∧
      w4.blockTimestamp = d4.world.blockTimestamp ∧ w4.blockNumber = d4.world.blockNumber ∧
      w4.baseFee = d4.world.baseFee ∧ w4.gasPrice = d4.world.gasPrice := by
  set w1 := d4.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat (SafeERC20Kind.transferFrom.sel * 2 ^ 224))
  set w2 := w1.writePhysicalMemoryValue 4 (Verity.Core.Uint256.ofNat frm)
  set w3 := w2.writePhysicalMemoryValue 36 (Verity.Core.Uint256.ofNat dst)
  set w4 := w3.writePhysicalMemoryValue 68 (Verity.Core.Uint256.ofNat amt)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := writePhys_fields d4.world 0 (Verity.Core.Uint256.ofNat (SafeERC20Kind.transferFrom.sel * 2 ^ 224))
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := writePhys_fields w1 4 (Verity.Core.Uint256.ofNat frm)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := writePhys_fields w2 36 (Verity.Core.Uint256.ofNat dst)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := writePhys_fields w3 68 (Verity.Core.Uint256.ofNat amt)
  have hm1 := exec_mstore_step (X := X) (d := d4) (off := 0) (by decide) (by rw [eval_localVar, hsel])
  have hfrm1 : evalExpr X.oracle X.fields { d4 with world := w1 } frmE = some frm :=
    (evalExpr_simpleArg_eq (d1 := d4) (d2 := { d4 with world := w1 }) hfrmS (fun _ _ => rfl) e4 e5).trans hfrm
  have hm2 := exec_mstore_step (X := X) (d := { d4 with world := w1 }) (off := 4) (by decide)
    (eval_bitAnd_maskExpr hfrm1 hfrm160)
  have hdst2 : evalExpr X.oracle X.fields { d4 with world := w2 } dstE = some dst :=
    (evalExpr_simpleArg_eq (d1 := d4) (d2 := { d4 with world := w2 }) hdstS (fun _ _ => rfl) (f4.trans e4) (f5.trans e5)).trans hdst
  have hm3 := exec_mstore_step (X := X) (d := { d4 with world := w2 }) (off := 36) (by decide)
    (eval_bitAnd_maskExpr hdst2 hdst160)
  have hamt3 : evalExpr X.oracle X.fields { d4 with world := w3 } amtE = some amt :=
    (evalExpr_simpleArg_eq (d1 := d4) (d2 := { d4 with world := w3 }) hamtS (fun _ _ => rfl) (g4.trans (f4.trans e4)) (g5.trans (f5.trans e5))).trans hamt
  have hm4 := exec_mstore_step (X := X) (d := { d4 with world := w3 }) (off := 68) (by decide) hamt3
  obtain ⟨hcd, hw0⟩ := safeTransferFrom_scratch_obs d4.world.byteMemory (sel := SafeERC20Kind.transferFrom.sel) (by decide) hfrm160 hdst160 hamt256
  refine ⟨w4, ?_, hcd, hw0, h1.trans (g1.trans (f1.trans e1)), h2.trans (g2.trans (f2.trans e2)),
    h3.trans (g3.trans (f3.trans e3)), h4.trans (g4.trans (f4.trans e4)), h5.trans (g5.trans (f5.trans e5)),
    h6.trans (g6.trans (f6.trans e6)), h7.trans (g7.trans (f7.trans e7)), h8.trans (g8.trans (f8.trans e8)),
    h9.trans (g9.trans (f9.trans e9)), h10.trans (g10.trans (f10.trans e10)),
    h11.trans (g11.trans (f11.trans e11)), h12.trans (g12.trans (f12.trans e12))⟩
  rw [execStmtList_cons, hm1]; dsimp only; rw [execStmtList_cons, hm2]; dsimp only
  rw [execStmtList_cons, hm3]; dsimp only; rw [execStmtList_singleton, hm4]

/-! ## Phase 2: `YulMemoryCall` + `assignVar sucVar` -/

private theorem execStmt_yulMemCall_false (oracle : DenoteOracle) (fields : List Field)
    (d : DenoteState) (r : String) (args : List MExpr) :
    execStmt oracle fields d (.ecm (Compiler.ECM.YulMemoryCall.module false r) args) =
      (match executeByteYulMemoryCall oracle fields d (Compiler.ECM.YulMemoryCall.module false r) false r args with
       | .ok (o, _) => o | .error _ => .revert) := by
  simp [execStmt, Compiler.ECM.YulMemoryCall.module]; rfl

private theorem list_uint8_eq_of_map_toNat {a b : List UInt8}
    (h : a.map UInt8.toNat = b.map UInt8.toNat) : a = b := by
  apply List.ext_getElem (by simpa using congrArg List.length h)
  intro i h1 h2; apply UInt8.ext
  have := congrArg (fun l => l[i]?) h
  simp [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this; exact this

private theorem exec_safeERC20_call_ok_post {X : DCtx} {A : Adv} {d0 dPre : DenoteState}
    {k : SafeERC20Kind} {a0 : Nat} {req : ByteExternalCall.Request} {resp : CallResponse}
    {ret : List UInt8} (ha0 : a0 < 2 ^ 160)
    (hObsW0 : BytesObs dPre.world.byteMemory 0 (w32 (safeERC20InitW0 k.sel a0)))
    (hEnv : EnvFixed d0 dPre) (hAcc : A.accepts req dPre.world = true)
    (hRespOk : (A.respond req dPre.world).succeeded = true)
    (hRetListEq : (A.respond req dPre.world).returndata = ret)
    (hwr' : WorldRel X.ctx.self ((A.respond req dPre.world).commit dPre.world) resp.postWorld)
    (hfk : FrameKept dPre.world ((A.respond req dPre.world).commit dPre.world))
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) :
    let obs := ByteExternalCall.execute A req dPre.world
    let w' := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (Nat.min 32 obs.returndata.length)
    let wOut := { w' with rawReturndata := some obs.returndata }
    (wOut.memory 0).val = safeERC20ScW0 k.sel a0 ret ∧
      WorldRel X.ctx.self wOut resp.postWorld ∧
      EnvFixed d0 { dPre with world := wOut } ∧ wOut.events = dPre.world.events := by
  intro obs w' wOut
  have hEv := hEvA req dPre.world hRespOk; have hTx := hTxA req dPre.world hAcc hRespOk
  have hObsW : obs.world = (A.respond req dPre.world).commit dPre.world := by simp [obs, ByteExternalCall.execute, hRespOk]
  have hMem0 : (wOut.memory 0).val = safeERC20ScW0 k.sel a0 ret := by
    change (DenoteMemory.wordValue ((obs.world.byteMemory.copyFrom (rawPhysicalByte obs.returndata) 0 0
      (Nat.min 32 obs.returndata.length)).readWord 0)).val = safeERC20ScW0 k.sel a0 ret
    rw [hObsW, hfk.byteMemory, show obs.returndata = ret from hRetListEq]; exact safeERC20_w0_eq (by cases k <;> decide) ha0 hObsW0
  have hwrObs : WorldRel X.ctx.self obs.world resp.postWorld := by rw [hObsW]; exact hwr'
  refine ⟨hMem0, worldRel_of_eq_storage_code hwrObs rfl rfl,
    envFixed_of_eq_all hEnv (by change obs.world.sender = _; rw [hObsW]; exact hfk.env.1)
      (by change obs.world.thisAddress = _; rw [hObsW]; exact hfk.env.2.1)
      (by change obs.world.txOrigin = _; rw [hObsW]; exact hTx.1)
      (by change obs.world.chainId = _; rw [hObsW]; exact hTx.2.1)
      (by change obs.world.msgValue = _; rw [hObsW]; exact hfk.env.2.2.1)
      (by change obs.world.blockTimestamp = _; rw [hObsW]; exact hfk.env.2.2.2)
      (by change obs.world.blockNumber = _; rw [hObsW]; exact hTx.2.2.1)
      (by change obs.world.baseFee = _; rw [hObsW]; exact hTx.2.2.2.1)
      (by change obs.world.gasPrice = _; rw [hObsW]; exact hTx.2.2.2.2) rfl,
    by change obs.world.events = _; rw [hObsW]; exact hEv⟩

private theorem exec_safeERC20_call {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {d0 dPre : DenoteState} {rt : Runtime} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tok a0 : Nat} {cd : List Nat}
    (htok : tok < 2 ^ 160) (ha0 : a0 < 2 ^ 160) (hcdLen : cd.length = k.inSize)
    (hself : X.ctx.self = dPre.world.thisAddress.val) (htLk : lookupValue dPre.bindings n.tVar = tok)
    (hAdv : dPre.byteCallAdversary = some A) (hGas : dPre.byteCallGas = some gas)
    (hEnv : EnvFixed d0 dPre) (hwr : WorldRel X.ctx.self dPre.world (snapshotWorld X.ctx rt.state))
    (hObsCd : BytesObs dPre.world.byteMemory 0 cd)
    (hObsW0 : BytesObs dPre.world.byteMemory 0 (w32 (safeERC20InitW0 k.sel a0)))
    (hCorr : EnvCorr X.ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) :
    let resp : CallResponse := ans (scCallQuery X.ctx rt .call (normWord tok) cd); let ret := resp.returnData.data.toList
    ∃ dCall, execStmtList X.oracle X.fields dPre
        [ .ecm (Compiler.ECM.YulMemoryCall.module false n.rCall) [.localVar n.tVar, .literal 0, .literal k.inSize, .literal 0, .literal 32],
          .assignVar n.sucVar (.bitAnd (.localVar n.rCall) (.literal 1)) ] = .continue dCall ∧
      dCall.bindings = bindValue (bindValue dPre.bindings n.rCall (if resp.success then 1 else 0)) n.sucVar (if resp.success then 1 else 0) ∧
      dCall.world.rawReturndata = some ret ∧
      (resp.success = true → (dCall.world.memory 0).val = safeERC20ScW0 k.sel a0 ret ∧
        WorldRel X.ctx.self dCall.world resp.postWorld ∧ EnvFixed d0 dCall ∧ dCall.world.events = dPre.world.events) ∧
      dCall.byteCallAdversary = some A ∧ dCall.byteCallGas = some gas ∧
      dCall.immutable = dPre.immutable ∧ dCall.selector = dPre.selector ∧ dCall.errors = dPre.errors := by
  intro resp ret
  let req : ByteExternalCall.Request :=
    { kind := .call, caller := dPre.world.thisAddress.val, target := tok % 2 ^ 160, value := 0, gas,
      calldata := (List.range k.inSize).map fun i => UInt8.ofNat (dPre.world.physicalByte (0 + i)).val }
  have hReq : ReqImage req (scCallQuery X.ctx rt .call (normWord tok) cd) := by
    simpa [req, hcdLen] using reqImage_of_obs (isStatic := false) (inOff := 0) (gas := gas) hself htok hObsCd
  obtain ⟨hAcc, hSuccEq, hRetEq, hOkBranch, _⟩ := hCorr dPre.world (snapshotWorld X.ctx rt.state) req _ hwr hReq
  have hRetListEq : (A.respond req dPre.world).returndata = ret := list_uint8_eq_of_map_toNat hRetEq
  have hEval5 : Denote.evalExprList X.oracle X.fields dPre
      [.localVar n.tVar, .literal 0, .literal k.inSize, .literal 0, .literal 32] = some [tok, 0, k.inSize, 0, 32] := by
    have hkLt : k.inSize < 2 ^ 256 := by cases k <;> decide
    simp [Denote.evalExprList, eval_localVar, htLk, eval_literal,
      wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256), wordNormalize_eq_of_lt hkLt, wordNormalize_eq_of_lt (by decide : 32 < 2 ^ 256)]
  have hCall := executeByteYulMemoryCall_ok (oracle := X.oracle) (fields := X.fields) (st := dPre)
    (isStatic := false) (resultVar := n.rCall) hAdv hGas hEval5 (Or.inr (by cases k <;> decide)) (Or.inr (by decide)) req rfl hAcc
  let obs := ByteExternalCall.execute A req dPre.world
  let w' := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (Nat.min 32 obs.returndata.length)
  let d1 : DenoteState := { dPre with
    world := { w' with rawReturndata := some obs.returndata },
    bindings := bindValue dPre.bindings n.rCall (if resp.success then 1 else 0),
    byteCallAccesses := dPre.byteCallAccesses ++ obs.touched }
  refine ⟨{ d1 with bindings := bindValue d1.bindings n.sucVar (if resp.success then 1 else 0) }, ?_, rfl,
    by simp [d1, obs, ByteExternalCall.execute, hRetListEq], ?_, hAdv, hGas, rfl, rfl, rfl⟩
  · rw [execStmtList_cons, execStmt_yulMemCall_false, hCall]; dsimp only
    rw [show obs.success = resp.success from hSuccEq, execStmtList_singleton]
    exact exec_assignVar (eval_bitAnd_one (by rw [eval_localVar, lookupValue_bindValue_eq]))
  · intro hs; obtain ⟨hwr', hfk⟩ := hOkBranch (hSuccEq.trans hs)
    obtain ⟨hM0, hwr1, hEnv1, hEv1⟩ := exec_safeERC20_call_ok_post ha0 hObsW0 hEnv hAcc (hSuccEq.trans hs) hRetListEq hwr' hfk hEvA hTxA
    exact ⟨hM0, hwr1, envFixed_of_eq_all hEnv1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hEv1⟩

/-! ## Phase 3: Return-check `ite` + FMP restore + `SafeERC20FailedOperation` revert -/

private theorem eval_logicalNot_of {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {e : MExpr} {v : Nat} (he : evalExpr oracle fields d e = some v) :
    evalExpr oracle fields d (.logicalNot e) = some (Denote.boolWord (decide (v = 0))) := by
  unfold Denote.evalExpr; rw [he]; rfl

private theorem eval_ite_cond1 {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {sucVar : String} {s : Nat} (hs : lookupValue d.bindings sucVar = s) (hs2 : s = 0 ∨ s = 1) :
    evalExpr oracle fields d
      (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar sucVar)
        (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0))) =
      some (if s = 1 ∧ (d.world.memory 0).val = 1 then 0 else 1) := by
  have hml : evalExpr oracle fields d (.mload (.literal 0)) = some (d.world.memory 0).val := by
    simp [Denote.evalExpr, wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256)]
  have heq1 : evalExpr oracle fields d (.eq (.mload (.literal 0)) (.literal 1)) =
      some (if (d.world.memory 0).val = 1 then 1 else 0) := by
    rw [eval_eq hml (eval_literal 1), wordNormalize_eq_of_lt (by decide : 1 < 2 ^ 256)]
    by_cases h1 : (d.world.memory 0).val = 1 <;> simp [h1, Denote.boolWord]
  have hba : evalExpr oracle fields d (.bitAnd (.localVar sucVar) (.eq (.mload (.literal 0)) (.literal 1))) =
      some (if s = 1 ∧ (d.world.memory 0).val = 1 then 1 else 0) := by
    rw [eval_bitAnd (by rw [eval_localVar, hs]) heq1]
    rcases hs2 with rfl | rfl <;> by_cases h1 : (d.world.memory 0).val = 1 <;> simp [h1] <;> decide
  have hnot1 : evalExpr oracle fields d (.logicalNot (.bitAnd (.localVar sucVar) (.eq (.mload (.literal 0)) (.literal 1)))) =
      some (if s = 1 ∧ (d.world.memory 0).val = 1 then 0 else 1) := by
    rw [eval_logicalNot_of hba]; by_cases hc : s = 1 ∧ (d.world.memory 0).val = 1 <;> simp [hc, Denote.boolWord]
  have heq0 : evalExpr oracle fields d (.eq (.logicalNot (.bitAnd (.localVar sucVar) (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)) =
      some (if s = 1 ∧ (d.world.memory 0).val = 1 then 1 else 0) := by
    rw [eval_eq hnot1 (eval_literal 0), wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256)]
    by_cases hc : s = 1 ∧ (d.world.memory 0).val = 1 <;> simp [hc, Denote.boolWord]
  rw [eval_logicalNot_of heq0]; by_cases hc : s = 1 ∧ (d.world.memory 0).val = 1 <;> simp [hc, Denote.boolWord]

private theorem eval_ite_cond2 {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {sucVar : String} {s : Nat} (hs : lookupValue d.bindings sucVar = s) (hs2 : s = 0 ∨ s = 1) :
    evalExpr oracle fields d
      (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar sucVar)) (.literal 1)) (.literal 0))) =
      some (if s = 0 then 1 else 0) := by
  have hnot : evalExpr oracle fields d (.logicalNot (.localVar sucVar)) = some (if s = 0 then 1 else 0) := by
    rw [eval_logicalNot_of (by rw [eval_localVar, hs])]; rcases hs2 with rfl | rfl <;> simp [Denote.boolWord]
  have hba : evalExpr oracle fields d (.bitAnd (.logicalNot (.localVar sucVar)) (.literal 1)) =
      some (if s = 0 then 1 else 0) := by
    rw [eval_bitAnd hnot (eval_literal 1), wordNormalize_eq_of_lt (by decide : 1 < 2 ^ 256)]
    rcases hs2 with rfl | rfl <;> decide
  have heq0 : evalExpr oracle fields d (.eq (.bitAnd (.logicalNot (.localVar sucVar)) (.literal 1)) (.literal 0)) =
      some (if s = 0 then 0 else 1) := by
    rw [eval_eq hba (eval_literal 0), wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256)]
    rcases hs2 with rfl | rfl <;> simp [Denote.boolWord]
  rw [eval_logicalNot_of heq0]; rcases hs2 with rfl | rfl <;> simp [Denote.boolWord]

private theorem exec_safeERC20_ite_fail {X : DCtx} {dCall : DenoteState} {n : SafeERC20Names}
    {ret : List UInt8} (hsuc : lookupValue dCall.bindings n.sucVar = 0)
    (hret : dCall.world.rawReturndata = some ret) :
    execStmt X.oracle X.fields dCall
      (.ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar n.sucVar)
          (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
        [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar n.sucVar)) (.literal 1)) (.literal 0)))
            [.revertReturndata] [],
          .ecm (Compiler.ECM.SolidityExtCodeSize.module n.rCode) [.localVar n.tVar],
          .assignVar n.sucVar (.bitAnd (.localVar n.sucVar)
            (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar n.rCode) (.literal 0)))) ] []) =
      .revertWithData ret := by
  have hc1 := eval_ite_cond1 (oracle := X.oracle) (fields := X.fields) hsuc (Or.inl rfl)
  have hc2 := eval_ite_cond2 (oracle := X.oracle) (fields := X.fields) hsuc (Or.inl rfl)
  simp only [show ¬ (0 = 1 ∧ (dCall.world.memory 0).val = 1) by omega, ↓reduceIte] at hc1
  simp only [↓reduceIte] at hc2
  rw [exec_ite hc1, if_pos (by decide), execStmtList_cons, exec_ite hc2, if_pos (by decide),
    execStmtList_singleton, exec_revertReturndata hret]

private theorem eval_safeERC20_post_rhs {X : DCtx} {d1 : DenoteState} {sucVar rCode : String}
    {ret : List UInt8} {codeLen : Nat}
    (hls : lookupValue d1.bindings sucVar = 1) (hlr : lookupValue d1.bindings rCode = codeLen)
    (hret : d1.world.rawReturndata = some ret) :
    evalExpr X.oracle X.fields d1
      (.bitAnd (.localVar sucVar) (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar rCode) (.literal 0)))) =
      some (if decide (ret.length % 2 ^ 256 = 0) && decide (codeLen > 0) then 1 else 0) := by
  set r0 := decide (ret.length % 2 ^ 256 = 0)
  have hrds : evalExpr X.oracle X.fields d1 (.logicalNot .returndataSize) = some (if r0 then 1 else 0) := by
    rw [eval_logicalNot_of (v := ret.length % 2 ^ 256)
      (by simp [Denote.evalExpr, Verity.ContractState.returndataSize, hret, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS])]
    cases hr : r0 <;> simp [r0] at hr <;> simp [hr, Denote.boolWord]
  have hgt : evalExpr X.oracle X.fields d1 (.gt (.localVar rCode) (.literal 0)) = some (if codeLen > 0 then 1 else 0) := by
    rw [eval_gt (by rw [eval_localVar, hlr]) (eval_literal 0), wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256)]
    by_cases hcl : codeLen > 0 <;> simp [hcl, Denote.boolWord]
  have hinner : evalExpr X.oracle X.fields d1 (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar rCode) (.literal 0))) =
      some (if r0 && decide (codeLen > 0) then 1 else 0) := by
    rw [eval_bitAnd hrds hgt]; cases r0 <;> by_cases hcl : codeLen > 0 <;> simp [hcl] <;> decide
  rw [eval_bitAnd (by rw [eval_localVar, hls]) hinner]
  cases r0 <;> by_cases hcl : codeLen > 0 <;> simp [hcl] <;> decide

private theorem exec_safeERC20_ite_ok {X : DCtx} {dCall : DenoteState} {n : SafeERC20Names}
    {tok : Nat} {ret : List UInt8} (hnd : n.distinct = true)
    (hsuc : lookupValue dCall.bindings n.sucVar = 1)
    (htok : lookupValue dCall.bindings n.tVar = tok)
    (hret : dCall.world.rawReturndata = some ret) :
    let codeLen := (dCall.world.accountWorld (Verity.Core.Address.ofNat tok)).code.length
    let okPost := decide ((dCall.world.memory 0).val = 1) || (decide (ret.length % 2 ^ 256 = 0) && decide (codeLen > 0))
    ∃ bs', execStmt X.oracle X.fields dCall
      (.ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar n.sucVar)
          (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
        [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar n.sucVar)) (.literal 1)) (.literal 0)))
            [.revertReturndata] [],
          .ecm (Compiler.ECM.SolidityExtCodeSize.module n.rCode) [.localVar n.tVar],
          .assignVar n.sucVar (.bitAnd (.localVar n.sucVar)
            (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar n.rCode) (.literal 0)))) ] []) =
      .continue { dCall with bindings := bs' } ∧
      lookupValue bs' n.sucVar = (if okPost then 1 else 0) ∧
      (∀ v, v ≠ n.rCode → v ≠ n.sucVar → lookupValue bs' v = lookupValue dCall.bindings v) := by
  intro codeLen okPost
  have hneRC : n.sucVar ≠ n.rCode := by
    simp [SafeERC20Names.distinct, SafeERC20Names.writtenVars, List.nodup_cons] at hnd; exact hnd.2.1.2.2.2.1
  have hc1 := eval_ite_cond1 (oracle := X.oracle) (fields := X.fields) hsuc (Or.inr rfl)
  by_cases hw0 : (dCall.world.memory 0).val = 1
  · simp only [hw0, and_self, ↓reduceIte] at hc1
    refine ⟨dCall.bindings, by rw [exec_ite hc1, if_neg (by decide)]; rfl, by simp [okPost, hw0, hsuc], fun _ _ _ => rfl⟩
  · simp only [hw0, and_false, ↓reduceIte] at hc1
    have hc2 := eval_ite_cond2 (oracle := X.oracle) (fields := X.fields) hsuc (Or.inr rfl)
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hc2
    have hExt : execStmt X.oracle X.fields dCall
        (.ecm (Compiler.ECM.SolidityExtCodeSize.module n.rCode) [.localVar n.tVar]) =
        .continue { dCall with bindings := bindValue dCall.bindings n.rCode codeLen } := by
      have hMod : (Compiler.ECM.SolidityExtCodeSize.module n.rCode ==
          Compiler.ECM.SolidityExtCodeSize.module n.rCode) = true := by
        simp [Compiler.ECM.SolidityExtCodeSize.module, BEq.beq, List.beq]
        exact ⟨by show (Compiler.ECM.ByteTransport.extCodeSize n.rCode == .extCodeSize n.rCode) = true; simp [BEq.beq],
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      unfold execStmt; rw [show (Compiler.ECM.SolidityExtCodeSize.module n.rCode).byteTransport = some (.extCodeSize n.rCode) from rfl]
      simp [executeByteExtCodeSize, hMod, Denote.evalExprList, eval_localVar, htok,
        DenoteExternalCode.extCodeSize, bind, Except.bind, pure, Except.pure, codeLen]
    set d1 := { dCall with bindings := bindValue dCall.bindings n.rCode codeLen }
    have hVal : evalExpr X.oracle X.fields d1
        (.bitAnd (.localVar n.sucVar) (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar n.rCode) (.literal 0)))) =
        some (if okPost then 1 else 0) := by
      simpa [okPost, hw0] using eval_safeERC20_post_rhs (X := X) (d1 := d1)
        (by rw [lookupValue_bindValue_ne _ _ hneRC]; exact hsuc) (lookupValue_bindValue_eq _ _ _) hret
    refine ⟨bindValue d1.bindings n.sucVar (if okPost then 1 else 0), ?_, lookupValue_bindValue_eq _ _ _,
      fun v hv1 hv2 => by rw [lookupValue_bindValue_ne _ _ hv2, lookupValue_bindValue_ne _ _ hv1]⟩
    rw [exec_ite hc1, if_pos (by decide), execStmtList_cons, exec_ite hc2, if_neg (by decide),
      execStmtList_nil]; dsimp only
    rw [execStmtList_cons, hExt]; dsimp only; rw [execStmtList_singleton, exec_assignVar hVal]

private theorem exec_safeERC20_postClean {X : DCtx} {d : DenoteState} {k : SafeERC20Kind}
    {n : SafeERC20Names} {fmp : Verity.Core.Uint256}
    (hfmp : lookupValue d.bindings n.fmpVar = fmp.val) :
    let w1 := d.world.writePhysicalMemoryValue 64 fmp
    let w2 := match k with
      | .transfer => w1
      | .transferFrom => w1.writePhysicalMemoryValue 96 (Verity.Core.Uint256.ofNat 0)
    execStmtList X.oracle X.fields d (safeERC20PostCleanMStmts k n) = .continue { d with world := w2 } ∧
    w2.memory 64 = fmp ∧ Compiler.CompilationModel.PhysicalMemory.Coherent w2 ∧
    w2.storageWords = d.world.storageWords ∧ w2.accountWorld = d.world.accountWorld ∧
    w2.events = d.world.events := by
  intro w1 w2
  have hof : Verity.Core.Uint256.ofNat fmp.val = fmp := by apply Verity.Core.Uint256.ext; simp
  have hm1 : execStmt X.oracle X.fields d (.mstore (.literal 64) (.localVar n.fmpVar)) =
      .continue { d with world := w1 } := by
    have h := exec_mstore_step (X := X) (d := d) (off := 64) (by decide) (by rw [eval_localVar, hfmp])
    rw [hof] at h; exact h
  have hcoh1 : Compiler.CompilationModel.PhysicalMemory.Coherent w1 := fun _ => rfl
  have h64_1 : w1.memory 64 = fmp := mstore_64_sets_mem64 d.world fmp
  cases k with
  | transfer => exact ⟨by simp only [safeERC20PostCleanMStmts, execStmtList_singleton, hm1]; rfl, h64_1, hcoh1, rfl, rfl, rfl⟩
  | transferFrom =>
      have hm2 := exec_mstore_step (X := X) (d := { d with world := w1 }) (off := 96) (by decide)
        (by rw [eval_literal, wordNormalize_eq_of_lt (by decide : 0 < 2 ^ 256)])
      exact ⟨by simp only [safeERC20PostCleanMStmts, execStmtList_cons, execStmtList_nil, hm1, hm2]; rfl,
        (mstore_96_keeps_mem64 w1 _ hcoh1).trans h64_1, fun _ => rfl, rfl, rfl, rfl⟩

private theorem exec_safeERC20_tail_ok {X : DCtx} {d : DenoteState} {n : SafeERC20Names}
    (hsuc : lookupValue d.bindings n.sucVar = 1) :
    execStmtList X.oracle X.fields d
      [ .letVar n.tmpNot (.logicalNot (.localVar n.sucVar)),
        .ite (.localVar n.tmpNot)
          [ .letVar n.tmpAddr (.bitAnd (.bitAnd (.localVar n.tVar) (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1))),
            .requireError (.literal 0) n.errName [.localVar n.tmpAddr] ] [] ] =
      .continue { d with bindings := bindValue d.bindings n.tmpNot 0 } := by
  have hnot : evalExpr X.oracle X.fields d (.logicalNot (.localVar n.sucVar)) = some 0 := by
    rw [eval_logicalNot_of (by rw [eval_localVar, hsuc])]; rfl
  rw [execStmtList_cons, exec_letVar hnot]; dsimp only
  rw [execStmtList_singleton, exec_ite (by rw [eval_localVar, lookupValue_bindValue_eq]), if_neg (by decide)]; rfl

private theorem exec_safeERC20_tail_rev {X : DCtx} {d : DenoteState} {n : SafeERC20Names}
    {tok : Nat} {bytes : List UInt8} (hnd : n.distinct = true)
    (hsuc : lookupValue d.bindings n.sucVar = 0) (htok : lookupValue d.bindings n.tVar = tok)
    (ht160 : tok < 2 ^ 160) (herr : d.errors = X.errs)
    (hcb : customErrorBytes X.oracle X.errs n.errName [tok] = some bytes) :
    execStmtList X.oracle X.fields d
      [ .letVar n.tmpNot (.logicalNot (.localVar n.sucVar)),
        .ite (.localVar n.tmpNot)
          [ .letVar n.tmpAddr (.bitAnd (.bitAnd (.localVar n.tVar) (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1))),
            .requireError (.literal 0) n.errName [.localVar n.tmpAddr] ] [] ] =
      .revertWithData bytes := by
  have hne : n.tVar ≠ n.tmpNot := by
    simp [SafeERC20Names.distinct, SafeERC20Names.writtenVars, List.nodup_cons] at hnd; exact hnd.1.2.2.2.2.2.1
  have hnot : evalExpr X.oracle X.fields d (.logicalNot (.localVar n.sucVar)) = some 1 := by
    rw [eval_logicalNot_of (by rw [eval_localVar, hsuc])]; rfl
  set d1 := { d with bindings := bindValue d.bindings n.tmpNot 1 }
  have ht1 : evalExpr X.oracle X.fields d1 (.localVar n.tVar) = some tok := by
    rw [eval_localVar, lookupValue_bindValue_ne _ _ hne, htok]
  have hbit := eval_bitAnd_mask160 (eval_bitAnd_mask160 ht1 ht160) ht160
  rw [execStmtList_cons, exec_letVar hnot]; dsimp only
  rw [execStmtList_singleton, exec_ite (by rw [eval_localVar, lookupValue_bindValue_eq]), if_pos (by decide),
    execStmtList_cons, exec_letVar hbit]; dsimp only
  rw [execStmtList_singleton]; unfold execStmt
  have h0e : evalExpr X.oracle X.fields { d1 with bindings := bindValue d1.bindings n.tmpAddr tok } (.literal 0) = some 0 := by
    rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
  have hae : Denote.evalExprList X.oracle X.fields { d1 with bindings := bindValue d1.bindings n.tmpAddr tok }
      [.localVar n.tmpAddr] = some [tok] := by
    simp [Denote.evalExprList, eval_localVar]
  rw [h0e, hae]; simp [d1, herr, hcb]

/-! ## Unified model-side theorem (`execStmtList_safeERC20`) -/

/-- Argument-evaluation precondition for `SafeERC20` model statements. -/
def SafeERC20ArgsOK (X : DCtx) (d : DenoteState) (k : SafeERC20Kind) (n : SafeERC20Names)
    (argEs : List MExpr) (argVs : List Nat) : Prop :=
  match k, argEs, argVs with
  | .transfer, [dstE, amtE], [dst, amt] =>
      evalExpr X.oracle X.fields d dstE = some dst ∧ dst < 2 ^ 160 ∧ isSimpleArgMExpr n.writtenVars dstE = true ∧
      evalExpr X.oracle X.fields d amtE = some amt ∧ amt < 2 ^ 256 ∧ isSimpleArgMExpr n.writtenVars amtE = true
  | .transferFrom, [frmE, dstE, amtE], [frm, dst, amt] =>
      evalExpr X.oracle X.fields d frmE = some frm ∧ frm < 2 ^ 160 ∧ isSimpleArgMExpr n.writtenVars frmE = true ∧
      evalExpr X.oracle X.fields d dstE = some dst ∧ dst < 2 ^ 160 ∧ isSimpleArgMExpr n.writtenVars dstE = true ∧
      evalExpr X.oracle X.fields d amtE = some amt ∧ amt < 2 ^ 256 ∧ isSimpleArgMExpr n.writtenVars amtE = true
  | _, _, _ => False

private theorem setup_safeERC20_prefix_lks {d : DenoteState} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tok : Nat} (hnd : n.distinct = true) :
    let d4 := { d with bindings := bindValue (bindValue (bindValue (bindValue d.bindings
      n.tVar tok) n.sucVar 0) n.selVar (k.sel * 2 ^ 224)) n.fmpVar (d.world.memory 64).val }
    (∀ v, v ∉ n.writtenVars → lookupValue d4.bindings v = lookupValue d.bindings v) ∧
    lookupValue d4.bindings n.tVar = tok ∧
    lookupValue d4.bindings n.selVar = k.sel * 2 ^ 224 ∧
    lookupValue d4.bindings n.fmpVar = (d.world.memory 64).val := by
  intro d4
  have hnd' : n.tVar ≠ n.sucVar ∧ n.tVar ≠ n.selVar ∧ n.tVar ≠ n.fmpVar ∧ n.selVar ≠ n.fmpVar := by
    simp [SafeERC20Names.distinct, SafeERC20Names.writtenVars, List.nodup_cons] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.2.2.1.1⟩
  refine ⟨fun v hv => ?_, ?_, ?_, lookupValue_bindValue_eq _ _ _⟩
  · simp [SafeERC20Names.writtenVars] at hv
    simp [d4, lookupValue_bindValue_ne _ _ hv.1, lookupValue_bindValue_ne _ _ hv.2.1,
      lookupValue_bindValue_ne _ _ hv.2.2.1, lookupValue_bindValue_ne _ _ hv.2.2.2.1]
  · simp [d4, lookupValue_bindValue_ne _ _ hnd'.2.2.1, lookupValue_bindValue_ne _ _ hnd'.2.1,
      lookupValue_bindValue_ne _ _ hnd'.1]
  · simp [d4, lookupValue_bindValue_ne _ _ hnd'.2.2.2]

private theorem setup_safeERC20 {X : DCtx} {d : DenoteState} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tE : MExpr} {argEs : List MExpr} {tok : Nat} {argVs : List Nat}
    (hnd : n.distinct = true) (ht : evalExpr X.oracle X.fields d tE = some tok) (ht160 : tok < 2 ^ 160)
    (hargs : SafeERC20ArgsOK X d k n argEs argVs) :
    let cd := safeERC20Calldata k argVs; let a0 := argVs.headD 0
    ∃ dPre, execStmtList X.oracle X.fields d (safeERC20SetupMStmts k n tE argEs) = .continue dPre ∧
      cd.length = k.inSize ∧ a0 < 2 ^ 160 ∧
      BytesObs dPre.world.byteMemory 0 cd ∧ BytesObs dPre.world.byteMemory 0 (w32 (safeERC20InitW0 k.sel a0)) ∧
      lookupValue dPre.bindings n.tVar = tok ∧ lookupValue dPre.bindings n.fmpVar = (d.world.memory 64).val ∧
      (∀ v, v ∉ n.writtenVars → lookupValue dPre.bindings v = lookupValue d.bindings v) ∧
      dPre.world.storageWords = d.world.storageWords ∧ dPre.world.accountWorld = d.world.accountWorld ∧
      dPre.world.events = d.world.events ∧ dPre.world.sender = d.world.sender ∧
      dPre.world.thisAddress = d.world.thisAddress ∧ dPre.world.txOrigin = d.world.txOrigin ∧
      dPre.world.chainId = d.world.chainId ∧ dPre.world.msgValue = d.world.msgValue ∧
      dPre.world.blockTimestamp = d.world.blockTimestamp ∧ dPre.world.blockNumber = d.world.blockNumber ∧
      dPre.world.baseFee = d.world.baseFee ∧ dPre.world.gasPrice = d.world.gasPrice ∧
      dPre.byteCallAdversary = d.byteCallAdversary ∧ dPre.byteCallGas = d.byteCallGas ∧
      dPre.immutable = d.immutable ∧ dPre.selector = d.selector ∧ dPre.errors = d.errors := by
  have hpre := exec_safeERC20_prefix (X := X) (d := d) (k := k) (n := n) ht ht160
  obtain ⟨hlkOther, hlkT, hlkSel, hlkFmp⟩ := setup_safeERC20_prefix_lks (d := d) (k := k) (tok := tok) hnd
  cases k with
  | transfer =>
      rcases argEs with _ | ⟨dstE, _ | ⟨amtE, _ | _⟩⟩ <;> rcases argVs with _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩ <;> try exact hargs.elim
      obtain ⟨hd, hd160, hdS, ha, ha256, haS⟩ := hargs
      obtain ⟨w3, hst, hcd, hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := exec_safeTransfer_stores hlkSel
        ((evalExpr_simpleArg_eq hdS hlkOther rfl rfl).trans hd) hd160
        ((evalExpr_simpleArg_eq haS hlkOther rfl rfl).trans ha) ha256 hdS haS
      have hlen : (safeERC20Calldata .transfer [dst, amt]).length = SafeERC20Kind.transfer.inSize := by
        rw [safeERC20Calldata, List.length_append, List.length_append, length_wordToBytesBE, length_w32, length_w32]; decide
      refine ⟨{ d with world := w3, bindings := bindValue (bindValue (bindValue (bindValue d.bindings n.tVar tok) n.sucVar 0) n.selVar (SafeERC20Kind.transfer.sel * 2 ^ 224)) n.fmpVar (d.world.memory 64).val },
        ?_, hlen, hd160, hcd, hw0, hlkT, hlkFmp, hlkOther, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, rfl, rfl, rfl, rfl⟩
      unfold safeERC20SetupMStmts; rw [execStmtList_append_continue _ hpre]; exact hst
  | transferFrom =>
      rcases argEs with _ | ⟨frmE, _ | ⟨dstE, _ | ⟨amtE, _ | _⟩⟩⟩ <;>
        rcases argVs with _ | ⟨frm, _ | ⟨dst, _ | ⟨amt, _ | _⟩⟩⟩ <;> try exact hargs.elim
      obtain ⟨hf, hf160, hfS, hd, hd160, hdS, ha, ha256, haS⟩ := hargs
      obtain ⟨w4, hst, hcd, hw0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := exec_safeTransferFrom_stores hlkSel
        ((evalExpr_simpleArg_eq hfS hlkOther rfl rfl).trans hf) hf160
        ((evalExpr_simpleArg_eq hdS hlkOther rfl rfl).trans hd) hd160
        ((evalExpr_simpleArg_eq haS hlkOther rfl rfl).trans ha) ha256 hfS hdS haS
      have hlen : (safeERC20Calldata .transferFrom [frm, dst, amt]).length = SafeERC20Kind.transferFrom.inSize := by
        rw [safeERC20Calldata, List.length_append, List.length_append, List.length_append,
          length_wordToBytesBE, length_w32, length_w32, length_w32]; decide
      refine ⟨{ d with world := w4, bindings := bindValue (bindValue (bindValue (bindValue d.bindings n.tVar tok) n.sucVar 0) n.selVar (SafeERC20Kind.transferFrom.sel * 2 ^ 224)) n.fmpVar (d.world.memory 64).val },
        ?_, hlen, hf160, hcd, hw0, hlkT, hlkFmp, hlkOther, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, rfl, rfl, rfl, rfl⟩
      unfold safeERC20SetupMStmts; rw [execStmtList_append_continue _ hpre]; exact hst

private def safeERC20PostTailMStmts (k : SafeERC20Kind) (n : SafeERC20Names) : List MStmt :=
  (.ite (.logicalNot (.eq (.logicalNot (.bitAnd (.localVar n.sucVar) (.eq (.mload (.literal 0)) (.literal 1)))) (.literal 0)))
    [ .ite (.logicalNot (.eq (.bitAnd (.logicalNot (.localVar n.sucVar)) (.literal 1)) (.literal 0))) [.revertReturndata] [],
      .ecm (Compiler.ECM.SolidityExtCodeSize.module n.rCode) [.localVar n.tVar],
      .assignVar n.sucVar (.bitAnd (.localVar n.sucVar) (.bitAnd (.logicalNot .returndataSize) (.gt (.localVar n.rCode) (.literal 0)))) ] []) ::
  safeERC20PostCleanMStmts k n ++
  [ .letVar n.tmpNot (.logicalNot (.localVar n.sucVar)),
    .ite (.localVar n.tmpNot)
      [ .letVar n.tmpAddr (.bitAnd (.bitAnd (.localVar n.tVar) (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1))),
        .requireError (.literal 0) n.errName [.localVar n.tmpAddr] ] [] ]

private def safeERC20CleanWorld (k : SafeERC20Kind) (w : Verity.ContractState) (fmp : Verity.Core.Uint256) : Verity.ContractState :=
  let w1 := w.writePhysicalMemoryValue 64 fmp
  match k with
  | .transfer => w1
  | .transferFrom => w1.writePhysicalMemoryValue 96 (Verity.Core.Uint256.ofNat 0)

private theorem execStmtList_safeERC20_ok_step {X : DCtx} {d dPre dCall : DenoteState}
    {k : SafeERC20Kind} {n : SafeERC20Names} {tok a0 : Nat} {resp : CallResponse}
    (hnd : n.distinct = true) (ht160 : tok < 2 ^ 160)
    (hlkT : lookupValue dPre.bindings n.tVar = tok) (hlkFmp : lookupValue dPre.bindings n.fmpVar = (d.world.memory 64).val)
    (hBCall : dCall.bindings = bindValue (bindValue dPre.bindings n.rCall 1) n.sucVar 1)
    (hRetCall : dCall.world.rawReturndata = some resp.returnData.data.toList)
    (hMem0 : (dCall.world.memory 0).val = safeERC20ScW0 k.sel a0 resp.returnData.data.toList)
    (hwrC : WorldRel X.ctx.self dCall.world resp.postWorld) :
    let ret := resp.returnData.data.toList
    let codeLen := ((((resp.postWorld.accounts.get? (wordToAddress tok)).getD default).codeBytes.data.toList).length)
    let w2 := safeERC20CleanWorld k dCall.world (d.world.memory 64)
    ∃ bs', execStmtList X.oracle X.fields dCall (safeERC20PostTailMStmts k n) =
      execStmtList X.oracle X.fields { dCall with world := w2, bindings := bs' }
        [ .letVar n.tmpNot (.logicalNot (.localVar n.sucVar)),
          .ite (.localVar n.tmpNot) [ .letVar n.tmpAddr (.bitAnd (.bitAnd (.localVar n.tVar) (.literal (2 ^ 160 - 1))) (.literal (2 ^ 160 - 1))),
            .requireError (.literal 0) n.errName [.localVar n.tmpAddr] ] [] ] ∧
      lookupValue bs' n.sucVar = (if safeERC20PostOk k a0 ret codeLen then 1 else 0) ∧
      lookupValue bs' n.tVar = tok ∧
      (∀ v, v ≠ n.rCode → v ≠ n.sucVar → lookupValue bs' v = lookupValue dCall.bindings v) ∧
      w2.memory 64 = d.world.memory 64 ∧ Compiler.CompilationModel.PhysicalMemory.Coherent w2 ∧
      w2.storageWords = dCall.world.storageWords ∧ w2.accountWorld = dCall.world.accountWorld ∧
      w2.events = dCall.world.events := by
  intro ret codeLen w2
  have hneSF : n.fmpVar ≠ n.sucVar ∧ n.fmpVar ≠ n.rCall ∧ n.tVar ≠ n.sucVar ∧ n.tVar ≠ n.rCall ∧ n.fmpVar ≠ n.rCode ∧ n.tVar ≠ n.rCode := by
    simp [SafeERC20Names.distinct, SafeERC20Names.writtenVars, List.nodup_cons] at hnd
    exact ⟨Ne.symm hnd.2.1.2.1, hnd.2.2.2.1.1, hnd.1.1, hnd.1.2.2.2.1, hnd.2.2.2.1.2.1, hnd.1.2.2.2.2.1⟩
  have hCodeEq : (dCall.world.accountWorld (Verity.Core.Address.ofNat tok)).code.length = codeLen := by
    obtain ⟨_, hCodeFn⟩ := hwrC; simpa [codeLen] using (congrArg List.length (hCodeFn tok ht160)).symm
  have htC : lookupValue dCall.bindings n.tVar = tok := by
    rw [hBCall, lookupValue_bindValue_ne _ _ hneSF.2.2.1, lookupValue_bindValue_ne _ _ hneSF.2.2.2.1, hlkT]
  obtain ⟨bs', hIte, hSucB, hOthB⟩ := exec_safeERC20_ite_ok hnd (by rw [hBCall]; exact lookupValue_bindValue_eq _ _ _) htC hRetCall
  have hOkEq : (decide ((dCall.world.memory 0).val = 1) ||
      (decide (ret.length % 2 ^ 256 = 0) && decide ((dCall.world.accountWorld (Verity.Core.Address.ofNat tok)).code.length > 0))) =
      safeERC20PostOk k a0 ret codeLen := by rw [hMem0, hCodeEq]; rfl
  rw [hOkEq] at hSucB
  have hFmpB : lookupValue bs' n.fmpVar = (d.world.memory 64).val := by
    rw [hOthB _ hneSF.2.2.2.2.1 hneSF.1, hBCall, lookupValue_bindValue_ne _ _ hneSF.1, lookupValue_bindValue_ne _ _ hneSF.2.1, hlkFmp]
  obtain ⟨hCl, h64, hCoh, hSt2, hAc2, hEv2⟩ := exec_safeERC20_postClean (X := X) (d := { dCall with bindings := bs' }) (k := k) hFmpB
  refine ⟨bs', ?_, hSucB, by rw [hOthB _ hneSF.2.2.2.2.2 hneSF.2.2.1, htC], hOthB, h64, hCoh, hSt2, hAc2, hEv2⟩
  unfold safeERC20PostTailMStmts; rw [List.cons_append, execStmtList_cons, hIte]; dsimp only
  rw [execStmtList_append_continue _ hCl]; rfl

private theorem execStmtList_safeERC20_ok_branch {X : DCtx} {A : Adv} {gas : Nat}
    {d0 d dPre dCall : DenoteState} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tok a0 : Nat} {resp : CallResponse} {errBytes : List UInt8}
    (hnd : n.distinct = true) (ht160 : tok < 2 ^ 160)
    (hlkT : lookupValue dPre.bindings n.tVar = tok) (hlkFmp : lookupValue dPre.bindings n.fmpVar = (d.world.memory 64).val)
    (hlkO : ∀ v, v ∉ n.writtenVars → lookupValue dPre.bindings v = lookupValue d.bindings v)
    (hev : dPre.world.events = d.world.events) (himmP : dPre.immutable = d.immutable)
    (hselP : dPre.selector = d.selector) (herrP : dPre.errors = d.errors) (herr : d.errors = X.errs)
    (hcb : customErrorBytes X.oracle X.errs n.errName [tok] = some errBytes)
    (hBCall : dCall.bindings = bindValue (bindValue dPre.bindings n.rCall 1) n.sucVar 1)
    (hRetCall : dCall.world.rawReturndata = some resp.returnData.data.toList)
    (hMem0 : (dCall.world.memory 0).val = safeERC20ScW0 k.sel a0 resp.returnData.data.toList)
    (hwrC : WorldRel X.ctx.self dCall.world resp.postWorld) (hEnvC : EnvFixed d0 dCall)
    (hEvC : dCall.world.events = dPre.world.events)
    (hAdvC : dCall.byteCallAdversary = some A) (hGasC : dCall.byteCallGas = some gas)
    (hImmC : dCall.immutable = dPre.immutable) (hSelC : dCall.selector = dPre.selector) (hErrC : dCall.errors = dPre.errors) :
    let ret := resp.returnData.data.toList
    let codeLen := ((((resp.postWorld.accounts.get? (wordToAddress tok)).getD default).codeBytes.data.toList).length)
    if !safeERC20PostOk k a0 ret codeLen then execStmtList X.oracle X.fields dCall (safeERC20PostTailMStmts k n) = .revertWithData errBytes
    else ∃ d', execStmtList X.oracle X.fields dCall (safeERC20PostTailMStmts k n) = .continue d' ∧
      WorldRel X.ctx.self d'.world resp.postWorld ∧ EnvFixed d0 d' ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧ d'.world.memory 64 = d.world.memory 64 ∧
      d'.world.events = d.world.events ∧ d'.byteCallAdversary = some A ∧ d'.byteCallGas = some gas ∧
      d'.immutable = d.immutable ∧ d'.selector = d.selector ∧ d'.errors = d.errors ∧
      (∀ v, v ∉ n.writtenVars → lookupValue d'.bindings v = lookupValue d.bindings v) := by
  intro ret codeLen
  obtain ⟨bs', hStep, hSucB, htB, hOthB, h64, hCoh, hSt2, hAc2, hEv2⟩ :=
    execStmtList_safeERC20_ok_step hnd ht160 hlkT hlkFmp hBCall hRetCall hMem0 hwrC
  cases hp : safeERC20PostOk k a0 ret codeLen with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]; rw [hStep]
      exact exec_safeERC20_tail_rev hnd (by rw [hp] at hSucB; exact hSucB) htB ht160 (hErrC.trans (herrP.trans herr)) hcb
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hStep]
      refine ⟨_, exec_safeERC20_tail_ok (by rw [hp] at hSucB; exact hSucB), worldRel_of_eq_storage_code hwrC hSt2 hAc2,
        envFixed_of_eq_all hEnvC (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> rfl)
          (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> rfl) rfl,
        hCoh, h64, hEv2.trans (hEvC.trans hev), hAdvC, hGasC, hImmC.trans himmP, hSelC.trans hselP, hErrC.trans herrP, fun v hv => ?_⟩
      have hv' : v ≠ n.tVar ∧ v ≠ n.sucVar ∧ v ≠ n.selVar ∧ v ≠ n.fmpVar ∧
          v ≠ n.rCall ∧ v ≠ n.rCode ∧ v ≠ n.tmpNot ∧ v ≠ n.tmpAddr := by simpa [SafeERC20Names.writtenVars] using hv
      rw [lookupValue_bindValue_ne _ _ hv'.2.2.2.2.2.2.1, hOthB _ hv'.2.2.2.2.2.1 hv'.2.1,
        hBCall, lookupValue_bindValue_ne _ _ hv'.2.1, lookupValue_bindValue_ne _ _ hv'.2.2.2.2.1, hlkO v hv]

/-- **Main model-side theorem for Rule E3c (`SafeERC20.safeTransfer` & `safeTransferFrom`)**:
    characterizes the exact 3-way outcome of `safeERC20MStmts` against `ans (scCallQuery ...)`. -/
theorem execStmtList_safeERC20 {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {d0 d : DenoteState} {rt : Runtime} {k : SafeERC20Kind} {n : SafeERC20Names}
    {tE : MExpr} {argEs : List MExpr} {tok : Nat} {argVs : List Nat} {errBytes : List UInt8}
    (hnd : n.distinct = true) (hself : X.ctx.self = d.world.thisAddress.val)
    (ht : evalExpr X.oracle X.fields d tE = some tok) (ht160 : tok < 2 ^ 160)
    (hargs : SafeERC20ArgsOK X d k n argEs argVs)
    (hAdv : d.byteCallAdversary = some A) (hGas : d.byteCallGas = some gas)
    (hEnv : EnvFixed d0 d) (hwr : WorldRel X.ctx.self d.world (snapshotWorld X.ctx rt.state))
    (herr : d.errors = X.errs) (hcb : customErrorBytes X.oracle X.errs n.errName [tok] = some errBytes)
    (hCorr : EnvCorr X.ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) :
    let cd := safeERC20Calldata k argVs; let a0 := argVs.headD 0
    let resp : CallResponse := ans (scCallQuery X.ctx rt .call (normWord tok) cd)
    let ret := resp.returnData.data.toList
    let codeLen := ((((resp.postWorld.accounts.get? (wordToAddress tok)).getD default).codeBytes.data.toList).length)
    if !resp.success then
      execStmtList X.oracle X.fields d (safeERC20MStmts k n tE argEs) = .revertWithData ret
    else if !safeERC20PostOk k a0 ret codeLen then
      execStmtList X.oracle X.fields d (safeERC20MStmts k n tE argEs) = .revertWithData errBytes
    else
      ∃ d', execStmtList X.oracle X.fields d (safeERC20MStmts k n tE argEs) = .continue d' ∧
        WorldRel X.ctx.self d'.world resp.postWorld ∧ EnvFixed d0 d' ∧
        Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧
        d'.world.memory 64 = d.world.memory 64 ∧ d'.world.events = d.world.events ∧
        d'.byteCallAdversary = some A ∧ d'.byteCallGas = some gas ∧
        d'.immutable = d.immutable ∧ d'.selector = d.selector ∧ d'.errors = d.errors ∧
        (∀ v, v ∉ n.writtenVars → lookupValue d'.bindings v = lookupValue d.bindings v) := by
  intro cd a0 resp ret codeLen
  obtain ⟨dPre, hPre, hcdLen, ha0, hObsCd, hObsW0, hlkT, hlkFmp, hlkO, hst, hac, hev, hsd, hth,
    htx, hch, hmv, hts, hbn, hbf, hgp, hadvP, hgasP, himmP, hselP, herrP⟩ := setup_safeERC20 hnd ht ht160 hargs
  obtain ⟨dCall, hCall, hBCall, hRetCall, hOkCall, hAdvC, hGasC, hImmC, hSelC, hErrC⟩ :=
    exec_safeERC20_call ht160 ha0 hcdLen (hself.trans (congrArg (·.val) hth.symm)) hlkT (hadvP.trans hAdv) (hgasP.trans hGas)
      (envFixed_of_eq_all hEnv hsd hth htx hch hmv hts hbn hbf hgp himmP)
      (worldRel_of_eq_storage_code hwr hst hac) hObsCd hObsW0 hCorr hEvA hTxA
  have hCallSplit : ∀ (a b c : MStmt) (tl : List MStmt), ([a, b, c] ++ tl) = ([a, b] ++ (c :: tl)) := fun _ _ _ _ => rfl
  unfold safeERC20MStmts; rw [List.append_assoc, List.append_assoc, execStmtList_append_continue _ hPre,
    hCallSplit, execStmtList_append_continue _ hCall]
  cases hs : resp.success with
  | false =>
      simp only [Bool.not_false, ↓reduceIte, execStmtList_cons]
      rw [exec_safeERC20_ite_fail (by rw [hBCall, hs]; exact lookupValue_bindValue_eq _ _ _) hRetCall]
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hMem0, hwrC, hEnvC, hEvC⟩ := hOkCall hs
      exact execStmtList_safeERC20_ok_branch hnd ht160 hlkT hlkFmp hlkO hev himmP hselP herrP herr hcb
        (by dsimp only [resp, cd] at hs; simpa [hs] using hBCall) hRetCall hMem0 hwrC hEnvC hEvC hAdvC hGasC hImmC hSelC hErrC

end VeritySolidCore.Direct.Bytes
