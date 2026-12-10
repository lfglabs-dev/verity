import VeritySolidCore.EntrySim

/-!
# Extension stubs: per-construct simulation lemmas beyond the core fragment

Every lemma here is a statement a later proof agent fills in; each `sorry` is
marked `-- STUB(<family>)`. The protocol for a family (see `DESIGN.md` §8):

1. prove the stub (using `VeritySolidCore.Core.*` step lemmas, adding new ones
   there and tagging monad/word facts `@[solidcore_simps]`);
2. add the corresponding constructor to `AtomCorr`/`ExprCorr`/`StmtCorr`
   (`VeritySolidCore.Translation`);
3. add the case to `expr_sim`/`stmt_sim` (it is this lemma);
4. extend the walking-skeleton style examples.

Nothing outside this file depends on these stubs: `entry_sim`, `expr_sim`,
`stmt_sim` and the counter theorems are `sorry`-free.
-/

namespace VeritySolidCore.Bridge.Stubs

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel (PackedBits)
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value State RevertData StorageField
  StorageLayout CastKind StorageReadMode LValue FunctionTable FunctionDef)
open VeritySolidCore.Bridge VeritySolidCore.Core

variable {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
  {st : SolState} {ctx : Context} {rt : Runtime}

/-! ## Family `narrow-arith`: `uintN`, `N < 256` -/

/-- Checked `uintN` addition of two locals: SolidCore adds at 256 bits and then
    `uintCleanup N` (checked: `Panic(0x11)` when the sum leaves `[0, 2^N)`). -/
theorem add_uintN_sim {bits : Nat} (h0 : 0 < bits) (h : bits < 256) {x y : String}
    (hR : StateRel { vars := [(x, .uintN bits), (y, .uintN bits)] } st ctx rt) :
    ExprOut ctx rt (.castOp CastKind.uintCleanup bits
        (.binary SolidCore.Solidity.Source.BinaryOp.add (.var x) (.var y))) (.uintN bits) st
      (evalExpr fuel c oracle assumed st
        (.binOp .add (.uintN bits) true (.var x (.uintN bits)) (.var y (.uintN bits)))).toOne := by
  sorry -- STUB(narrow-arith)

/-! ## Family `signed-arith`: `intN` (SolidCore `Value.int`) -/

/-- Checked `int256` addition of two locals (`Value.int` operands; overflow is
    `Panic(0x11)` on signed overflow). -/
theorem add_int256_sim {x y : String}
    (hR : StateRel { vars := [(x, .intN 256), (y, .intN 256)] } st ctx rt) :
    ExprOut ctx rt (.binary SolidCore.Solidity.Source.BinaryOp.add (.var x) (.var y))
      (.intN 256) st
      (evalExpr fuel c oracle assumed st
        (.binOp .add (.intN 256) true (.var x (.intN 256)) (.var y (.intN 256)))).toOne := by
  sorry -- STUB(signed-arith)

/-! ## Family `storage-packed` (top-level packed state variables)

Packed members reached through a bound storage pointer are proved (`LeafRead.packed`,
`leafRead_sim`); a packed *top-level* state variable is read by name
(`StorageField.isPacked`) and remains a stub. -/

/-- `f` is a persistent packed scalar realising SolAST's `(slot c, packed pb)`. -/
structure PackedScalarAt (f : StorageField) (c : SWord) (pb : PackedBits) : Prop where
  slot : f.slot = c.val
  persistent : f.transient = false
  offset : f.packedOffset * 8 = pb.offset
  width : f.packedBytes * 8 = pb.width
  narrow : f.packedBytes < 32
  layout : ∃ ty, f.layout? = some (StorageLayout.packedScalar f.packedOffset f.packedBytes false ty)

/-- A packed unsigned read: SolAST shifts and masks the slot word; SolidCore reads
    the field's byte lane. -/
theorem read_packed_sim {L : Layout} {f : StorageField} {slot : SWord} {pb : PackedBits}
    {bits : Nat} (hL : ctx.storageFields = L) (hf : FieldFor L f.name f)
    (hp : PackedScalarAt f slot pb) (hb : pb.width = bits)
    (hR : StateRel { vars := [] } st ctx rt) :
    ExprOut ctx rt (.storageRead StorageReadMode.ref f.name []) (.uintN bits) st
      (evalExpr fuel c oracle assumed st
        (.storageRead (.topSlot slot (.uintN bits)) (some pb) (.uintN bits))).toOne := by
  sorry -- STUB(storage-packed)

/-! ## Family `storage-mapping` (top-level mappings)

Mappings reached through a bound storage pointer (ERC-7201) are proved
(`SlotCorr.map`, `slot_sim`); a mapping that is a top-level state variable is read by
SolidCore's named `storageRead .element` and remains a stub. -/

/-- `mapping(uint256 => uint256)` element read: SolAST's `mapIndex` slot arithmetic
    versus SolidCore's named one-step element read. -/
theorem read_mapping_sim {L : Layout} {f : StorageField} {slot : SWord} {x : String}
    (hL : ctx.storageFields = L) (hf : FieldFor L f.name f) (hslot : f.slot = slot.val)
    (hlay : f.layout? = some (StorageLayout.mapping SolidCore.Solidity.Source.Ty.uint256
      (StorageLayout.scalar SolidCore.Solidity.Source.Ty.uint256)))
    (hMap : MappingSlotAgrees oracle)
    (hR : StateRel { vars := [(x, .uintN 256)] } st ctx rt) :
    ExprOut ctx rt (.storageRead StorageReadMode.element f.name [.var x]) (.uintN 256) st
      (evalExpr fuel c oracle assumed st
        (.storageRead (.mapIndex (.topSlot slot (.uintN 256)) (.var x (.uintN 256)) (.uintN 256)
          (.uintN 256)) none (.uintN 256))).toOne := by
  sorry -- STUB(storage-mapping)

/-! ## Family `require-assert`

`require(cond, E(args))` (`StmtCorr.requireCustom`) and `assert(cond)`
(`StmtCorr.assertStmt`) are proved in `stmt_sim`; `require(cond, "msg")` remains. -/

/-- `require(cond, "msg")`: SolAST reverts with `Error(msg)` bytes; SolidCore with
    `RevertData.error msg`, ABI-encoded identically. -/
theorem reqString_sim {P : SolidCore.Solidity.Source.Contract} {L : Layout} {Γ : TyEnv}
    {table : FunctionTable} {cond : SolExpr} {cc : CExpr} {msg : String}
    (hc : ExprCorr L Γ cond cc .bool) (hL : ctx.storageFields = L) (hR : StateRel Γ st ctx rt) :
    StmtOut P Γ [.uintN 256] ctx rt st (StmtEvals table ctx rt (.requireStmt cc (some msg)))
      (evalStmt fuel c oracle assumed none st (.reqString cond msg)) := by
  sorry -- STUB(require-assert)

/-! ## Family `locals` (declarations thread the typed environment) -/

/-- `uint256 x = e;`: SolidCore declares `x` in the current scope. The output
    environment is `(x, uint256) :: Γ`; `StmtOut` must be generalised to an
    output environment before this becomes a `StmtCorr` constructor. -/
theorem declLocal_sim {P : SolidCore.Solidity.Source.Contract} {L : Layout} {Γ : TyEnv}
    {table : FunctionTable} {x : String} {e : SolExpr} {ce : CExpr}
    (hx : ∀ ty, (x, ty) ∉ Γ.vars) (he : ExprCorr L Γ e ce (.uintN 256))
    (hL : ctx.storageFields = L) (hR : StateRel Γ st ctx rt) :
    match evalStmt fuel c oracle assumed none st (.declLocal x (.uintN 256) (some e)) with
    | .cont st' => ∃ rt', StmtEvals table ctx rt
        (.varDecl SolidCore.Solidity.Source.Ty.uint256 x (some ce)) (.normal rt') ∧
        StateRel { Γ with vars := (x, .uintN 256) :: Γ.vars } st' ctx rt'
    | .rev bytes _ => ∃ rt' rd, StmtEvals table ctx rt
        (.varDecl SolidCore.Solidity.Source.Ty.uint256 x (some ce)) (.reverted rt' rd) ∧
        RevertRel P bytes rd
    | _ => True := by
  sorry -- STUB(locals)

/-! ## Family `internal-call` -/

/-- An internal call with no return value, given that the callee body simulates
    (the hypothesis is what the mutual induction over the call graph supplies; it
    is decreasing in SolAST's call fuel and in SolidCore's statement fuel). -/
theorem internalCall_stmt_sim {P : SolidCore.Solidity.Source.Contract} {Γ : TyEnv}
    {table : FunctionTable} {f : String} {args : List SolExpr} {cargs : List CExpr}
    {L : Layout} (ha : AtomListCorr L Γ args cargs) (hL : ctx.storageFields = L)
    (hR : StateRel Γ st ctx rt)
    (hCallee : ∀ (fuel' : Nat) (st₀ : SolState) (rt₀ : Runtime) (fn : SolFunction),
      c.findFn? f = some fn → fuel' < fuel →
      StateRel { vars := fn.params.map (fun p => (p.name, p.ty)) } st₀ ctx rt₀ →
      StmtOut P { vars := fn.params.map (fun p => (p.name, p.ty)) } [] ctx rt₀ st₀
        (StmtListEvals table ctx rt₀ ((table.lookup? f).map (fun g => [g.body]) |>.getD []))
        (evalStmtList fuel' c oracle assumed none st₀ fn.body)) :
    StmtOut P Γ [.uintN 256] ctx rt st (StmtEvals table ctx rt (.internalCall [] f cargs))
      (evalStmt fuel c oracle assumed none st (.exprStmt (.internalCall f args []))) := by
  sorry -- STUB(internal-call)

/-! ## Family `abi-dispatch` -/

/-- Calldata entry: selector dispatch, ABI decoding of `uint256` arguments and ABI
    encoding of the `uint256` result around `FunctionDef.call?`. Composing it
    with `entry_sim` moves the bridge's endpoint from `FunctionDef.call?` to
    SolidCore's top-level `ABI.Contract.callCalldata*?`. -/
theorem callCalldata_of_call {P : SolidCore.Solidity.Source.Contract} {cfn : FunctionDef}
    {fuel : Nat} {base : Context} {cs cs' : State} {self sender value sel : Nat}
    {args : List SWord} {w : SWord}
    (hFind : P.findFunctionBySelector? sel = some cfn) (hSel : sel < 2 ^ 32)
    (hParams : cfn.params.map (·.ty) = List.replicate args.length SolidCore.Solidity.Source.Ty.uint256)
    (hRets : cfn.returns.map (·.ty) = [SolidCore.Solidity.Source.Ty.uint256])
    (hCall : cfn.call? fuel P.table
      (SolidCore.Solidity.Source.ABI.Contract.callContextAtWithBase P base self sender value
        (SolidCore.Solidity.Source.ABI.encodeSelector sel ++
          (args.map (·.val)).flatMap SolidCore.Solidity.Source.ABI.encodeWord))
      cs (args.map (fun a => Value.word a.val)) = some (.returned cs' [Value.word w.val])) :
    SolidCore.Solidity.Source.ABI.Contract.callCalldataAtFromWithContext? fuel P base cs self
        sender value
        (SolidCore.Solidity.Source.ABI.encodeSelector sel ++
          (args.map (·.val)).flatMap SolidCore.Solidity.Source.ABI.encodeWord) =
      some { success := true, output := SolidCore.Solidity.Source.ABI.encodeWord w.val,
             state := cs' } := by
  sorry -- STUB(abi-dispatch)

/-! ## Family `tau` -/

/-- τ's storage atom is accepted by the relation once the chosen field is an
    unpacked persistent `uint256` scalar and the first field of its name. -/
theorem tauAtom_corr_storage {L : Layout} {Γ : TyEnv} {c₀ : SWord} {ce : CExpr}
    (h : tauAtom L (.storageRead (.topSlot c₀ (.uintN 256)) none (.uintN 256)) = some ce)
    (hFields : ∀ f ∈ L, f.slot = c₀.val → FieldFor L f.name f ∧ ScalarU256At f c₀) :
    AtomCorr L Γ (.storageRead (.topSlot c₀ (.uintN 256)) none (.uintN 256)) ce (.uintN 256) := by
  sorry -- STUB(tau)

end VeritySolidCore.Bridge.Stubs
