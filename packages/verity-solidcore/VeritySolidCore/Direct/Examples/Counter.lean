import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.Examples.ImportedCounterCore
import Contracts.SolidityImportSmoke.SolAstCert.Counter

/-!
# The imported counter, by the direct checker

`Contracts/SolidityImportSmoke/SolAstCert/Counter.sol`: a `uint256` field, a view getter, and
a setter with a custom-error `require` and a checked add. The model is `counterImp.model`
(the `solidity_import` macro, in this module's import); the SolidCore functions are SolidCore's
lowering (`ImportedCounterCore`, `#guard`-checked against its front end).
-/

namespace VeritySolidCore.Direct.Examples.Counter

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Core VeritySolidCore.Bridge
open VeritySolidCore.Direct.Examples.ImportedCounterCore
open Contracts.SolidityImportSmoke.SolAstCert.Counter

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((counterImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields counterImp.model) counterImp.model.errors core
  core.table counterImp.model.events true none

/-- `get()`. -/
def getCert : DFnCert where
  rets := [.uintN 256]
  body := .block (.cons 0 .skip (.exit (.block (.exit (.ret1 (.cleanup (.letT .storageField)))))))

/-- `add(delta)`: the parameter re-cleanup, `require(delta < 1000, TooLarge(delta))`, then
    `count = count + delta` with the model's overflow guard against SolidCore's checked `+`. -/
def addCert : DFnCert where
  void := true
  params := [⟨"delta", "delta", 256, false⟩]
  assume := { errors := [("TooLarge", [256])] }
  body := .block (.cons 0 (.selfCleanup 0) (.cons 7 (.block
    (.cons 2 (.require (.letT (.lt 0 (.local 0) (.lit 256))))
    (.cons 5 (.setStorage (.cleanup (.cleanup (.letT (.checkedAdd 1 (.cleanup (.letT .storageField))
      (.cleanup (.local 0))))))) .nil))) .nil))

theorem get_cert : chkFn st getCert (body "get") getCore = true := by decide +kernel
theorem add_cert : chkFn st addCert (body "add") addCore = true := by decide +kernel

/-- The model's bytes for `TooLarge(w)` are SolidCore's encoding of its custom revert datum,
    given the selector's Keccak fact. -/
theorem tooLarge_agrees {oracle : DenoteOracle} {ctx : Context}
    (hSel : ErrorSelectorAgrees oracle "TooLarge(uint256)" 525163198) :
    ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) "TooLarge" [256] := by
  intro ws hfit
  match ws, hfit with
  | [w], ⟨hw, _⟩ =>
    have hd : SolidCore.Solidity.Source.ABI.Contract.findErrorDecl? core "TooLarge" =
        some { name := "TooLarge", selector := 525163198, fields := [.uint256] } := by
      simp [SolidCore.Solidity.Source.ABI.Contract.findErrorDecl?, core]
    have he := encodeRevertData_custom_uint256 core (ws := [w]) hd rfl
    have hw' : w < 115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
      pow256_eq ▸ hw
    have h1 : "TooLarge(".toByteArray.data.toList ++ ("uint256".toByteArray.data.toList ++
        ")".toByteArray.data.toList) = "TooLarge(uint256)".toByteArray.data.toList := by decide
    have h2 : "TooLarge(".utf8ByteSize + ("uint256".utf8ByteSize + ")".utf8ByteSize) =
        "TooLarge(uint256)".utf8ByteSize := by decide
    refine ⟨(wordBytes (oracleBytesHash oracle "TooLarge(uint256)".toUTF8.data.toList)).take 4 ++
      wordBytes w, ?_, ?_⟩
    · have herrs : counterImp.model.errors = [{ name := "TooLarge", params := [.uint256] }] := rfl
      simp [customErrorBytes, st, herrs, customErrorScalarType, errorScalarType,
        customErrorArgWord, oracleBytesHash, Nat.mod_eq_of_lt hw', h1, h2]
    · simp only [List.map_cons, List.map_nil] at he
      simp only [RevertRel, SolidCore.Solidity.Source.RevertData.untagFixedBytes, List.map_cons,
        List.map_nil, Value.untagFixedBytes, he, st]
      simp only [List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold ErrorSelectorAgrees at hSel
      rw [hSel, encodeWord_eq_wordBytes hw]

/-- **`get()`**, direct. -/
theorem counter_get_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields) :
    DirectAgrees oracle (effectiveFields counterImp.model) counterImp.model.errors
      counterImp.model.events (body "get")
      core core.table getCore world bindings bc imm ctx cs [] :=
  directCert_sound (ws := []) get_cert hS hEnv hV0 hL trivial (fun _ h => absurd h nofun)
    nofun nofun nofun nofun nofun

/-- **`add(delta)`**, direct: success with the updated count, the `TooLarge` revert, and the
    overflow panic, all at once. -/
theorem counter_add_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {d : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hb : lookupValue bindings "delta" = d) (hd : d < 2 ^ 256)
    (hcd : world.calldata[0]? = some d)
    (hSel : ErrorSelectorAgrees oracle "TooLarge(uint256)" 525163198) :
    DirectAgrees oracle (effectiveFields counterImp.model) counterImp.model.errors
      counterImp.model.events (body "add")
      core core.table addCore world bindings bc imm ctx cs [Value.word d] :=
  directCert_sound (ws := [d]) add_cert hS hEnv hV0 hL ⟨hb, hd, trivial⟩
    (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; exact hcd)
    nofun (fun e he => by
      simp only [addCert, List.mem_singleton] at he
      subst he; exact tooLarge_agrees hSel) nofun nofun nofun

/-! ## Generated certificates (`Gen.lean`) -/

theorem get_gen : chkFn st (genFn st (body "get") getCore) (body "get") getCore = true := by
  decide +kernel

theorem add_gen : chkFn st (genFn st (body "add") addCore) (body "add") addCore = true := by
  decide +kernel

/-! ## Mutants -/

/-- A model whose bound is off by one (`delta < 1001`). -/
def mutantAddBody : List MStmt :=
  .letVar "_verity_slice_tmp_0" (.lt (.param "delta") (.literal 1001)) :: (body "add").drop 1

theorem mutant_bound_rejected : chkFn st addCert mutantAddBody addCore = false := by
  decide +kernel

/-- A certificate that forgets to declare the custom error it raises. -/
theorem mutant_undeclared_error_rejected :
    chkFn st { addCert with assume := {} } (body "add") addCore = false := by decide +kernel

/-- An unchecked model addition (no overflow guard) against SolidCore's checked `+`. -/
def mutantUncheckedBody : List MStmt :=
  (body "add").take 2 ++
  [.letVar "_verity_slice_tmp_1" (.storage "count"),
   .letVar "_verity_slice_tmp_2" (.add (.localVar "_verity_slice_tmp_1") (.param "delta")),
   .letVar "_verity_slice_tmp_3" (.localVar "_verity_slice_tmp_2"),
   .setStorage "count" (.localVar "_verity_slice_tmp_3"), .stop]

theorem mutant_unchecked_rejected : chkFn st addCert mutantUncheckedBody addCore = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Counter
