import SolidCore.Solidity.Checked
import VeritySolidCore.Core.SimpAttr

/-!
# Monad laws and word normal forms for SolidCore's `SolI`

`SolI := EvmCompiler.Simulation.Interaction SolidityFailure` has a `Monad`
instance but no `LawfulMonad` instance, so `simp`'s generic monad lemmas do not
fire. The laws below hold by `rfl` on the concrete constructors (`done (.ok _)`,
`done (.error _)`); they are what symbolic execution of the interpreter needs.
Requests (`Interaction.request`) are never rewritten here: a step lemma that
crosses an external call must quantify over the answer explicitly.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open EvmCompiler.Simulation (Interaction)

/-! ## `SolI` monad laws on leaves -/

@[solidcore_simps] theorem solI_pure_bind {α β : Type} (x : α) (f : α → SolI β) :
    (pure x >>= f : SolI β) = f x := rfl

@[solidcore_simps] theorem solI_done_ok_bind {α β : Type} (x : α) (f : α → SolI β) :
    ((Interaction.done (.ok x) : SolI α) >>= f) = f x := rfl

@[solidcore_simps] theorem solI_err_bind {α β : Type} (e : SolidityFailure)
    (f : α → SolI β) :
    ((Interaction.done (.error e) : SolI α) >>= f) = .done (.error e) := rfl

@[solidcore_simps] theorem solI_liftM_ok {α : Type} (x : α) :
    (liftM (Except.ok x : Except RevertData α) : SolI α) = pure x := rfl

@[solidcore_simps] theorem solI_liftM_err {α : Type} (e : RevertData) :
    (liftM (Except.error e : Except RevertData α) : SolI α) =
      .done (.error (.revert e)) := rfl

@[solidcore_simps] theorem solI_throw {α : Type} (e : SolidityFailure) :
    (throw e : SolI α) = .done (.error e) := rfl

@[solidcore_simps] theorem solI_map_pure {α β : Type} (f : α → β) (x : α) :
    (f <$> (pure x : SolI α) : SolI β) = pure (f x) := rfl

@[solidcore_simps] theorem solI_map_err {α β : Type} (f : α → β) (e : SolidityFailure) :
    (f <$> (Interaction.done (.error e) : SolI α) : SolI β) = .done (.error e) := rfl

@[solidcore_simps] theorem solI_tryCatch_ok {α : Type} (x : α)
    (h : SolidityFailure → SolI α) :
    (tryCatch (pure x : SolI α) h : SolI α) = pure x := rfl

@[solidcore_simps] theorem solI_tryCatch_err {α : Type} (e : SolidityFailure)
    (h : SolidityFailure → SolI α) :
    (tryCatch (Interaction.done (.error e) : SolI α) h : SolI α) = h e := rfl

/-- `caught` on a successful leaf. -/
@[solidcore_simps] theorem solI_caught_pure {α : Type} (x : α) :
    SolI.caught (pure x : SolI α) = pure (Except.ok x) := rfl

/-- `caught` on a revert leaf reifies the revert as a value. -/
@[solidcore_simps] theorem solI_caught_revert {α : Type} (e : RevertData) :
    SolI.caught (Interaction.done (.error (.revert e)) : SolI α) =
      pure (Except.error e) := rfl

/-! ## `Except` -/

@[solidcore_simps] theorem except_ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    ((Except.ok x : Except ε α) >>= f) = f x := rfl

@[solidcore_simps] theorem except_err_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = Except.error e := rfl

@[solidcore_simps] theorem except_pure {ε α : Type} (x : α) :
    (pure x : Except ε α) = Except.ok x := rfl

/-! ## Word normal forms -/

theorem wordModulus_eq : SolidCore.Solidity.Shared.wordModulus = 2 ^ 256 := rfl

@[solidcore_simps] theorem norm_of_lt {n : Nat} (h : n < 2 ^ 256) :
    SolidCore.Solidity.Shared.norm n = n := by
  simp only [SolidCore.Solidity.Shared.norm, wordModulus_eq]
  exact Nat.mod_eq_of_lt h

theorem normWord_of_lt {n : Nat} (h : n < 2 ^ 256) : normWord n = n :=
  norm_of_lt h

theorem norm_lt (n : Nat) : SolidCore.Solidity.Shared.norm n < 2 ^ 256 := by
  simp only [SolidCore.Solidity.Shared.norm, wordModulus_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos 256)

/-- `addWord` is addition modulo `2^256` on normalized operands. -/
theorem addWord_eq (a b : Nat) :
    SolidCore.Solidity.Shared.addWord a b = (a % 2 ^ 256 + b % 2 ^ 256) % 2 ^ 256 := by
  simp [SolidCore.Solidity.Shared.addWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
    SolidCore.Solidity.Shared.norm, wordModulus_eq, EvmYul.UInt256.add,
    EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat, EvmYul.UInt256.size, Id.run,
    Fin.ofNat, Fin.add_def]

/-- `2^256` as the literal `simp` produces when it evaluates `wordModulus`. -/
theorem pow256_eq : (2 : Nat) ^ 256 =
    115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  norm_num

/-- `UInt256` order on in-range literals is `Nat` order. -/
theorem u256_lt_ofNat {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (EvmYul.UInt256.ofNat b < EvmYul.UInt256.ofNat a) ↔ b < a := by
  show (EvmYul.UInt256.ofNat b).val < (EvmYul.UInt256.ofNat a).val ↔ b < a
  rw [pow256_eq] at ha hb
  simp [EvmYul.UInt256.ofNat, Fin.lt_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Unsigned `>` on in-range words. -/
theorem gtWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SolidCore.Solidity.Shared.gtWord a b = if b < a then 1 else 0 := by
  have h := u256_lt_ofNat ha hb
  simp only [SolidCore.Solidity.Shared.gtWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
    SolidCore.Solidity.Shared.norm, wordModulus_eq, EvmYul.UInt256.gt,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, GT.gt, EvmYul.UInt256.fromBool]
  by_cases hba : b < a
  · simp only [Bool.toUInt256, decide_eq_true (h.mpr hba), if_true, if_pos hba]
    rfl
  · have : ¬ (EvmYul.UInt256.ofNat b < EvmYul.UInt256.ofNat a) := fun x => hba (h.mp x)
    simp only [Bool.toUInt256, decide_eq_false this, if_neg hba]
    rfl

end VeritySolidCore.Core
