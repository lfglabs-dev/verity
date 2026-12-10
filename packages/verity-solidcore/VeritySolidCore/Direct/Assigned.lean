import Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls

/-!
# A structural assigned-variables function

`stmtListAssignedVars` (link C's) is defined by well-founded recursion on `sizeOf`; the kernel
evaluates it through `Acc.rec`, which dominated the checker's kernel time on large bodies.
`asgL` computes the same list by structural recursion over the nested inductive, so `decide`
reduces it directly; `asgL_eq` proves the two equal.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls

set_option autoImplicit false

mutual
def asgS : Stmt → List String
  | .letVar name _ => [name]
  | .assignVar name _ => [name]
  | .ite _ t e => asgL t ++ asgL e
  | .forEach v _ body => v :: asgL body
  | .forEachSetBit v _ body => v :: asgL body
  | .forEachWhile v _ _ body => v :: asgL body
  | .externalCallBind rs _ _ => rs
  | .tryExternalCallBind sv rs _ _ => sv :: rs
  | .ecm mod _ => mod.resultVars ++ byteTransportAssignedVars mod.byteTransport
  | .internalCallAssign names _ _ => names
  | .unsafeBlock _ body => asgL body
  | .matchAdt _ _ bs => asgB bs
  | _ => []
def asgL : List Stmt → List String
  | [] => []
  | s :: rest => asgS s ++ asgL rest
def asgB : List (String × List String × List Stmt) → List String
  | [] => []
  | (_, bv, body) :: rest => bv ++ asgL body ++ asgB rest
end

mutual
theorem asgS_eq : ∀ s : Stmt, asgS s = stmtAssignedVars s
  | .ite _ t e => by rw [asgS, stmtAssignedVars, asgL_eq t, asgL_eq e]
  | .forEach _ _ body | .forEachSetBit _ _ body | .forEachWhile _ _ _ body => by
      rw [asgS, stmtAssignedVars, asgL_eq body]
  | .unsafeBlock _ body => by rw [asgS, stmtAssignedVars, asgL_eq body]
  | .matchAdt _ _ bs => by rw [asgS, stmtAssignedVars, asgB_eq bs]
  | s => by
      rw [asgS.eq_def, stmtAssignedVars.eq_def]
      cases s <;> first | rfl | simp only [asgL_eq, asgB_eq]
theorem asgL_eq : ∀ ss : List Stmt, asgL ss = stmtListAssignedVars ss
  | [] => by rw [asgL, stmtListAssignedVars]
  | s :: rest => by rw [asgL, stmtListAssignedVars, asgS_eq s, asgL_eq rest]
theorem asgB_eq : ∀ bs : List (String × List String × List Stmt),
    asgB bs = stmtBranchesAssignedVars bs
  | [] => by rw [asgB, stmtBranchesAssignedVars]
  | (_, _, body) :: rest => by rw [asgB, stmtBranchesAssignedVars, asgL_eq body, asgB_eq rest]
end

end VeritySolidCore.Direct
