import VeritySolidCore.Direct.D15b.EntrySound

/-!
# D15b: Axiom Audit

Verifies that every public soundness theorem in `VeritySolidCore.Direct.D15b` depends solely
on Lean's standard kernel axioms `{propext, Classical.choice, Quot.sound}`.
-/

#print axioms VeritySolidCore.Direct.D15b.stmtOK_callMany
#print axioms VeritySolidCore.Direct.D15b.stmtOK_callManyNamed
#print axioms VeritySolidCore.Direct.D15b.stmtOK_retCalleeMany
#print axioms VeritySolidCore.Direct.D15b.stmtOK_retCalleeManyAssign
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_shortAnd
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_shortOr
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_iteAssign
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_tailCallForward
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_iteNotCall
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_reqNotCall
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_assignNotCall
#print axioms VeritySolidCore.Direct.D15b.stmtOK_captureRetPass
#print axioms VeritySolidCore.Direct.D15b.stmtOK_captureRet1
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_retRename
#print axioms VeritySolidCore.Direct.D15b.stmtOK_constIfTrue
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_mAssign
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_iteEarly
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_forEachConst
#print axioms VeritySolidCore.Direct.D15b.stmtListOK_forEachWhileRet
#print axioms VeritySolidCore.Direct.D15b.srel_widenScope
#print axioms VeritySolidCore.Direct.D15b.stmtOK_declCheckedSub
#print axioms VeritySolidCore.Direct.D15b.stmtOK_boolToUint
#print axioms VeritySolidCore.Direct.D15b.stmtOK_branchlessTernary
#print axioms VeritySolidCore.Direct.D15b.stmtOK_call_anyChecked
#print axioms VeritySolidCore.Direct.D15b.stmtOK_compoundLocal
#print axioms VeritySolidCore.Direct.D15b.stmtOK_assignLit
#print axioms VeritySolidCore.Direct.D15b.stmtOK_retCalleeLet
#print axioms VeritySolidCore.Direct.D15b.exprOK_narrowMul
#print axioms VeritySolidCore.Direct.D15b.stmtOK_packedCompound
#print axioms VeritySolidCore.Direct.D15b.tupleStmtListOK_callTuple
#print axioms VeritySolidCore.Direct.D15b.structView_agrees
#print axioms VeritySolidCore.Direct.D15b.directCert2_sound
#print axioms VeritySolidCore.Direct.D15b.directCert2_soundT
#print axioms VeritySolidCore.Direct.D15b.directCertA2_sound
#print axioms VeritySolidCore.Direct.D15b.structView_sound
