import VeritySolidCore.Direct.Bytes.CalldataDecodeEntry
import VeritySolidCore.Direct.Gen

/-!
# Certificate generator for `CdDecodeCert` (`GenCdDecode`)

Untrusted generator that extracts the prologue/decode variable names and delegates the
pre-decode check (`_checkCaller`), argument copies, and inner call to `genStmt` / `genList`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel SolidCore.Solidity.Source
open VeritySolidCore.Direct

/-- Extract `(t0, t1, t2, t3, toff, tbase, tlen, tptr)` from the 16-statement prologue. -/
private def readCdPrologue : List MStmt → Option (String × String × String × String × String × String × String × String)
  | [ .mstore (.literal 64) (.literal 128),
      .letVar t0 (.calldataload (.literal 4)),
      .letVar t1 (.calldataload (.literal 36)),
      .ite (.lt (.calldataload (.literal 68)) (.literal 1461501637330902918203684832716283019655932542976)) [] [.revertEmpty],
      .letVar t2 (.calldataload (.literal 68)),
      .ite (.lt (.calldataload (.literal 100)) (.literal 1461501637330902918203684832716283019655932542976)) [] [.revertEmpty],
      .letVar t3 (.calldataload (.literal 100)),
      .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty],
      .letVar toff (.calldataload (.literal 132)),
      .ite (.le (.localVar _) (.literal 18446744073709551615)) [] [.revertEmpty],
      .letVar tbase (.add (.literal 4) (.localVar _)),
      .ite (.slt (.add (.localVar _) (.literal 31)) .calldatasize) [] [.revertEmpty],
      .letVar tlen (.calldataload (.localVar _)),
      .ite (.le (.localVar _) (.literal 18446744073709551615)) [] [.revertEmpty],
      .letVar tptr (.add (.localVar _) (.literal 32)),
      .ite (.le (.add (.localVar _) (.localVar _)) .calldatasize) [] [.revertEmpty] ] =>
    some (t0, t1, t2, t3, toff, tbase, tlen, tptr)
  | _ => none

/-- Extract `(isBool, dp, dl, p, q, dv, dec)` from a decode slice. -/
private def readCdDec (tptr tlen : String) (ms : List MStmt) :
    Option (Bool × String × String × String × String × String × String) :=
  match ms.take 3, (ms.drop 3).take 5, ms.drop 8 with
  | [ .letVar dp (.localVar tp), .letVar dl (.localVar tl), _ ],
    [ .letVar p (.mload (.literal 64)), .letVar q (.add (.localVar _) (.literal 32)), _, _, _ ],
    tail =>
    if tp != tptr || tl != tlen then none else
    match tail with
    | [ .letVar dv (.calldataload (.localVar _)), .ite (.lt _ (.literal 2)) [] [.revertEmpty],
        .mstore _ _, .letVar dec (.localVar _) ] =>
        some (true, dp, dl, p, q, dv, dec)
    | [ .letVar dv (.calldataload (.localVar _)), .mstore _ _, .letVar dec (.localVar _) ] =>
        some (false, dp, dl, p, q, dv, dec)
    | _ => none
  | _, _, _ => none

/-- Generate a `CdDecodeCert` for a `(uint256, uint256, address, address, bytes calldata)` void entry. -/
def genCdDecode (st : DStatic) (body : List MStmt) (cfn : FunctionDef) : Option CdDecodeCert := do
  let (p0, p1, p2, p3, p4) ← isCdDecodeParams cfn.params
  if body.length < 30 then none
  let (t0, t1, t2, t3, toff, tbase, tlen, tptr) ← readCdPrologue (body.take 16)
  -- Find the decode slice starting at `preStart + preLen` (try `preLen ∈ [0..6]`)
  let rest0 := body.drop 16
  let (preLen, isBool, dp, dl, p, q, dv, dec) ← (List.range 7).findSome? fun k =>
    ([12, 11] : List Nat).findSome? fun dlLen =>
      (readCdDec tptr tlen ((rest0.drop k).take dlLen)).map fun r => (k, r)
  let (preStmt, argDecls, decC, callStmt) ← unCdDecodeBody p0 p1 p4 isBool cfn.body
  let decLen := if isBool then 12 else 11
  let preMs := rest0.take preLen
  let callMs := (rest0.drop (preLen + decLen)).dropLast
  let deep := deepStmts 1000 (preMs ++ callMs)
  let reqs := (deep.filterMap MSV.requireError?).map fun r =>
    (r.2.1, r.2.2.map fun _ => 256)
  let reverts := (deep.filterMap MSV.requireError?).any fun r => MV.lit? r.1 == some 0
  let imms := st.P.immutableFields.filterMap fun f => match f.ty with
    | .address => some (f.name, 160)
    | .uint256 => some (f.name, 256)
    | .bool => some (f.name, 1)
    | _ => none
  let A0 : DAssume := ⟨usesKeccak deep, reqs, reverts, emittedEvents st.evs deep, imms,
    usesTime deep, usesWordEncodeKeccak deep, false, false, []⟩
  let tryWith (A : DAssume) : Option CdDecodeCert := do
    let S0 : DScope := {
      locals := [⟨t0, p0, 256, false⟩, ⟨t1, p1, 256, false⟩,
                 ⟨t2, p2, 160, false⟩, ⟨t3, p3, 160, false⟩],
      fmp := some 128 }
    let (preCert, n1, _) ← genStmt 64 st A S0 (.entry []) preMs preStmt
    if n1 != preMs.length then none
    let o1 ← chkStmt st A S0 (.entry []) preCert preMs preStmt
    let (argCert, _, _) ← genList 64 st A o1.S (.entry []) [] argDecls
    let o2 ← chkList st A o1.S (.entry []) argCert [] argDecls
    let S3 : DScope := { o2.S.addLocal ⟨dec, decC, if isBool then 1 else 256, false⟩ with fmp := some 160 }
    let (callCert, n3, _) ← genStmt 128 st A S3 (.entry []) callMs callStmt
    if n3 != callMs.length then none
    let cert : CdDecodeCert := {
      isBool, t0, t1, t2, t3, toff, tbase, tlen, tptr, dp, dl, p, q, dv, dec,
      preLen, preCert, argCert, callCert, assume := A }
    if chkCdDecode st cert body cfn then some cert else none
  (tryWith A0).orElse fun _ =>
    if usesBoolLaneWrite deep then tryWith { A0 with cleanBoolSlots := true } else none

end VeritySolidCore.Direct.Bytes
