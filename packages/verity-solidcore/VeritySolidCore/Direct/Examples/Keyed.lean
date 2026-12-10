import VeritySolidCore.Direct.GenNamed
import VeritySolidCore.Direct.Bytes.ConstStringEntry
import VeritySolidCore.Direct.Examples.ImportedKeyedCore
import Contracts.SolidityImportSmoke.SolAstCert.Keyed

set_option maxRecDepth 100000

/-!
# Direct example: `bytes32` keys, cast keys, tuple returns, env-word cleanups, `keccak256(abi.encode(…))`

`Contracts/SolidityImportSmoke/SolAstCert/Keyed.sol`, imported by the real `solidity_import`
(`keyedImp.model`) and lowered by SolidCore's front end (`ImportedKeyedCore.core`,
`#guard`-checked).

* `isEnabled(who)`: `bytes32(uint256(uint160(who)))` passed into `AddrSet._contains` and hashed
  as a `mapping(bytes32 => uint256)` key (`declBindFB32`, `ArgSrc.loc` with `fb32 = true`,
  `SCert.mappingFB32`).
* `pairOf(id, who)`: narrows `id` via `_narrow` (`KOp.castFit`) and returns a 2-tuple of packed
  `uint16` members (`stmtOK_returnMany`).
* `clearNote(owner)`: passes literal `0` to `_setNote(owner, msg.sender, 0)` (`selfCleanupEnv`
  and `declEnv` through `uintCleanup`), writes storage, and emits `NoteSet`.
* `hasTag(id, who)`: hashes `(id, who)` via `keccak256(abi.encode(id, who))` (`callKeccakEncode`,
  `WordEncodeKeccakAgrees`) and reads a `mapping(bytes32 => bool)` slot (`exprOK_scalarBool`,
  `exprOK_notNotBool`).
-/

namespace VeritySolidCore.Direct.Examples.Keyed

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedKeyedCore
open Contracts.SolidityImportSmoke.SolAstCert.Keyed

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((keyedImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields keyedImp.model) keyedImp.model.errors core
  core.table keyedImp.model.events true none

def isEnabledCert : DFnCert :=
{ guards := some [(0, 160)],
  fmp := true,
  void := false,
  params := [{ m := "who", c := "who", bits := 160, fb32 := false }],
  rets := [Compiler.Proofs.SolidityImport.SolAST.SolType.bool],
  assume := { mappings := true,
              errors := [],
              reverts := false,
              events := [],
              imms := [],
              usesTime := false,
              wordEncodeKeccak := false,
              cleanBoolSlots := false,
              arrayKeccak := false,
              smallArraySlots := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.skip)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.exit
                  (VeritySolidCore.Direct.StC.block
                    (VeritySolidCore.Direct.LC.getter
                      "raw_slot"
                      (VeritySolidCore.Direct.LC.cons
                        0
                        (VeritySolidCore.Direct.StC.declNone)
                        (VeritySolidCore.Direct.LC.cons
                          8
                          (VeritySolidCore.Direct.StC.block
                            (VeritySolidCore.Direct.LC.cons
                              0
                              (VeritySolidCore.Direct.StC.aliasMember 0)
                              (VeritySolidCore.Direct.LC.cons
                                0
                                (VeritySolidCore.Direct.StC.declAlias
                                  (Compiler.CompilationModel.Expr.localVar "who")
                                  (VeritySolidCore.Direct.ECert.local 0))
                                (VeritySolidCore.Direct.LC.cons
                                  0
                                  (VeritySolidCore.Direct.StC.declNone)
                                  (VeritySolidCore.Direct.LC.cons
                                    8
                                    (VeritySolidCore.Direct.StC.callOne
                                      "_verity_slice_tmp_5"
                                      1
                                      [VeritySolidCore.Direct.ArgSrc.ptr
                                         { c := "_ic_arg_0",
                                           slot := 33632682651675344937336973873641194781563747010874305264290905703266251122688,
                                           layout := SolidCore.Solidity.Source.StorageLayout.struct
                                                       [SolidCore.Solidity.Source.StorageLayout.struct
                                                          [SolidCore.Solidity.Source.StorageLayout.dynamicArray
                                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                                               (SolidCore.Solidity.Source.Ty.fixedBytes 32)),
                                                           SolidCore.Solidity.Source.StorageLayout.mapping
                                                             (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                                               (SolidCore.Solidity.Source.Ty.uint256))]],
                                           src := none },
                                       VeritySolidCore.Direct.ArgSrc.loc
                                         { m := "who", c := "_ic_arg_1", bits := 160, fb32 := false }]
                                      (VeritySolidCore.Direct.StC.block
                                        (VeritySolidCore.Direct.LC.cons
                                          0
                                          (VeritySolidCore.Direct.StC.skip)
                                          (VeritySolidCore.Direct.LC.cons
                                            0
                                            (VeritySolidCore.Direct.StC.skip)
                                            (VeritySolidCore.Direct.LC.cons
                                              0
                                              (VeritySolidCore.Direct.StC.skip)
                                              (VeritySolidCore.Direct.LC.exit
                                                (VeritySolidCore.Direct.StC.block
                                                  (VeritySolidCore.Direct.LC.cons
                                                    0
                                                    (VeritySolidCore.Direct.StC.declNone)
                                                    (VeritySolidCore.Direct.LC.cons
                                                      8
                                                      (VeritySolidCore.Direct.StC.block
                                                        (VeritySolidCore.Direct.LC.cons
                                                          0
                                                          (VeritySolidCore.Direct.StC.aliasMember 0)
                                                          (VeritySolidCore.Direct.LC.cons
                                                            1
                                                            (VeritySolidCore.Direct.StC.declBindFB32
                                                              (VeritySolidCore.Direct.ECert.cleanup
                                                                (VeritySolidCore.Direct.ECert.mask
                                                                  160
                                                                  (VeritySolidCore.Direct.ECert.mask
                                                                    160
                                                                    (VeritySolidCore.Direct.ECert.castFit
                                                                      (VeritySolidCore.Direct.ECert.castFit
                                                                        (VeritySolidCore.Direct.ECert.local 0)))))))
                                                            (VeritySolidCore.Direct.LC.cons
                                                              0
                                                              (VeritySolidCore.Direct.StC.declNone)
                                                              (VeritySolidCore.Direct.LC.cons
                                                                7
                                                                (VeritySolidCore.Direct.StC.callOne
                                                                  "_verity_slice_tmp_5"
                                                                  1
                                                                  [VeritySolidCore.Direct.ArgSrc.ptr
                                                                     { c := "_ic_arg_0",
                                                                       slot := 33632682651675344937336973873641194781563747010874305264290905703266251122688,
                                                                       layout := SolidCore.Solidity.Source.StorageLayout.struct
                                                                                   [SolidCore.Solidity.Source.StorageLayout.dynamicArray
                                                                                      (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                                        (SolidCore.Solidity.Source.Ty.fixedBytes
                                                                                          32)),
                                                                                    SolidCore.Solidity.Source.StorageLayout.mapping
                                                                                      (SolidCore.Solidity.Source.Ty.fixedBytes
                                                                                        32)
                                                                                      (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                                        (SolidCore.Solidity.Source.Ty.uint256))],
                                                                       src := none },
                                                                   VeritySolidCore.Direct.ArgSrc.loc
                                                                     { m := "_verity_slice_tmp_0",
                                                                       c := "_ic_arg_1",
                                                                       bits := 160,
                                                                       fb32 := true }]
                                                                  (VeritySolidCore.Direct.StC.block
                                                                    (VeritySolidCore.Direct.LC.cons
                                                                      0
                                                                      (VeritySolidCore.Direct.StC.skip)
                                                                      (VeritySolidCore.Direct.LC.cons
                                                                        0
                                                                        (VeritySolidCore.Direct.StC.skip)
                                                                        (VeritySolidCore.Direct.LC.cons
                                                                          0
                                                                          (VeritySolidCore.Direct.StC.skip)
                                                                          (VeritySolidCore.Direct.LC.exit
                                                                            (VeritySolidCore.Direct.StC.block
                                                                              (VeritySolidCore.Direct.LC.exit
                                                                                (VeritySolidCore.Direct.StC.retCallee
                                                                                  (VeritySolidCore.Direct.ECert.letT
                                                                                    (VeritySolidCore.Direct.ECert.notnot
                                                                                      (VeritySolidCore.Direct.ECert.cmp
                                                                                        (VeritySolidCore.Direct.CmpK.ne)
                                                                                        6
                                                                                        (VeritySolidCore.Direct.ECert.letT
                                                                                          (VeritySolidCore.Direct.ECert.letT
                                                                                            (VeritySolidCore.Direct.ECert.cleanup
                                                                                              (VeritySolidCore.Direct.ECert.scalarRead
                                                                                                "_verity_raw_storage"
                                                                                                32
                                                                                                (VeritySolidCore.Direct.SCert.mappingFB32
                                                                                                  0
                                                                                                  (VeritySolidCore.Direct.SCert.member
                                                                                                    (VeritySolidCore.Direct.SCert.root
                                                                                                      0))
                                                                                                  0
                                                                                                  true)))))
                                                                                        (VeritySolidCore.Direct.ECert.lit
                                                                                          1)))))))))))))
                                                                (VeritySolidCore.Direct.LC.cons
                                                                  0
                                                                  (VeritySolidCore.Direct.StC.assignAlias)
                                                                  (VeritySolidCore.Direct.LC.nil)))))))
                                                      (VeritySolidCore.Direct.LC.exit
                                                        (VeritySolidCore.Direct.StC.retCalleeVar
                                                          (VeritySolidCore.Direct.ECert.local 0))))))))))))
                                    (VeritySolidCore.Direct.LC.cons
                                      0
                                      (VeritySolidCore.Direct.StC.assignAlias)
                                      (VeritySolidCore.Direct.LC.nil)))))))
                          (VeritySolidCore.Direct.LC.exit
                            (VeritySolidCore.Direct.StC.ret1Var (VeritySolidCore.Direct.ECert.local 0)))))))))) }

def pairOfCert : DFnCert :=
{ guards := some [(1, 160)],
  fmp := true,
  void := false,
  params := [{ m := "id", c := "id", bits := 256, fb32 := false },
             { m := "who", c := "who", bits := 160, fb32 := false }],
  rets := [Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 256,
           Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 256],
  assume := { mappings := true,
              errors := [],
              reverts := false,
              events := [],
              imms := [],
              usesTime := false,
              wordEncodeKeccak := false,
              cleanBoolSlots := false,
              arrayKeccak := false,
              smallArraySlots := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.cons
                  0
                  (VeritySolidCore.Direct.StC.skip)
                  (VeritySolidCore.Direct.LC.cons
                    0
                    (VeritySolidCore.Direct.StC.skip)
                    (VeritySolidCore.Direct.LC.exit
                      (VeritySolidCore.Direct.StC.block
                        (VeritySolidCore.Direct.LC.cons
                          0
                          (VeritySolidCore.Direct.StC.aliasDecl)
                          (VeritySolidCore.Direct.LC.cons
                            3
                            (VeritySolidCore.Direct.StC.callPtr
                              "raw_slot"
                              (SolidCore.Solidity.Source.StorageLayout.struct
                                [SolidCore.Solidity.Source.StorageLayout.struct
                                   [SolidCore.Solidity.Source.StorageLayout.struct
                                      [SolidCore.Solidity.Source.StorageLayout.dynamicArray
                                         (SolidCore.Solidity.Source.StorageLayout.scalar
                                           (SolidCore.Solidity.Source.Ty.fixedBytes 32)),
                                       SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                         (SolidCore.Solidity.Source.StorageLayout.scalar
                                           (SolidCore.Solidity.Source.Ty.uint256))]],
                                 SolidCore.Solidity.Source.StorageLayout.mapping
                                   (SolidCore.Solidity.Source.Ty.uint256)
                                   (SolidCore.Solidity.Source.StorageLayout.mapping
                                     (SolidCore.Solidity.Source.Ty.address)
                                     (SolidCore.Solidity.Source.StorageLayout.struct
                                       [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                          0
                                          2
                                          false
                                          (SolidCore.Solidity.Source.Ty.uint256),
                                        SolidCore.Solidity.Source.StorageLayout.packedScalar
                                          2
                                          2
                                          false
                                          (SolidCore.Solidity.Source.Ty.uint256)])),
                                 SolidCore.Solidity.Source.StorageLayout.mapping
                                   (SolidCore.Solidity.Source.Ty.address)
                                   (SolidCore.Solidity.Source.StorageLayout.mapping
                                     (SolidCore.Solidity.Source.Ty.address)
                                     (SolidCore.Solidity.Source.StorageLayout.scalar
                                       (SolidCore.Solidity.Source.Ty.uint256))),
                                 SolidCore.Solidity.Source.StorageLayout.mapping
                                   (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                   (SolidCore.Solidity.Source.StorageLayout.scalar
                                     (SolidCore.Solidity.Source.Ty.bool))])
                              []
                              (VeritySolidCore.Direct.StC.block
                                (VeritySolidCore.Direct.LC.cons
                                  0
                                  (VeritySolidCore.Direct.StC.skip)
                                  (VeritySolidCore.Direct.LC.cons
                                    3
                                    (VeritySolidCore.Direct.StC.block
                                      (VeritySolidCore.Direct.LC.dlet
                                        (VeritySolidCore.Direct.LC.dlet
                                          (VeritySolidCore.Direct.LC.cons
                                            1
                                            (VeritySolidCore.Direct.StC.aliasAssignSlot)
                                            (VeritySolidCore.Direct.LC.nil)))))
                                    (VeritySolidCore.Direct.LC.nil)))))
                            (VeritySolidCore.Direct.LC.cons
                              0
                              (VeritySolidCore.Direct.StC.aliasFrom 0)
                              (VeritySolidCore.Direct.LC.cons
                                0
                                (VeritySolidCore.Direct.StC.declNone)
                                (VeritySolidCore.Direct.LC.cons
                                  3
                                  (VeritySolidCore.Direct.StC.block
                                    (VeritySolidCore.Direct.LC.cons
                                      0
                                      (VeritySolidCore.Direct.StC.declAlias
                                        (Compiler.CompilationModel.Expr.localVar "id")
                                        (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0)))
                                      (VeritySolidCore.Direct.LC.cons
                                        0
                                        (VeritySolidCore.Direct.StC.declNone)
                                        (VeritySolidCore.Direct.LC.cons
                                          3
                                          (VeritySolidCore.Direct.StC.callOne
                                            "_verity_slice_tmp_2"
                                            32
                                            [VeritySolidCore.Direct.ArgSrc.loc
                                               { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false }]
                                            (VeritySolidCore.Direct.StC.block
                                              (VeritySolidCore.Direct.LC.cons
                                                0
                                                (VeritySolidCore.Direct.StC.selfCleanup 0)
                                                (VeritySolidCore.Direct.LC.cons
                                                  0
                                                  (VeritySolidCore.Direct.StC.skip)
                                                  (VeritySolidCore.Direct.LC.exit
                                                    (VeritySolidCore.Direct.StC.block
                                                      (VeritySolidCore.Direct.LC.iteMerge
                                                        2
                                                        0
                                                        (VeritySolidCore.Direct.ECert.dlet
                                                          (VeritySolidCore.Direct.ECert.letT
                                                            (VeritySolidCore.Direct.ECert.gt
                                                              0
                                                              (VeritySolidCore.Direct.ECert.cleanup
                                                                (VeritySolidCore.Direct.ECert.local 0))
                                                              (VeritySolidCore.Direct.ECert.cleanup
                                                                (VeritySolidCore.Direct.ECert.lit 32)))))
                                                        1
                                                        (VeritySolidCore.Direct.StC.revertEmpty)
                                                        (VeritySolidCore.Direct.LC.exit
                                                          (VeritySolidCore.Direct.StC.retCallee
                                                            (VeritySolidCore.Direct.ECert.asgT
                                                              (VeritySolidCore.Direct.ECert.letT
                                                                (VeritySolidCore.Direct.ECert.castMask
                                                                  (VeritySolidCore.Direct.ECert.cleanup
                                                                    (VeritySolidCore.Direct.ECert.local 0))))))))))))))
                                          (VeritySolidCore.Direct.LC.cons
                                            0
                                            (VeritySolidCore.Direct.StC.assignAlias)
                                            (VeritySolidCore.Direct.LC.nil))))))
                                  (VeritySolidCore.Direct.LC.cons
                                    1
                                    (VeritySolidCore.Direct.StC.declBind
                                      (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0)))
                                    (VeritySolidCore.Direct.LC.exit
                                      (VeritySolidCore.Direct.StC.retMany
                                        [(9,
                                          VeritySolidCore.Direct.ECert.letT
                                            (VeritySolidCore.Direct.ECert.cleanup
                                              (VeritySolidCore.Direct.ECert.mask
                                                16
                                                (VeritySolidCore.Direct.ECert.letT
                                                  (VeritySolidCore.Direct.ECert.packed
                                                    "_verity_raw_storage"
                                                    0
                                                    2
                                                    (VeritySolidCore.Direct.SCert.member0
                                                      (VeritySolidCore.Direct.SCert.mapping
                                                        4
                                                        (VeritySolidCore.Direct.SCert.mapping
                                                          0
                                                          (VeritySolidCore.Direct.SCert.member
                                                            (VeritySolidCore.Direct.SCert.root 0))
                                                          (VeritySolidCore.Direct.KCert.chain
                                                            (VeritySolidCore.Direct.KCert.loc 0)
                                                            [VeritySolidCore.Direct.KOp.letT,
                                                             VeritySolidCore.Direct.KOp.mask]))
                                                        (VeritySolidCore.Direct.KCert.loc 3)))))))),
                                         (9,
                                          VeritySolidCore.Direct.ECert.letT
                                            (VeritySolidCore.Direct.ECert.cleanup
                                              (VeritySolidCore.Direct.ECert.mask
                                                16
                                                (VeritySolidCore.Direct.ECert.letT
                                                  (VeritySolidCore.Direct.ECert.packed
                                                    "_verity_raw_storage"
                                                    2
                                                    2
                                                    (VeritySolidCore.Direct.SCert.member0
                                                      (VeritySolidCore.Direct.SCert.mapping
                                                        4
                                                        (VeritySolidCore.Direct.SCert.mapping
                                                          0
                                                          (VeritySolidCore.Direct.SCert.member
                                                            (VeritySolidCore.Direct.SCert.root 0))
                                                          (VeritySolidCore.Direct.KCert.chain
                                                            (VeritySolidCore.Direct.KCert.loc 0)
                                                            [VeritySolidCore.Direct.KOp.letT,
                                                             VeritySolidCore.Direct.KOp.mask]))
                                                        (VeritySolidCore.Direct.KCert.loc 3))))))))])))))))))))))) }

def clearNoteCert : DFnCert :=
{ guards := some [(0, 160)],
  fmp := true,
  void := true,
  params := [{ m := "owner", c := "owner", bits := 160, fb32 := false }],
  rets := [],
  assume := { mappings := true,
              errors := [],
              reverts := false,
              events := [("NoteSet", [160, 160, 256])],
              imms := [],
              usesTime := false,
              wordEncodeKeccak := false },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.skip)
              (VeritySolidCore.Direct.LC.cons
                15
                (VeritySolidCore.Direct.StC.block
                  (VeritySolidCore.Direct.LC.cons
                    15
                    (VeritySolidCore.Direct.StC.block
                      (VeritySolidCore.Direct.LC.cons
                        0
                        (VeritySolidCore.Direct.StC.declAlias
                          (Compiler.CompilationModel.Expr.localVar "owner")
                          (VeritySolidCore.Direct.ECert.local 0))
                        (VeritySolidCore.Direct.LC.cons
                          0
                          (VeritySolidCore.Direct.StC.declEnv
                            (VeritySolidCore.Direct.EnvW.sender)
                            (VeritySolidCore.Direct.ECert.env (VeritySolidCore.Direct.EnvW.sender)))
                          (VeritySolidCore.Direct.LC.cons
                            0
                            (VeritySolidCore.Direct.StC.declEnv
                              (VeritySolidCore.Direct.EnvW.lit 0)
                              (VeritySolidCore.Direct.ECert.lit 1))
                            (VeritySolidCore.Direct.LC.cons
                              15
                              (VeritySolidCore.Direct.StC.callVoid
                                [VeritySolidCore.Direct.ArgSrc.loc
                                   { m := "owner", c := "_ic_arg_0", bits := 160, fb32 := false },
                                 VeritySolidCore.Direct.ArgSrc.env (VeritySolidCore.Direct.EnvW.sender),
                                 VeritySolidCore.Direct.ArgSrc.env (VeritySolidCore.Direct.EnvW.lit 0)]
                                (VeritySolidCore.Direct.StC.block
                                  (VeritySolidCore.Direct.LC.cons
                                    0
                                    (VeritySolidCore.Direct.StC.skip)
                                    (VeritySolidCore.Direct.LC.cons
                                      0
                                      (VeritySolidCore.Direct.StC.skip)
                                      (VeritySolidCore.Direct.LC.cons
                                        0
                                        (VeritySolidCore.Direct.StC.selfCleanupEnv 1)
                                        (VeritySolidCore.Direct.LC.cons
                                          15
                                          (VeritySolidCore.Direct.StC.block
                                            (VeritySolidCore.Direct.LC.getter
                                              "raw_slot"
                                              (VeritySolidCore.Direct.LC.cons
                                                2
                                                (VeritySolidCore.Direct.StC.ifElse
                                                  (VeritySolidCore.Direct.ECert.letT
                                                    (VeritySolidCore.Direct.ECert.cmp
                                                      (VeritySolidCore.Direct.CmpK.eq)
                                                      0
                                                      (VeritySolidCore.Direct.ECert.mask
                                                        160
                                                        (VeritySolidCore.Direct.ECert.local 0))
                                                      (VeritySolidCore.Direct.ECert.lit 1)))
                                                  (VeritySolidCore.Direct.StC.revertEmpty)
                                                  (VeritySolidCore.Direct.StC.skip))
                                                (VeritySolidCore.Direct.LC.cons
                                                  9
                                                  (VeritySolidCore.Direct.StC.storePath
                                                    1
                                                    (VeritySolidCore.Direct.ECert.letT
                                                      (VeritySolidCore.Direct.ECert.cleanup
                                                        (VeritySolidCore.Direct.ECert.envLocal 1)))
                                                    (VeritySolidCore.Direct.SCert.mapping
                                                      3
                                                      (VeritySolidCore.Direct.SCert.mapping
                                                        0
                                                        (VeritySolidCore.Direct.SCert.member
                                                          (VeritySolidCore.Direct.SCert.root 0))
                                                        (VeritySolidCore.Direct.KCert.loc 0))
                                                      (VeritySolidCore.Direct.KCert.letEnv 0)))
                                                  (VeritySolidCore.Direct.LC.cons
                                                    3
                                                    (VeritySolidCore.Direct.StC.emit
                                                      [(1,
                                                        VeritySolidCore.Direct.ECert.letT
                                                          (VeritySolidCore.Direct.ECert.mask
                                                            160
                                                            (VeritySolidCore.Direct.ECert.local 0))),
                                                       (1,
                                                        VeritySolidCore.Direct.ECert.letT
                                                          (VeritySolidCore.Direct.ECert.mask
                                                            160
                                                            (VeritySolidCore.Direct.ECert.envLocal 0))),
                                                       (0, VeritySolidCore.Direct.ECert.envLocal 1)])
                                                    (VeritySolidCore.Direct.LC.nil))))))
                                          (VeritySolidCore.Direct.LC.nil)))))))
                              (VeritySolidCore.Direct.LC.nil))))))
                    (VeritySolidCore.Direct.LC.nil)))
                (VeritySolidCore.Direct.LC.nil))) }

def hasTagCert : DFnCert :=
{ guards := some [(1, 160)],
  fmp := true,
  void := false,
  params := [{ m := "id", c := "id", bits := 256, fb32 := false },
             { m := "who", c := "who", bits := 160, fb32 := false }],
  rets := [Compiler.Proofs.SolidityImport.SolAST.SolType.bool],
  assume := { mappings := true,
              errors := [],
              reverts := false,
              events := [],
              imms := [],
              usesTime := false,
              wordEncodeKeccak := true },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.cons
                  0
                  (VeritySolidCore.Direct.StC.skip)
                  (VeritySolidCore.Direct.LC.exit
                    (VeritySolidCore.Direct.StC.block
                      (VeritySolidCore.Direct.LC.cons
                        0
                        (VeritySolidCore.Direct.StC.declNone)
                        (VeritySolidCore.Direct.LC.cons
                          8
                          (VeritySolidCore.Direct.StC.block
                            (VeritySolidCore.Direct.LC.cons
                              0
                              (VeritySolidCore.Direct.StC.declAlias
                                (Compiler.CompilationModel.Expr.localVar "id")
                                (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0)))
                              (VeritySolidCore.Direct.LC.cons
                                0
                                (VeritySolidCore.Direct.StC.declAlias
                                  (Compiler.CompilationModel.Expr.localVar "who")
                                  (VeritySolidCore.Direct.ECert.local 2))
                                (VeritySolidCore.Direct.LC.cons
                                  0
                                  (VeritySolidCore.Direct.StC.declNone)
                                  (VeritySolidCore.Direct.LC.cons
                                    8
                                    (VeritySolidCore.Direct.StC.callKeccakEncode
                                      "_verity_slice_tmp_0"
                                      "_verity_slice_tmp_1"
                                      "k"
                                      [VeritySolidCore.Direct.ArgSrc.loc
                                         { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false },
                                       VeritySolidCore.Direct.ArgSrc.loc
                                         { m := "who", c := "_ic_arg_1", bits := 160, fb32 := false }])
                                    (VeritySolidCore.Direct.LC.cons
                                      0
                                      (VeritySolidCore.Direct.StC.assignAliasFB32 0)
                                      (VeritySolidCore.Direct.LC.nil)))))))
                          (VeritySolidCore.Direct.LC.cons
                            0
                            (VeritySolidCore.Direct.StC.declAliasFB32 0)
                            (VeritySolidCore.Direct.LC.cons
                              0
                              (VeritySolidCore.Direct.StC.aliasDecl)
                              (VeritySolidCore.Direct.LC.cons
                                1
                                (VeritySolidCore.Direct.StC.callPtr
                                  "raw_slot"
                                  (SolidCore.Solidity.Source.StorageLayout.struct
                                    [SolidCore.Solidity.Source.StorageLayout.struct
                                       [SolidCore.Solidity.Source.StorageLayout.struct
                                          [SolidCore.Solidity.Source.StorageLayout.dynamicArray
                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                               (SolidCore.Solidity.Source.Ty.fixedBytes 32)),
                                           SolidCore.Solidity.Source.StorageLayout.mapping
                                             (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                             (SolidCore.Solidity.Source.StorageLayout.scalar
                                               (SolidCore.Solidity.Source.Ty.uint256))]],
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.uint256)
                                       (SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.address)
                                         (SolidCore.Solidity.Source.StorageLayout.struct
                                           [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              0
                                              2
                                              false
                                              (SolidCore.Solidity.Source.Ty.uint256),
                                            SolidCore.Solidity.Source.StorageLayout.packedScalar
                                              2
                                              2
                                              false
                                              (SolidCore.Solidity.Source.Ty.uint256)])),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.address)
                                       (SolidCore.Solidity.Source.StorageLayout.mapping
                                         (SolidCore.Solidity.Source.Ty.address)
                                         (SolidCore.Solidity.Source.StorageLayout.scalar
                                           (SolidCore.Solidity.Source.Ty.uint256))),
                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                       (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                         (SolidCore.Solidity.Source.Ty.bool))])
                                  []
                                  (VeritySolidCore.Direct.StC.block
                                    (VeritySolidCore.Direct.LC.cons
                                      0
                                      (VeritySolidCore.Direct.StC.skip)
                                      (VeritySolidCore.Direct.LC.cons
                                        1
                                        (VeritySolidCore.Direct.StC.block
                                          (VeritySolidCore.Direct.LC.cons
                                            1
                                            (VeritySolidCore.Direct.StC.aliasAssignSlot)
                                            (VeritySolidCore.Direct.LC.nil)))
                                        (VeritySolidCore.Direct.LC.nil)))))
                                (VeritySolidCore.Direct.LC.cons
                                  0
                                  (VeritySolidCore.Direct.StC.aliasFrom 0)
                                  (VeritySolidCore.Direct.LC.exit
                                    (VeritySolidCore.Direct.StC.ret1
                                      (VeritySolidCore.Direct.ECert.letT
                                        (VeritySolidCore.Direct.ECert.notnot
                                          (VeritySolidCore.Direct.ECert.letT
                                            (VeritySolidCore.Direct.ECert.packedBool
                                              "_verity_raw_storage"
                                              0
                                              (VeritySolidCore.Direct.SCert.mappingFB32
                                                0
                                                (VeritySolidCore.Direct.SCert.member
                                                  (VeritySolidCore.Direct.SCert.root 0))
                                                0
                                                true)))))))))))))))))) }

#guard reprStr (genFn st (body "isEnabled") (coreFn "isEnabled")) == reprStr isEnabledCert
#guard reprStr (genFn st (body "pairOf") (coreFn "pairOf")) == reprStr pairOfCert
#guard reprStr (genFn st (body "clearNote") (coreFn "clearNote")) == reprStr clearNoteCert
#guard reprStr (genFn st (body "hasTag") (coreFn "hasTag")) == reprStr hasTagCert

theorem isEnabled_gen :
    chkFn st isEnabledCert (body "isEnabled") (coreFn "isEnabled") = true := by
  decide +kernel
theorem pairOf_gen :
    chkFn st pairOfCert (body "pairOf") (coreFn "pairOf") = true := by
  decide +kernel
theorem clearNote_gen :
    chkFn st clearNoteCert (body "clearNote") (coreFn "clearNote") = true := by
  decide +kernel
theorem hasTag_gen :
    chkFn st hasTagCert (body "hasTag") (coreFn "hasTag") = true := by
  decide +kernel

/-! ## End to end -/

theorem isEnabled_params :
    isEnabledCert.params.map (fun l => (l.m, l.bits)) = [("who", 160)] := by
  decide +kernel
theorem isEnabled_assume : isEnabledCert.assume.errors.isEmpty = true ∧
    isEnabledCert.assume.events.isEmpty = true ∧
    isEnabledCert.assume.imms.isEmpty = true ∧
    isEnabledCert.assume.reverts = false := by
  decide +kernel

/-- **`isEnabled(who)`**, direct: both hash `uint160(who)` as a `bytes32` key against the
    `_positions` mapping slot and test for non-zero. -/
theorem keyed_isEnabled_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {who : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hw : lookupValue bindings "who" = who) (hw' : who < 2 ^ 160)
    (hcd : world.calldata[0]? = some who)
    (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields keyedImp.model) keyedImp.model.errors
      keyedImp.model.events (body "isEnabled") core core.table (coreFn "isEnabled") world
      bindings bc imm ctx cs [Value.word who] :=
  directCert_sound (ws := [who]) isEnabled_gen hS hEnv hV0 hL
    (isEnabled_params ▸ ⟨hw, hw', trivial⟩)
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hcd)
    (fun _ => hK) (forall_mem_of_isEmpty isEnabled_assume.1)
    (fun h => absurd h (by rw [isEnabled_assume.2.2.2]; decide))
    (forall_mem_of_isEmpty isEnabled_assume.2.2.1)
    (forall_mem_of_isEmpty isEnabled_assume.2.1)

theorem hasTag_params :
    hasTagCert.params.map (fun l => (l.m, l.bits)) = [("id", 256), ("who", 160)] := by
  decide +kernel
theorem hasTag_assume : hasTagCert.assume.errors.isEmpty = true ∧
    hasTagCert.assume.events.isEmpty = true ∧
    hasTagCert.assume.imms.isEmpty = true ∧
    hasTagCert.assume.reverts = false := by
  decide +kernel

/-- **`hasTag(id, who)`**, direct: hashes `(id, who)` with `keccak256(abi.encode(id, who))`
    and reads the `mapping(bytes32 => bool)` entry. -/
theorem keyed_hasTag_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {id who : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hi : lookupValue bindings "id" = id) (hi' : id < 2 ^ 256)
    (hw : lookupValue bindings "who" = who) (hw' : who < 2 ^ 160)
    (hcd0 : world.calldata[0]? = some id) (hcd1 : world.calldata[1]? = some who)
    (hK : MappingKeccakAgrees oracle) (hWK : WordEncodeKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields keyedImp.model) keyedImp.model.errors
      keyedImp.model.events (body "hasTag") core core.table (coreFn "hasTag") world
      bindings bc imm ctx cs [Value.word id, Value.word who] :=
  directCert_sound (ws := [id, who]) hasTag_gen hS hEnv hV0 hL
    (hasTag_params ▸ ⟨hi, hi', hw, hw', trivial⟩)
    (fun j hj => by
      have h2 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases h2 with rfl | rfl <;> assumption)
    (fun _ => hK) (forall_mem_of_isEmpty hasTag_assume.1)
    (fun h => absurd h (by rw [hasTag_assume.2.2.2]; decide))
    (forall_mem_of_isEmpty hasTag_assume.2.2.1)
    (forall_mem_of_isEmpty hasTag_assume.2.1)
    (hWK := fun _ => hWK)

/-! ## Mutants (each rejected by the checker) -/

/-- Mutant 1: `isEnabled` hashes against slot offset 2 instead of 1 (`_positions`). -/
def wrongPosSlot : List MStmt :=
  (body "isEnabled").map fun s => match s with
    | .mstore (.literal 32) (.add (.localVar "raw_slot") (.literal 1)) =>
        .mstore (.literal 32) (.add (.localVar "raw_slot") (.literal 2))
    | _ => s

theorem mutant_pos_slot_rejected :
    chkFn st isEnabledCert wrongPosSlot (coreFn "isEnabled") = false := by
  decide +kernel

/-- Mutant 2: `pairOf` swaps the two returned tuple items. -/
def swappedPair : List MStmt :=
  match (body "pairOf").reverse with
  | .returnValues [a, b] :: rest => (rest.reverse) ++ [.returnValues [b, a]]
  | _ => body "pairOf"

theorem mutant_swapped_tuple_rejected :
    chkFn st pairOfCert swappedPair (coreFn "pairOf") = false := by
  decide +kernel

/-- Mutant 3: `hasTag` hashes against slot offset 3 instead of 4 (`tags`). -/
def wrongTagSlot : List MStmt :=
  (body "hasTag").map fun s => match s with
    | .mstore (.literal 32) (.add (.localVar "raw_slot") (.literal 4)) =>
        .mstore (.literal 32) (.add (.localVar "raw_slot") (.literal 3))
    | _ => s

theorem mutant_tag_slot_rejected :
    chkFn st hasTagCert wrongTagSlot (coreFn "hasTag") = false := by
  decide +kernel

theorem version_gen :
    VeritySolidCore.Direct.Bytes.chkConstString
      "_verity_slice_tmp_0" "_verity_slice_tmp_1" "_verity_memret__verity_slice_tmp_2"
      (body "version") (coreFn "version") = true := by
  decide +kernel

/-- **`version()`**, direct: returns the constant dynamic `string` `"1.0.0"` via `returnBytes`. -/
theorem keyed_version_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0) :
    DirectAgrees oracle (effectiveFields keyedImp.model) keyedImp.model.errors
      keyedImp.model.events (body "version") core core.table (coreFn "version") world
      bindings bc imm ctx cs [] :=
  VeritySolidCore.Direct.Bytes.constString_sound version_gen hS hEnv hV0

/-- Mutant 4: `version` returns length 4 instead of 5. -/
def wrongVersionLen : List MStmt :=
  (body "version").map fun s => match s with
    | .letVar "_verity_memret__verity_slice_tmp_2_length" (.literal 5) =>
        .letVar "_verity_memret__verity_slice_tmp_2_length" (.literal 4)
    | _ => s

theorem mutant_version_len_rejected :
    VeritySolidCore.Direct.Bytes.chkConstString
      "_verity_slice_tmp_0" "_verity_slice_tmp_1" "_verity_memret__verity_slice_tmp_2"
      wrongVersionLen (coreFn "version") = false := by
  decide +kernel

def clearTagCert : DFnCert :=
{ guards := some [(1, 160)],
  fmp := true,
  void := true,
  params := [{ m := "id", c := "id", bits := 256, fb32 := false },
             { m := "who", c := "who", bits := 160, fb32 := false }],
  rets := [],
  assume := { mappings := true,
              errors := [],
              reverts := false,
              events := [],
              imms := [],
              usesTime := false,
              wordEncodeKeccak := true,
              cleanBoolSlots := true,
              arrayKeccak := false,
              smallArraySlots := [] },
  body := VeritySolidCore.Direct.StC.block
            (VeritySolidCore.Direct.LC.cons
              0
              (VeritySolidCore.Direct.StC.selfCleanup 0)
              (VeritySolidCore.Direct.LC.cons
                0
                (VeritySolidCore.Direct.StC.skip)
                (VeritySolidCore.Direct.LC.cons
                  16
                  (VeritySolidCore.Direct.StC.block
                    (VeritySolidCore.Direct.LC.cons
                      16
                      (VeritySolidCore.Direct.StC.block
                        (VeritySolidCore.Direct.LC.cons
                          0
                          (VeritySolidCore.Direct.StC.declAlias
                            (Compiler.CompilationModel.Expr.localVar "id")
                            (VeritySolidCore.Direct.ECert.cleanup (VeritySolidCore.Direct.ECert.local 0)))
                          (VeritySolidCore.Direct.LC.cons
                            0
                            (VeritySolidCore.Direct.StC.declAlias
                              (Compiler.CompilationModel.Expr.localVar "who")
                              (VeritySolidCore.Direct.ECert.local 2))
                            (VeritySolidCore.Direct.LC.cons
                              0
                              (VeritySolidCore.Direct.StC.declEnv
                                (VeritySolidCore.Direct.EnvW.lit 0)
                                (VeritySolidCore.Direct.ECert.lit 1))
                              (VeritySolidCore.Direct.LC.cons
                                16
                                (VeritySolidCore.Direct.StC.callVoid
                                  [VeritySolidCore.Direct.ArgSrc.loc
                                     { m := "id", c := "_ic_arg_0", bits := 256, fb32 := false },
                                   VeritySolidCore.Direct.ArgSrc.loc
                                     { m := "who", c := "_ic_arg_1", bits := 160, fb32 := false },
                                   VeritySolidCore.Direct.ArgSrc.env (VeritySolidCore.Direct.EnvW.lit 0)]
                                  (VeritySolidCore.Direct.StC.block
                                    (VeritySolidCore.Direct.LC.cons
                                      0
                                      (VeritySolidCore.Direct.StC.selfCleanup 0)
                                      (VeritySolidCore.Direct.LC.cons
                                        0
                                        (VeritySolidCore.Direct.StC.skip)
                                        (VeritySolidCore.Direct.LC.cons
                                          0
                                          (VeritySolidCore.Direct.StC.skip)
                                          (VeritySolidCore.Direct.LC.cons
                                            16
                                            (VeritySolidCore.Direct.StC.block
                                              (VeritySolidCore.Direct.LC.cons
                                                0
                                                (VeritySolidCore.Direct.StC.declNone)
                                                (VeritySolidCore.Direct.LC.cons
                                                  8
                                                  (VeritySolidCore.Direct.StC.block
                                                    (VeritySolidCore.Direct.LC.cons
                                                      0
                                                      (VeritySolidCore.Direct.StC.declAlias
                                                        (Compiler.CompilationModel.Expr.localVar "id")
                                                        (VeritySolidCore.Direct.ECert.cleanup
                                                          (VeritySolidCore.Direct.ECert.local 0)))
                                                      (VeritySolidCore.Direct.LC.cons
                                                        0
                                                        (VeritySolidCore.Direct.StC.declAlias
                                                          (Compiler.CompilationModel.Expr.localVar "who")
                                                          (VeritySolidCore.Direct.ECert.local 2))
                                                        (VeritySolidCore.Direct.LC.cons
                                                          0
                                                          (VeritySolidCore.Direct.StC.declNone)
                                                          (VeritySolidCore.Direct.LC.cons
                                                            8
                                                            (VeritySolidCore.Direct.StC.callKeccakEncode
                                                              "_verity_slice_tmp_0"
                                                              "_verity_slice_tmp_1"
                                                              "k"
                                                              [VeritySolidCore.Direct.ArgSrc.loc
                                                                 { m := "id",
                                                                   c := "_ic_arg_0",
                                                                   bits := 256,
                                                                   fb32 := false },
                                                               VeritySolidCore.Direct.ArgSrc.loc
                                                                 { m := "who",
                                                                   c := "_ic_arg_1",
                                                                   bits := 160,
                                                                   fb32 := false }])
                                                            (VeritySolidCore.Direct.LC.cons
                                                              0
                                                              (VeritySolidCore.Direct.StC.assignAliasFB32 0)
                                                              (VeritySolidCore.Direct.LC.nil)))))))
                                                  (VeritySolidCore.Direct.LC.cons
                                                    0
                                                    (VeritySolidCore.Direct.StC.declAliasFB32 0)
                                                    (VeritySolidCore.Direct.LC.cons
                                                      0
                                                      (VeritySolidCore.Direct.StC.aliasDecl)
                                                      (VeritySolidCore.Direct.LC.mlet
                                                        "flag"
                                                        (VeritySolidCore.Direct.ECert.envLocal 0)
                                                        (VeritySolidCore.Direct.LC.cons
                                                          1
                                                          (VeritySolidCore.Direct.StC.callPtr
                                                            "raw_slot"
                                                            (SolidCore.Solidity.Source.StorageLayout.struct
                                                              [SolidCore.Solidity.Source.StorageLayout.struct
                                                                 [SolidCore.Solidity.Source.StorageLayout.struct
                                                                    [SolidCore.Solidity.Source.StorageLayout.dynamicArray
                                                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                         (SolidCore.Solidity.Source.Ty.fixedBytes 32)),
                                                                     SolidCore.Solidity.Source.StorageLayout.mapping
                                                                       (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                                                       (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                         (SolidCore.Solidity.Source.Ty.uint256))]],
                                                               SolidCore.Solidity.Source.StorageLayout.mapping
                                                                 (SolidCore.Solidity.Source.Ty.uint256)
                                                                 (SolidCore.Solidity.Source.StorageLayout.mapping
                                                                   (SolidCore.Solidity.Source.Ty.address)
                                                                   (SolidCore.Solidity.Source.StorageLayout.struct
                                                                     [SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                        0
                                                                        2
                                                                        false
                                                                        (SolidCore.Solidity.Source.Ty.uint256),
                                                                      SolidCore.Solidity.Source.StorageLayout.packedScalar
                                                                        2
                                                                        2
                                                                        false
                                                                        (SolidCore.Solidity.Source.Ty.uint256)])),
                                                               SolidCore.Solidity.Source.StorageLayout.mapping
                                                                 (SolidCore.Solidity.Source.Ty.address)
                                                                 (SolidCore.Solidity.Source.StorageLayout.mapping
                                                                   (SolidCore.Solidity.Source.Ty.address)
                                                                   (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                     (SolidCore.Solidity.Source.Ty.uint256))),
                                                               SolidCore.Solidity.Source.StorageLayout.mapping
                                                                 (SolidCore.Solidity.Source.Ty.fixedBytes 32)
                                                                 (SolidCore.Solidity.Source.StorageLayout.scalar
                                                                   (SolidCore.Solidity.Source.Ty.bool))])
                                                            []
                                                            (VeritySolidCore.Direct.StC.block
                                                              (VeritySolidCore.Direct.LC.cons
                                                                0
                                                                (VeritySolidCore.Direct.StC.skip)
                                                                (VeritySolidCore.Direct.LC.cons
                                                                  1
                                                                  (VeritySolidCore.Direct.StC.block
                                                                    (VeritySolidCore.Direct.LC.cons
                                                                      1
                                                                      (VeritySolidCore.Direct.StC.aliasAssignSlot)
                                                                      (VeritySolidCore.Direct.LC.nil)))
                                                                  (VeritySolidCore.Direct.LC.nil)))))
                                                          (VeritySolidCore.Direct.LC.cons
                                                            0
                                                            (VeritySolidCore.Direct.StC.aliasFrom 0)
                                                            (VeritySolidCore.Direct.LC.cons
                                                              6
                                                              (VeritySolidCore.Direct.StC.storeBoolClean
                                                                0
                                                                (VeritySolidCore.Direct.ECert.local 0)
                                                                (VeritySolidCore.Direct.SCert.mappingFB32
                                                                  0
                                                                  (VeritySolidCore.Direct.SCert.member
                                                                    (VeritySolidCore.Direct.SCert.root 0))
                                                                  1
                                                                  true))
                                                              (VeritySolidCore.Direct.LC.nil))))))))))
                                            (VeritySolidCore.Direct.LC.nil)))))))
                                (VeritySolidCore.Direct.LC.nil))))))
                      (VeritySolidCore.Direct.LC.nil)))
                  (VeritySolidCore.Direct.LC.nil)))) }

theorem clearTag_gen : chkFn st clearTagCert (body "clearTag") (coreFn "clearTag") = true := by
  decide +kernel

/-- **`clearTag(id, who)`**, direct under explicit `CleanBoolSlots`: clears `tags[keccak256(abi.encode(id, who))]`. -/
theorem keyed_clearTag_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {id who : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hA : ArgsBound bindings [("id", 256), ("who", 160)] [id, who])
    (hC : CalldataWords world [id, who])
    (hK : MappingKeccakAgrees oracle) (hWK : WordEncodeKeccakAgrees oracle)
    (hCB : CleanBoolSlots world) :
    DirectAgrees oracle (effectiveFields keyedImp.model) keyedImp.model.errors
      keyedImp.model.events (body "clearTag") core core.table (coreFn "clearTag") world
      bindings bc imm ctx cs [Value.word id, Value.word who] :=
  directCert_sound clearTag_gen hS hEnv hV0 hL hA hC (fun _ => hK) (by intro _ h; cases h)
    (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
    (hWK := fun _ => hWK) (hCB := fun _ => hCB)

/-- Mutant 5: `clearTag` without declaring `cleanBoolSlots := true` is rejected by the checker. -/
theorem mutant_clearTag_no_cleanBool_rejected :
    chkFn st { clearTagCert with assume := { clearTagCert.assume with cleanBoolSlots := false } }
      (body "clearTag") (coreFn "clearTag") = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Keyed
