/-!
Report of a Solidity function slice lowered to `CompilationModel`.

A slice is not a whole-contract invariant. `opaqueMembers` are layout records
copied from solc and deliberately not given an executable encoding.
-/
namespace Compiler.CompilationModel.SolidityImport

/-- One function whose body was translated. Library helpers are included even
when the executable model inlines them. -/
structure ImportedFunction where
  contract : String
  name : String
  declId : Nat
  paramTypes : List String
  deriving Repr, BEq

/-- A memory-struct parameter replaced by the static members the slice reads.
`headWord` is the member's index in the Solidity memory/ABI head, derived from
the struct declaration order. This is not an ABI decoder. -/
structure ParamProjection where
  /-- The imported function whose parameter is projected. -/
  function : String
  parameter : String
  member : String
  structName : String
  headWord : Nat
  modelParam : String
  ignoredMembers : List String
  deriving Repr, BEq

/-- A struct member present in solc's storage layout that this slice does not encode. -/
structure OpaqueMember where
  field : String
  name : String
  solcType : String
  wordOffset : Nat
  byteOffset : Nat
  deriving Repr, BEq

/-- What is known about a Verity compiler-correctness proof for one imported
function. There is no `covered` case: the importer has no decision procedure
for `SupportedSpec` and builds no witness, so it never claims coverage. -/
inductive CompilerProofStatus where
  /-- No compiler-correctness theorem is instantiated for this function. -/
  | unavailable (reason : String)
  deriving Repr, BEq

def CompilerProofStatus.toText : CompilerProofStatus → String
  | .unavailable reason => s!"unavailable ({reason})"

/-- Why `compilerProof` is `unavailable` for every imported function. -/
def noCompilerProofReason : String :=
  "the importer builds no SupportedSpec witness; compiled code is only tested by A/B/C"

/-- One construct a root reaches that the importer could not lower. Recorded
only under `Profile.collectUnsupported`; the construct is skipped and lowering
continues, so later entries may be consequences of earlier skips. -/
structure UnsupportedConstruct where
  file : String
  line : Nat
  column : Nat
  /-- solc AST `nodeType` of the rejected node. -/
  kind : String
  reason : String
  /-- Enclosing functions at the failure, root first. -/
  closure : List String
  /-- Empty, or why this entry may be a consequence of an earlier skip: the
  skipped bindings it reads, or a failure at the root boundary after a skip. -/
  followOn : String := ""
  deriving Repr, BEq

def UnsupportedConstruct.toText (c : UnsupportedConstruct) : String :=
  let tag := if c.followOn.isEmpty then "" else s!" [possibly consequential: {c.followOn}]"
  s!"  {c.file}:{c.line}:{c.column} {c.kind}: {c.reason} (closure {String.intercalate " -> " c.closure}){tag}"

/-- A trusted shortcut the importer applied: instead of lowering the inline-assembly block at
`file:line:column`, it used the fixed lowering `lowering`, because the block's
`yulBlockFingerprint` equals the fingerprint `fingerprint` of the `trustedImporterShortcuts`
entry for the constant `fingerprintName`. The model of that block is the fixed lowering, not a translation of the
block, so a proof about the root relies on the two agreeing. -/
structure ShortcutUse where
  fingerprintName : String
  fingerprint : String
  lowering : String
  file : String
  line : Nat
  column : Nat
  deriving Repr, BEq

def ShortcutUse.toText (u : ShortcutUse) : String :=
  s!"  shortcut {u.fingerprintName} lowering {u.lowering} fingerprint {u.fingerprint} at {u.file}:{u.line}:{u.column}"

/-- A direct call `library.function(...)` at `file:line:column` that solc lowers to a
`DELEGATECALL` into the linked library and that the model replaces by the body of the
declaration `declId` (`Profile.linkedLibrariesMatchSource`). A proof about the root relies on
the deployment linking `library` to code that behaves as solc's compilation of that source. -/
structure LinkedLibraryCall where
  library : String
  function : String
  declId : Nat
  file : String
  line : Nat
  column : Nat
  deriving Repr, BEq

def LinkedLibraryCall.toText (u : LinkedLibraryCall) : String :=
  s!"  linked library {u.library}.{u.function} decl {u.declId} at {u.file}:{u.line}:{u.column}"

/-- Deployment code of the target's C3 chain that has an effect the model lacks.
`CompilationModel.constructor` only installs the immutables the importer binds
(`bindChainImmutables`); every other effect of deployment is left out: constructor statements
along the whole inheritance chain, constructor modifiers, base-constructor arguments and state
variable initializers. A write to a bound immutable whose computation has no other effect is
modelled (the model takes its value as a constructor argument or reads it from the source) and
is never listed. Nor is a computation that can only revert (checked arithmetic, a division, an
index, an enum conversion): it rules out some deployments and leaves no state the model lacks.
A `require`, `assert` or `revert` is listed all the same. A proof that starts from a deployed state must not assume the model's
constructor produced it. -/
structure UnmodelledDeployment where
  file : String
  line : Nat
  column : Nat
  /-- solc AST `nodeType` of the deployment code left out. -/
  kind : String
  /-- The chain contract the code belongs to. -/
  contract : String
  reason : String
  deriving Repr, BEq

def UnmodelledDeployment.toText (d : UnmodelledDeployment) : String :=
  s!"  {d.file}:{d.line}:{d.column} {d.kind}: {d.reason} (in {d.contract})"

/-- Static status of one root. Without `collectUnsupported` a root is listed
only if it was importable. With it, a root whose lowering recorded a construct
is listed with `unsupported` non-empty and `denoteCovered = false`; such a root
proves nothing, and the import then emits no model and no theorems.
`compilable` is not recorded here: it depends on the compiler, not the import,
and `Differential` reports it next to these fields. -/
structure FunctionStatus where
  function : String
  /-- `executableStmtListCovered` holds on the lowered body. The kernel-checked form of
  this fact, for all roots together, is the theorem `x.covered`. -/
  denoteCovered : Bool
  compilerProof : CompilerProofStatus
  /-- Constructs recorded under `collectUnsupported`, in source order. -/
  unsupported : List UnsupportedConstruct := []
  /-- Shortcuts the lowered body uses, in lowering order. Empty for a root recorded as
  unsupported: its lowering is discarded. -/
  shortcuts : List ShortcutUse := []
  /-- Linked library calls the lowered body inlines, in lowering order (empty for a root
  recorded as unsupported). -/
  linkedLibraryCalls : List LinkedLibraryCall := []
  deriving Repr, BEq

/-- The `status` line of one root, followed by its unsupported constructs, then by the
shortcuts and linked library calls its model uses. -/
def FunctionStatus.toText (st : FunctionStatus) : String :=
  let shortcuts := st.shortcuts.map ShortcutUse.toText ++
    st.linkedLibraryCalls.map LinkedLibraryCall.toText
  if st.unsupported.isEmpty then
    String.intercalate "\n" <|
      s!"status {st.function} importable denoteCovered {st.denoteCovered} compilerProof {st.compilerProof.toText}" ::
      shortcuts
  else
    String.intercalate "\n" <|
      s!"status {st.function} unsupported constructs {st.unsupported.length} denoteCovered false compilerProof {st.compilerProof.toText}" ::
      (st.unsupported.map UnsupportedConstruct.toText ++ shortcuts)

/-- One certified ordinary entrypoint: the model function name, its four-byte selector, and the
payability solc's own ABI reports for it. A raw transaction to a payable ordinary entrypoint may
carry value, so the certificate has to carry that fact and the runner checks it against the
model. -/
structure CertifiedEntry where
  name : String
  selector : Nat
  isPayable : Bool
  deriving Repr, BEq

/-- The source dispatch surface certified against solc's own ABI and method-ID map on the same
pinned compilation. Only a whole-contract import of a complete surface carries one: a partial or
explicit import cannot claim the contract's dispatch table, and a survey (`collectUnsupported`) is
not an import. -/
structure CertifiedDispatch where
  /-- Ordinary entrypoints in model order. -/
  ordinary : List CertifiedEntry
  /-- `some payable` when the contract declares a fallback, `none` when it has none. -/
  fallbackPayable : Option Bool := none
  deriving Repr, BEq

/-- Provenance and closure report. `sourceDigest` covers sources, solc settings,
the compiler release identity, and the importer sources. -/
structure ImportReport where
  importerVersion : String
  solcLongVersion : String
  solcSha256 : String
  settingsJson : String
  sourceDigest : String
  contract : String
  /-- The imported functions, in `solidity_import` order. -/
  roots : List String
  /-- One status per root, in `roots` order. -/
  functions : List FunctionStatus
  includedFunctions : List ImportedFunction
  excludedFunctions : List ImportedFunction
  projections : List ParamProjection
  storageFields : List String
  /-- Solidity names of each storage field's mapping keys (`""` when unnamed). -/
  storageKeys : List (String × List String) := []
  opaqueMembers : List OpaqueMember
  /-- The statement denotation exposes the exact panic bytes. Legacy scalar
  projections still erase failure bytes; the differential runner retains them. -/
  observesPanicPayload : Bool := false
  /-- Remappings Foundry infers (from `lib/` and nested library configs) that the imports
  used, as `name=target`. They are also in `settingsJson`. -/
  inferredRemappings : List String := []
  /-- How far resolving the imports read the libraries for remappings: `none`, `configs`
  (library configurations only) or `full` (every library directory). -/
  remappingScan : String := "none"
  /-- The certified dispatch surface, present only for a whole-contract import. A raw transaction
  runner refuses to dispatch without it. -/
  certifiedDispatch : Option CertifiedDispatch := none
  /-- Deployment code with an effect the model lacks, in deployment order (base contracts
  first). Empty when the model's constructor matches the deployment's effect on the
  contract's state. -/
  unmodelledDeployment : List UnmodelledDeployment := []
  deriving Repr, BEq

/-- Whether some root recorded an unsupported construct (`collectUnsupported`). -/
def ImportReport.hasUnsupported (r : ImportReport) : Bool :=
  r.functions.any (!·.unsupported.isEmpty)

/-- The located diagnostic for `unmodelledDeployment`, when it is not empty. -/
def ImportReport.unmodelledDeploymentText? (r : ImportReport) : Option String :=
  if r.unmodelledDeployment.isEmpty then none else
    some <| String.intercalate "\n" <|
      (s!"deployment not modelled: {r.unmodelledDeployment.length} site(s) of {r.contract}'s " ++
        "deployment code have effects the model's constructor does not perform; a property of " ++
        "the deployed initial state does not follow from the model") ::
      r.unmodelledDeployment.map UnmodelledDeployment.toText

/-- Stable, reviewable inventory of the translated closure and explicit exclusions. -/
def ImportReport.toText (r : ImportReport) : String := Id.run do
  let mut lines := [s!"importer {r.importerVersion}", s!"solc {r.solcLongVersion}",
    s!"solcSha256 {r.solcSha256}", s!"digest {r.sourceDigest}",
    s!"contract {r.contract}"] ++ r.roots.map (s!"root {·}") ++ [s!"settings {r.settingsJson}"] ++
    r.inferredRemappings.map (s!"inferred remapping {·}") ++
    (if r.remappingScan == "none" then [] else [s!"remapping scan {r.remappingScan}"])
  for st in r.functions do
    lines := lines ++ [st.toText]
  for fn in r.includedFunctions do
    lines := lines ++ [s!"include {fn.contract}.{fn.name} decl {fn.declId} params {fn.paramTypes}"]
  for fn in r.excludedFunctions do
    lines := lines ++ [s!"exclude {fn.contract}.{fn.name} decl {fn.declId} params {fn.paramTypes}"]
  for p in r.projections do
    lines := lines ++ [s!"projection {p.function} {p.parameter}.{p.member} head {p.headWord} as {p.modelParam} ignored {p.ignoredMembers}"]
  for name in r.storageFields do
    let keys := (r.storageKeys.find? (·.1 == name)).map (·.2) |>.getD []
    lines := lines ++ [s!"storage {name} keys {keys}"]
  for m in r.opaqueMembers do
    lines := lines ++ [s!"opaque {m.field}.{m.name} {m.solcType} word {m.wordOffset} byte {m.byteOffset}"]
  for d in r.unmodelledDeployment do
    lines := lines ++ [s!"deployment not modelled {d.file}:{d.line}:{d.column} {d.kind} in {d.contract}: {d.reason}"]
  return String.intercalate "\n" lines ++ "\n"

end Compiler.CompilationModel.SolidityImport
