import Compiler.SolidityImport.TransactionAccess
import Compiler.SolidityImport.Report
import Verity.Core.Model.DenoteRawDispatch
import Compiler.Hex
import Compiler.Keccak.Sponge
import Compiler.CompilationModel.AbiHelpers
import Compiler.CompilationModel.SelectorInteropHelpers
import Lean.Data.Json

/-! JSON bridge for the Denote sequence adapter. Input arguments are complete
word-aligned source ABI payloads, decoded using the function binding policy.
Unsupported observations fail instead of supplying synthetic values. -/
namespace Compiler.CompilationModel.SolidityImport.SequenceRunner
open Lean Denote Transactions Verity.Core

private def word (j : Json) : Except String Nat := do
  let s ← j.getStr?
  let some n := s.toNat? | throw "expected decimal model word"
  unless n < 2^256 do throw "model word exceeds uint256"
  return n

private def getWord (j : Json) (key : String) : Except String Nat := do
  word (← j.getObjVal? key)

private def hexBytes (bytes : List UInt8) : String :=
  "0x" ++ String.ofList (bytes.flatMap fun byte =>
    [Compiler.Hex.hexDigit (byte.toNat / 16), Compiler.Hex.hexDigit (byte.toNat % 16)])

private def hexWord (n : Nat) : String := hexBytes (wordBytes n)
private def hexAddress (n : Nat) : String := hexBytes ((wordBytes n).drop 12)

/-- Scalar ABI cleanup matching the compiler's event-word normalization. -/
private def eventWord (ty : ParamType) (value : Nat) : Except String Nat := do
  match ty with
  | .uint256 | .bytes32 => pure (value % 2^256)
  | .uint8 => pure (value % 2^8)
  | .uint16 => pure (value % 2^16)
  | .uintN bits =>
      unless 0 < bits && bits ≤ 256 && bits % 8 == 0 do throw "invalid event integer width"
      pure (value % 2^bits)
  | .int256 => pure (value % 2^256)
  | .intN bits =>
      unless 0 < bits && bits < 256 && bits % 8 == 0 do throw "invalid event integer width"
      -- `signextend`: the low `bits` bits, their sign copied into the upper bits.
      let low := value % 2^bits
      pure (if low < 2^(bits - 1) then low else low + (2^256 - 2^bits))
  | .bytesN 4 => pure ((value % 2^256) &&& ((2^32 - 1) * 2^224))
  | .bytesN 1 => pure ((value % 2^256) &&& ((2^8 - 1) * 2^248))
  | .address => pure (value % 2^160)
  | .bool => pure (if value == 0 then 0 else 1)
  | _ => throw "unsupported event observation parameter type"

/-- Exact scalar event encoding from actual Denote emissions and model declarations.
Denote's legacy eventless executor retains arguments in source order. -/
private def encodeEvent (account : Nat) (definitions : List EventDef)
    (event : Verity.Event) : Except String Json := do
  let [definition] := definitions.filter (·.name == event.name)
    | throw s!"observed event must resolve uniquely: {event.name}"
  let topic0 := hexBytes (KeccakEngine.keccak256_str (eventSignature definition)).data.toList
  unless event.indexedArgs.isEmpty do
    -- Closed log transport: the complete logged topics and ABI payload words,
    -- reported as executed so a wrong selector or topic is an observation.
    unless event.indexedArgs.length ≤ 4 do throw "logged event has more than four topics"
    let topics := event.indexedArgs.map fun topic => hexWord topic.val
    return Json.mkObj [("address", toJson (hexAddress account)), ("topics", toJson topics),
      ("data", toJson (hexBytes (event.args.flatMap fun word => wordBytes word.val)))]
  unless definition.params.length == event.args.length do throw "event argument count differs"
  let pairs ← (definition.params.zip event.args).mapM fun (parameter, value) => do
    pure (parameter, ← eventWord parameter.ty value.val)
  let indexed := pairs.filter (fun p => p.1.kind == .indexed)
  unless indexed.length ≤ 3 do throw "event has more than three indexed parameters"
  let topics := topic0 :: indexed.map (fun p => hexWord p.2)
  let data := (pairs.filter (fun p => p.1.kind == .unindexed)).flatMap (fun p => wordBytes p.2)
  return Json.mkObj [("address", toJson (hexAddress account)),
    ("topics", toJson topics), ("data", toJson (hexBytes data))]

/-- Requested deployment observations in the `deployment.py` schema: the
caller's nonce and balance, then exact code, nonce and balance of every planned
account. Planned addresses come from EVM trace discovery, never from the model. -/
private def observeDeployment (account : Nat) (world : Verity.ContractState)
    (transaction : Json) : Except String (Option Json) := do
  let .ok requested := transaction.getObjVal? "observeAccounts" | return none
  let planned ← (← requested.getArr?).toList.mapM word
  unless planned.all (· < 2^160) && !planned.contains account do
    throw "invalid planned deployment account"
  let state := fun address => world.accountWorld (Address.ofNat address)
  let quantities := fun address =>
    [("address", toJson (hexAddress address)), ("nonce", toJson (state address).nonce.val),
     ("balance", toJson (state address).balance.val)]
  return some (Json.mkObj [("creator", Json.mkObj (quantities account)),
    ("accounts", toJson (planned.map fun address => Json.mkObj (quantities address ++
      [("code", toJson (hexBytes ((state address).code.map fun byte => UInt8.ofNat byte.val)))])))])

/-- Bytes of a `0x`-prefixed, even-length hex string. -/
private def hexCode? (text : String) : Option (List (Fin 256)) := do
  unless text.startsWith "0x" do none
  let digits ← (text.toList.drop 2).mapM Compiler.Hex.hexCharToNat?
  unless digits.length % 2 == 0 do none
  return (List.range (digits.length / 2)).map fun index =>
    ⟨(digits[2 * index]! * 16 + digits[2 * index + 1]!) % 256, Nat.mod_lt _ (by decide)⟩

private def pair (j : Json) : Except String (Nat × Nat) := do
  match (← j.getArr?).toList with
  | [a, b] => return (← word a, ← word b)
  | _ => throw "expected pair of decimal words"

/-- The entry point of a call that selects no function of `model`: `receive` for empty calldata,
`fallback` for any other call, and `fallback` for empty calldata too when there is no
`receive` (the compiled dispatcher's `defaultDispatchCase`). `none`: the call reverts with
empty data. -/
private def defaultEntry (model : CompilationModel) (emptyCalldata : Bool) :
    Except String (Option FunctionSpec) := do
  let special (name : String) :=
    model.functions.filter fun fn => !fn.isInternal && fn.name == name
  let receives := special "receive"
  let fallbacks := special "fallback"
  unless receives.length ≤ 1 && fallbacks.length ≤ 1 do throw "ambiguous model entry point"
  return if emptyCalldata then receives.head?.orElse fun _ => fallbacks.head?
    else fallbacks.head?

/-- Replay one pinned initial storage world through real Denote execution. -/
private def hexVal (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else throw "raw payload must be lower-case hexadecimal"

/-- Canonical raw payload: `0x` plus an even number of lower-case hex digits. `0x` is the empty
payload; an odd digit count is an adapter error, never a truncated payload. -/
private def hexToBytes (s : String) : Except String (List UInt8) := do
  unless s.startsWith "0x" do throw "raw payload must be 0x-prefixed hex"
  let digits := (s.drop 2).toString.toList
  unless digits.length % 2 == 0 do throw "raw payload must have an even number of hex digits"
  let rec go : List Char → Except String (List UInt8)
    | [] => pure []
    | a :: b :: rest => do
        let hi ← hexVal a
        let lo ← hexVal b
        pure (UInt8.ofNat (hi * 16 + lo) :: (← go rest))
    | _ => throw "raw payload must have an even number of hex digits"
  go digits

/-- Build the raw dispatch surface from the *certified* table, refusing anything that does not
match the model: an unresolved or duplicated name, a selector the model does not compute, a fallback
whose presence or payability differs. Raw mode never falls back to `model.functions`. -/
def certifiedSourceDispatch (model : CompilationModel)
    (cert : CertifiedDispatch) : Except String Denote.SourceDispatch := do
  let externalFns := model.functions.filter fun fn =>
    !fn.isInternal && !isInteropEntrypointName fn.name
  let mut entries : List (Nat × FunctionSpec) := []
  let mut seen : List Nat := []
  for entry in cert.ordinary do
    let candidates := externalFns.filter fun fn => fn.name == entry.name
    let [fn] := candidates | throw s!"certified entrypoint {entry.name} does not resolve uniquely"
    let computed := (KeccakEngine.keccak256_selector (functionSignature fn)).toNat
    unless computed == entry.selector do
      throw s!"certified selector for {entry.name} differs from the model's"
    unless fn.isPayable == entry.isPayable do
      throw s!"certified payability for {entry.name} differs from the model's"
    if seen.contains entry.selector then
      throw s!"certified selector for {entry.name} is duplicated"
    seen := entry.selector :: seen
    entries := entries ++ [(entry.selector, fn)]
  let modelOrdinary := externalFns.filter fun fn => fn.name != "fallback"
  unless modelOrdinary.length == cert.ordinary.length do
    throw "certified surface omits an ordinary entrypoint"
  if model.functions.any (fun fn => !fn.isInternal && fn.name == "receive") then
    throw "certified surface does not support receive entrypoints"
  let modelFallback := model.functions.find? fun fn => !fn.isInternal && fn.name == "fallback"
  match cert.fallbackPayable, modelFallback with
  | none, none => pure ()
  | some payable, some fn =>
      unless fn.isPayable == payable do
        throw "certified fallback payability differs from the model's"
  | none, some _ => throw "certified surface omits the model's fallback"
  | some _, none => throw "certified surface claims a fallback the model does not have"
  return { entries := entries, fallback := modelFallback }

def execute (model : CompilationModel) (oracle : DenoteOracle) (input : Json)
    (byteCalls : ByteCallEnvironment := {})
    (certifiedDispatch : Option CertifiedDispatch := none) : Except String Json := do
  let account ← getWord input "account"
  unless account < 2^160 do throw "model account exceeds address width"
  let storage ← (← (← input.getObjVal? "storage").getArr?).toList.mapM pair
  unless (storage.map Prod.fst).eraseDups.length == storage.length do
    throw "duplicate initial model storage slot"
  let externalStorage ← match input.getObjVal? "externalStorage" with
    | .error _ => pure []
    | .ok rows => (← rows.getArr?).toList.mapM fun row => do
        match (← row.getArr?).toList with
        | [owner, slot, value] =>
            let owner ← word owner
            unless owner < 2^160 do throw "foreign storage account exceeds address width"
            unless owner != account do throw "caller storage must use the caller storage input"
            return ((owner, ← word slot), ← word value)
        | _ => throw "expected foreign storage account/slot/value triple"
  unless (externalStorage.map Prod.fst).eraseDups.length == externalStorage.length do
    throw "duplicate foreign initial storage slot"
  unless externalStorage.isEmpty || byteCalls.adversary.isSome do
    throw "foreign initial storage requires an explicit byte-call environment"
  let foreignWorld := Verity.defaultState.withStorageWords fun key =>
    match key with
    | .contractSlot owner slot => Uint256.ofNat
        ((externalStorage.find? (·.1 == (owner, slot))).map Prod.snd |>.getD 0)
    | _ => 0
  let mut world := storage.foldl
    (fun current entry => current.writePhysicalSlot entry.1 (Uint256.ofNat entry.2))
    { foreignWorld with thisAddress := Address.ofNat account }
  -- Runtime code of the executing account, as deployed on the source route; absent
  -- while its constructor runs. The importer reads it through `address(this)` only in
  -- zero tests, which agree with the compiled route's own nonempty code; a read whose
  -- operand equals the executing account only at runtime is outside the validated domain.
  if let .ok code := input.getObjVal? "selfCode" then
    let some code := hexCode? (← code.getStr?)
      | throw "executing account code must be 0x-prefixed hex"
    if code.isEmpty then throw "executing account code must be nonempty"
    let address := Address.ofNat account
    world := world.writeAccount address { world.accountWorld address with code }
  -- Runtime code of foreign accounts, as deployed on the EVM routes; observed by
  -- code-length reads. The caller's own code is given by `selfCode` above.
  if let .ok rows := input.getObjVal? "accountCode" then
    for row in ← rows.getArr? do
      let [owner, code] := (← row.getArr?).toList | throw "expected account/code pair"
      let owner ← word owner
      unless owner < 2^160 && owner != account do throw "invalid foreign code account"
      let text ← code.getStr?
      let some code := hexCode? text | throw "foreign account code must be 0x-prefixed hex"
      let address := Address.ofNat owner
      unless (world.accountWorld address).code.isEmpty do throw "duplicate foreign code account"
      world := world.writeAccount address { world.accountWorld address with code }
  -- Balances of foreign accounts, as held on the EVM routes; observed by code-hash
  -- reads, which tell an existing account without code from an empty one (EIP-161).
  if let .ok rows := input.getObjVal? "accountBalance" then
    for row in ← rows.getArr? do
      let (owner, balance) ← pair row
      unless owner < 2^160 && owner != account && balance != 0 && balance < 2^256 do
        throw "invalid foreign balance account"
      let address := Address.ofNat owner
      unless (world.accountWorld address).balance.val == 0 do
        throw "duplicate foreign balance account"
      world := world.writeAccount address
        { world.accountWorld address with balance := Uint256.ofNat balance }
  -- Nonces of foreign accounts, as held on the EVM routes: a contract created with
  -- empty runtime code exists with nonce 1 and nothing else (EIP-161), which
  -- code-hash reads tell from an empty account.
  if let .ok rows := input.getObjVal? "foreignNonce" then
    for row in ← rows.getArr? do
      let (owner, nonce) ← pair row
      unless owner < 2^160 && owner != account && nonce != 0 do
        throw "invalid foreign nonce account"
      let some bounded := (if h : nonce < 2^64 then some (⟨nonce, h⟩ : Fin (2^64)) else none)
        | throw "foreign account nonce exceeds 64 bits"
      let address := Address.ofNat owner
      unless (world.accountWorld address).nonce.val == 0 do
        throw "duplicate foreign nonce account"
      world := world.writeAccount address { world.accountWorld address with nonce := bounded }
  -- A deployed EVM contract starts at nonce 1 (EIP-161); the caller states it.
  if let .ok nonce := input.getObjVal? "accountNonce" then
    let nonce ← word nonce
    let some bounded := (if h : nonce < 2^64 then some (⟨nonce, h⟩ : Fin (2^64)) else none)
      | throw "account nonce exceeds 64 bits"
    let current := world.accountWorld (Address.ofNat account)
    world := world.writeAccount (Address.ofNat account) { current with nonce := bounded }
  -- Initial balance of the caller contract, as funded on the EVM routes.
  if let .ok bal := input.getObjVal? "selfBalance" then
    let bal ← word bal
    let current := world.accountWorld (Address.ofNat account)
    world := { world.writeAccount (Address.ofNat account)
      { current with balance := Uint256.ofNat bal } with
      selfBalance := Uint256.ofNat bal }
  -- Block hashes as the EVM routes' chain has them, by block number. The model applies the
  -- 256-block window itself, so hashes outside it may be given too; a read of a hash inside the
  -- window that is missing here is an instrumentation error.
  if let .ok rows := input.getObjVal? "blockHashes" then
    let hashes ← (← rows.getArr?).toList.mapM pair
    unless (hashes.map Prod.fst).eraseDups.length == hashes.length do
      throw "duplicate block hash"
    unless hashes.all (fun row => row.1 < 2^256 && row.2 < 2^256) do
      throw "block number or hash exceeds 256 bits"
    world := { world with blockHashes := fun number =>
      (hashes.find? (·.1 == number)).map fun row => Uint256.ofNat row.2 }
  -- The deployment's immutables, by name: the same values for every transaction.
  let immutableRows ← match input.getObjVal? "immutables" with
    | .error _ => pure []
    | .ok rows => (← rows.getArr?).toList.mapM fun row => do
        match (← row.getArr?).toList with
        | [name, value] => return (← name.getStr?, ← word value)
        | _ => throw "expected immutable name/value pair"
  unless (immutableRows.map Prod.fst).eraseDups.length == immutableRows.length do
    throw "duplicate immutable value"
  -- Every declared immutable needs its deployment value; values for other names cannot
  -- affect execution and are ignored, so one deployment serves every model of a source.
  for imm in model.immutables do
    let some (_, value) := immutableRows.find? (·.1 == imm.name)
      | throw s!"missing value for immutable {imm.name}"
    -- The compiled constructor cleans its argument to the immutable's type, so a value
    -- outside the type is not a deployment of either route.
    let fits : Bool := match imm.ty with
      | .bool => value < 2
      | .address => value < 2 ^ 160
      | .uint8 => value < 2 ^ 8
      | .uint16 => value < 2 ^ 16
      | .uintN bits => value < 2 ^ bits
      | .intN bits => value < 2 ^ (bits - 1) || 2 ^ 256 - 2 ^ (bits - 1) ≤ value
      | .bytesN bytes => value % 2 ^ (8 * (32 - bytes)) == 0
      | _ => true
    unless fits do throw s!"value for immutable {imm.name} is outside its type"
  let immutables : String → Uint256 := fun name =>
    Uint256.ofNat ((immutableRows.find? (·.1 == name)).map Prod.snd |>.getD 0)
  let externalFns := model.functions.filter fun fn =>
    !fn.isInternal && !isInteropEntrypointName fn.name
  let hasFallbackOrReceive := model.functions.any fun fn =>
    !fn.isInternal && isInteropEntrypointName fn.name
  let dispatch := externalFns.map fun fn =>
    (fn, (KeccakEngine.keccak256_selector (functionSignature fn)).toNat)
  unless (dispatch.map Prod.snd).eraseDups.length == dispatch.length do
    throw "ambiguous model function selectors"
  let dispatchTable := dispatch.map fun (fn, sel) => (sel, fn)
  -- A certified surface is the only dispatch table raw mode will use; without one it refuses
  -- rather than fabricating a table from `model.functions`.
  let certifiedSource ← match certifiedDispatch with
    | some cert => some <$> certifiedSourceDispatch model cert
    | none => pure none
  let publicByteCalls : ByteCallEnvironment :=
    match byteCalls.selfDelegate with
    | some _ => byteCalls
    | none =>
        { byteCalls with
          selfDelegate := some (buildSelfDelegateHandler oracle model dispatchTable
            hasFallbackOrReceive immutables byteCalls defaultSelfDelegateFuel) }
  let tracedByteCalls : ByteCallEnvironment :=
    match byteCalls.selfDelegate with
    | some _ => byteCalls
    | none =>
        { byteCalls with
          selfDelegate := some (buildTracedSelfDelegateHandler oracle model dispatchTable
            hasFallbackOrReceive immutables byteCalls defaultSelfDelegateFuel) }
  let transactions ← (← input.getObjVal? "transactions").getArr?
  let mut rows := #[]
  let mut ids : List String := []
  for transaction in transactions do
    let ident ← transaction.getObjValAs? String "id"
    if ident.isEmpty || ids.contains ident then throw "nonempty unique model transaction ids required"
    ids := ident :: ids
    let sender ← getWord transaction "sender"
    unless sender < 2^160 do throw "model sender exceeds address width"
    let target ← getWord transaction "target"
    unless target == account do throw "foreign model target not supported by scalar adapter"
    let value ← getWord transaction "value"
    let timestamp ← getWord transaction "timestamp"
    let number ← getWord transaction "blockNumber"
    let observed ← (← (← transaction.getObjVal? "observe").getArr?).toList.mapM pair
    unless observed.all (fun p => p.1 < 2^160) do
      throw "observed storage account exceeds address width"
    unless byteCalls.adversary.isSome || observed.all (fun p => p.1 == account) do
      throw "foreign storage observation not supported by scalar adapter"
    let rawFlag ← match transaction.getObjVal? "raw" with
      | .ok flag => flag.getBool?
      | .error _ => pure false
    let outcome ← if rawFlag then do
        -- Raw: the payload's own bytes select and decode the entrypoint.
        if transaction.getObjVal? "function" |>.isOk then
          throw "raw transactions take their entrypoint from the payload"
        let some sourceDispatch := certifiedSource
          | throw "raw mode requires a certified dispatch surface"
        let bytes ← hexToBytes (← transaction.getObjValAs? String "data")
        let tx : DenoteTransaction :=
          { sender, txOrigin := sender, thisAddress := account, msgValue := value,
            blockTimestamp := timestamp, blockNumber := number, chainId := 31337,
            functionSelector := 0, args := [] }
        let initial := beginTransaction (withTransactionContext world tx)
        let plan ← match planRaw oracle model sourceDispatch bytes tx initial with
          | .error reason => throw reason
          | .ok plan => pure plan
        match plan with
        | .revert result => do
            let some revertBytes := result.revertData
              | throw "raw rejection must carry exact revert bytes"
            pure (result.success, result.invalid, revertBytes, initial, ([] : List (Nat × Nat)),
              result.events)
        | .execute fn bindings selector => do
            let execWorld ← match creditIncomingValue initial tx.msgValue with
              | .error reason => throw reason
              | .ok credited => pure credited
            let state := rawFrame execWorld bindings selector bytes model.errors immutables
              tracedByteCalls
            let (pub, pubWorld) := denoteSelectedWithWorld oracle model fn bindings selector bytes
              initial execWorld immutables publicByteCalls
            let traced ← executeTracedBodyFrom oracle (effectiveFields model) state fn.body
              model.events (rollbackWorld := initial)
            unless traced.frame.success == pub.success do
              throw "traced raw execution status differs from public Denote"
            unless traced.frame.invalid == pub.invalid do
              throw "traced raw INVALID status differs from public Denote"
            unless traced.frame.world.selfBalance == pubWorld.selfBalance &&
                (traced.frame.world.accountWorld (Address.ofNat account)).balance ==
                  (pubWorld.accountWorld (Address.ofNat account)).balance do
              throw "traced raw balance differs from public Denote"
            if pub.success then
              let expected := match pub.returnData with
                | some returned => returned
                | none =>
                    let words := if pub.returnWords.isEmpty then pub.returnValue.toList
                      else pub.returnWords
                    words.flatMap wordBytes
              unless traced.frame.data == expected do
                throw "traced raw return data differs from public Denote"
            else if pub.invalid then
              unless traced.frame.data.isEmpty do
                throw "traced raw INVALID carried return bytes"
            else
              let some expected := pub.revertData
                | throw "raw rejection must carry exact revert bytes"
              unless traced.frame.data == expected do
                throw "traced raw revert bytes differ from public Denote"
            unless Denote.encodeEvents traced.frame.world.events == pub.events do
              throw "traced raw events differ from public Denote"
            let touched ← traced.touched.filterMapM fun key =>
              match key with
              | .slot slot => pure (some (account, slot))
              | .contractSlot owner slot => do
                  unless owner < 2^160 && slot < 2^256 do throw "invalid byte-call storage access"
                  unless owner != account do
                    throw "byte-call caller access must use caller storage key"
                  pure (some (owner, slot))
              | .transient _ => pure none
              | _ => throw "unencoded model storage key"
            pure (pub.success, pub.invalid, traced.frame.data, traced.frame.world, touched, pub.events)
      else do
        let name ← transaction.getObjValAs? String "function"
        -- A call that selects no function of the model (`defaultDispatch`): empty calldata, which has
        -- no selector (`calldataLength` 0), or a selector the model does not have.
        let defaultDispatch := (transaction.getObjValAs? Bool "defaultDispatch").toOption.getD false
        let emptyCalldata ← match transaction.getObjVal? "calldataLength" with
          | .error _ => pure false
          | .ok length =>
              unless (← word length) == 0 do throw "model calldata length must be zero when given"
              pure true
        unless !emptyCalldata || defaultDispatch do throw "empty calldata selects no model function"
        let args ← (← (← transaction.getObjVal? "args").getArr?).toList.mapM word
        unless !emptyCalldata || args.isEmpty do throw "empty calldata has no argument words"
        let selector ← if emptyCalldata then pure 0 else getWord transaction "selector"
        unless selector < 2^32 do throw "model selector exceeds four bytes"
        let entry : Option FunctionSpec ←
          if defaultDispatch then do
            unless emptyCalldata || (dispatch.filter (fun entry => entry.2 == selector)).isEmpty do
              throw "default dispatch declared for calldata that selects a model function"
            defaultEntry model emptyCalldata
          else do
            let candidates := externalFns.filter fun fn =>
              fn.name == name || functionSignature fn == name
            if candidates.isEmpty then throw s!"model function must resolve uniquely: {name}"
            let [selected] := dispatch.filter (fun entry => entry.2 == selector)
              | throw "source calldata selector does not resolve to a model function"
            unless selected.1.name == name || functionSignature selected.1 == name do
              throw "source calldata selector differs from model function"
            pure (some selected.1)
        let tx : DenoteTransaction :=
          { sender, txOrigin := sender, thisAddress := account, msgValue := value,
            blockTimestamp := timestamp, blockNumber := number, chainId := 31337,
            functionSelector := selector, args }
        let context := withTransactionContext world tx
        let initial := beginTransaction
          (if emptyCalldata then { context with calldataSize := 0 } else context)
        -- No entry point, or a value sent to one that is not payable: the dispatcher reverts with
        -- empty data before any code runs, so no value moves.
        let reverts : Bool := match entry with
          | none => true
          | some fn => value != 0 && !fn.isPayable
        let publicResult : DenoteResult :=
          match entry with
          | some fn =>
              if reverts then revertedResult oracle model initial
              else denoteFunction oracle model fn tx (creditCallValue initial)
                (byteCalls := publicByteCalls) (immutables := immutables)
          | none => revertedResult oracle model initial
        let result : TracedFrameResult ←
          match entry with
          | none => pure ⟨⟨false, [], initial, false⟩, []⟩
          | some fn =>
              if reverts then pure ⟨⟨false, [], initial, false⟩, []⟩ else
              match bindExternalParams selector fn.bindingParams args with
              | none => pure ⟨⟨false, [], initial, false⟩, []⟩
              | some bindings =>
                  executeTracedBody oracle (effectiveFields model) initial
                    bindings fn.body model.events model.errors selector tracedByteCalls immutables
        unless result.frame.success == publicResult.success do
          throw "traced execution status differs from public Denote"
        unless result.frame.invalid == publicResult.invalid do
          throw "traced INVALID status differs from public Denote"
        if publicResult.success then
          -- A byte-level return carries its exact bytes; the word projection is the older ABI path.
          let expected := match publicResult.returnData with
            | some bytes => bytes
            | none =>
                let returned := if publicResult.returnWords.isEmpty then publicResult.returnValue.toList
                  else publicResult.returnWords
                returned.flatMap wordBytes
          unless result.frame.data == expected do
            throw "traced return data differs from public Denote"
        if !publicResult.success then
          if publicResult.invalid then
            unless result.frame.data.isEmpty do throw "traced INVALID carried return bytes"
          else if let some bytes := publicResult.revertData then
            unless result.frame.data == bytes do throw "traced revert bytes differ from public Denote"
        let touched ← result.touched.filterMapM fun key =>
          match key with
          | .slot slot => pure (some (account, slot))
          | .contractSlot owner slot => do
              unless owner < 2^160 && slot < 2^256 do throw "invalid byte-call storage access"
              unless owner != account do throw "byte-call caller access must use caller storage key"
              pure (some (owner, slot))
          | .transient _ => pure none
          | _ => throw "unencoded model storage key"
        pure (publicResult.success, publicResult.invalid, result.frame.data, result.frame.world,
          touched, publicResult.events)
    let (success, invalid, data, newWorld, touched, events) := outcome
    let touched := touched.eraseDups
    let slots := (touched ++ observed).eraseDups
    world := newWorld
    unless slots.all (fun (owner, slot) => owner != account || world.readSlot slot ==
        (world.accountWorld (Address.ofNat account)).storageAt slot) do
      throw "model flat/account storage observations are incoherent"
    let emitted ← world.events.mapM (encodeEvent account model.events)
    unless !rawFlag || Denote.encodeEvents world.events == events do
      throw "traced raw events differ from public Denote"
    let deployment ← observeDeployment account world transaction
    rows := rows.push (Json.mkObj <| [
      ("id", toJson ident),
      ("status", toJson (if success then "ok" else if invalid then "invalid" else "revert")),
      ("data", toJson (hexBytes data)),
      ("touched", toJson (touched.map fun (owner, slot) => [hexAddress owner, hexWord slot])),
      ("storage", toJson (slots.map fun (owner, slot) =>
        let key := if owner == account then Verity.StorageKey.slot slot
          else Verity.StorageKey.contractSlot owner slot
        [hexAddress owner, hexWord slot, hexWord (world.storageWords key).val])),
      ("events", toJson emitted)] ++ (deployment.map (("deployment", ·))).toList)
  return Json.arr rows

/-- The generated model driver supplies the actual model and hash oracle. -/
def run (model : CompilationModel) (oracle : DenoteOracle) (args : List String)
    (configure : Json → Except String ByteCallEnvironment := fun _ => pure {})
    (certifiedDispatch : Option CertifiedDispatch := none) : IO UInt32 := do
  let [input, output] := args | throw (IO.userError "expected INPUT OUTPUT")
  let parsed ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  let byteCalls ← IO.ofExcept (configure parsed)
  let result ← IO.ofExcept (execute model oracle parsed byteCalls certifiedDispatch)
  IO.FS.writeFile output (Json.compress result)
  return 0
end Compiler.CompilationModel.SolidityImport.SequenceRunner
