import Contracts.Common
import Compiler.CheckContract

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind
open Verity.EVM.Uint256

-- `fallback payable nonreentrant(lock)`: accepts ether and keeps the lock; the fallback adds
-- `msg.value` to `received` and calls `target`, which re-enters it
-- (`test/FallbackNonReentrantSmoke.t.sol`).
verity_contract PayableFallbackNonReentrantSmoke where
  storage
    lock : Uint256 := slot 0
    target : Address := slot 1
    received : Uint256 := slot 2

  fallback payable nonreentrant(lock)
      local_obligations [low_level_call_refinement := assumed "The low-level call must be shown to refine the intended external-call behavior."] := do
    let paid ← msgValue
    let current ← getStorage received
    setStorage received (add current paid)
    let callee ← getStorageAddr target
    let _ok := call 1000000 (addressToWord callee) 0 0 0 0 0
    pure ()

  function setTarget (callee : Address) : Unit := do
    setStorageAddr target callee

  function totalReceived () : Uint256 := do
    let current ← getStorage received
    return current

#check_contract PayableFallbackNonReentrantSmoke

example :
    (PayableFallbackNonReentrantSmoke.spec.functions.find? (·.name == "fallback")).map
        (fun fn => (fn.isPayable, fn.reentrancyTrusted, fn.nonReentrantLock)) =
      some (true, false, some "lock") := by
  rfl

end Contracts.Smoke
