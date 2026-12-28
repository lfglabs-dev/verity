module

public section

namespace Compiler

inductive ProofStatus
  | proved
  | assumed
  | unchecked
  deriving Repr, @[expose] BEq, DecidableEq, Inhabited

def ProofStatus.toJsonString : ProofStatus → String
  | .proved => "proved"
  | .assumed => "assumed"
  | .unchecked => "unchecked"

end Compiler

end
