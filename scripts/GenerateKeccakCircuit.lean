import Compiler.Keccak.Circuit

/-!
# Keccak circuit generator

Standalone maintenance script that regenerates `Compiler/Keccak/CircuitData.lean` from the
symbolic trace in `Compiler/Keccak/Circuit.lean`. It lives outside the library so that
`Compiler.Keccak.Circuit` stays free of `IO`. Run it from the repository root, with
`Compiler.Keccak.Circuit` built and on `LEAN_PATH`:

    lean --run scripts/GenerateKeccakCircuit.lean
-/

namespace KeccakEngine

/-- Renders one circuit instruction as Lean source. -/
def instrToCode : Instr → String
  | .xor a b => s!"  Instr.xor {a} {b}"
  | .xor_const a c => s!"  Instr.xor_const {a} {c.toNat}#64"
  | .and a b => s!"  Instr.and {a} {b}"
  | .not a => s!"  Instr.not {a}"
  | .rotl a n => s!"  Instr.rotl {a} {n}"

/-- Generates the unrolled circuit and writes it to `CircuitData.lean`. -/
def generateCircuitFile : IO Unit := do
  let mut out := "import Compiler.Keccak.Circuit\n\n"
  out := out ++ "set_option maxRecDepth 100000\n"
  out := out ++ "set_option maxHeartbeats 0\n\n"
  out := out ++ "namespace KeccakEngine\n\n"

  let instructionsPerRound := 155

  for r in [:24] do
    out := out ++ s!"def sha3_round_{r} : Array Instr := #[\n"
    let mut lines : Array String := #[]
    let startIdx := r * instructionsPerRound
    let endIdx := (r + 1) * instructionsPerRound
    for i in [startIdx : endIdx] do
      lines := lines.push (instrToCode full_keccak_circuit[i]!)
    out := out ++ (String.intercalate ",\n" lines.toList)
    out := out ++ "\n]\n\n"

  out := out ++ "end KeccakEngine\n"

  IO.FS.writeFile "Compiler/Keccak/CircuitData.lean" out
  IO.println "CircuitData.lean successfully generated!"

end KeccakEngine

def main : IO Unit := KeccakEngine.generateCircuitFile
