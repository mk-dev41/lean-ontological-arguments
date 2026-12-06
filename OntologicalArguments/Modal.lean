/-
  A shallow semantic embedding of modal logic in plain Lean 4.

  A proposition is a predicate on worlds. □ and ◇ quantify over accessible
  worlds. No modal system is built in: each frame condition is stated as a
  hypothesis, so every theorem shows exactly which conditions its proof uses.
-/

namespace OntologicalArguments

variable {W : Type}

def Box (R : W → W → Prop) (p : W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → p v

def Dia (R : W → W → Prop) (p : W → Prop) : W → Prop :=
  fun w => ∃ v, R w v ∧ p v

end OntologicalArguments
