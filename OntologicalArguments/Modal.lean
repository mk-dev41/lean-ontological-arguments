/-
  Shared base: a shallow semantic embedding of modal logic in plain Lean 4.

  A proposition is a predicate on worlds. □ and ◇ quantify over accessible
  worlds. A modal system is never built in: it is a hypothesis about `R`,
  so every theorem states exactly which frame conditions its proof used.
-/

namespace OntologicalArguments

variable {W : Type}

def Box (R : W → W → Prop) (p : W → Prop) : W → Prop :=
  fun w => ∀ v, R w v → p v

def Dia (R : W → W → Prop) (p : W → Prop) : W → Prop :=
  fun w => ∃ v, R w v ∧ p v

/-- Truth at every world of the frame. -/
def Valid (p : W → Prop) : Prop := ∀ w, p w

/-! ## Frame conditions -/

def Reflexive  (R : W → W → Prop) : Prop := ∀ w, R w w
def Symmetric  (R : W → W → Prop) : Prop := ∀ w v, R w v → R v w
def Transitive (R : W → W → Prop) : Prop := ∀ w v u, R w v → R v u → R w u
def Euclidean  (R : W → W → Prop) : Prop := ∀ w v u, R w v → R w u → R v u

/-- KB: symmetric frames. -/
def IsB  (R : W → W → Prop) : Prop := Symmetric R
/-- S4: reflexive and transitive. -/
def IsS4 (R : W → W → Prop) : Prop := Reflexive R ∧ Transitive R
/-- S5: an equivalence relation. -/
def IsS5 (R : W → W → Prop) : Prop := Reflexive R ∧ Symmetric R ∧ Transitive R

theorem IsS5.isB {R : W → W → Prop} (h : IsS5 R) : IsB R := h.2.1

theorem IsS5.isS4 {R : W → W → Prop} (h : IsS5 R) : IsS4 R := ⟨h.1, h.2.2⟩

/-- Dual of axiom 5 (◇□p → □p) holds on Euclidean frames. -/
theorem dia_box_to_box {R : W → W → Prop} (hE : Euclidean R) (p : W → Prop) (w : W)
    (h : Dia R (Box R p) w) : Box R p w := by
  obtain ⟨v, hv, hbox⟩ := h
  exact fun u hu => hbox u (hE w v u hv hu)

end OntologicalArguments
