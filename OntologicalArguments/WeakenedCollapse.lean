import OntologicalArguments.WeakenedOA

/-
  Modal collapse and the weakened argument: what exactly blocks it.

    * `g_axioms`, `g_no_collapse`  A non-trivial countermodel. Positivity is
      "g has φ necessarily", so positive properties need not be had by
      everything, and can hold contingently of other individuals
      (`g_positive_contingent`). The axioms hold on a symmetric frame, yet
      some truth is not necessary.
    * `g_not_complete`  That model violates Gödel's completeness axiom
      (for every φ, φ or ¬φ is positive).
    * `collapse_of_complete`  Adding completeness forces collapse: on
      reflexive, symmetric frames, A1–A3 plus completeness give Q → □Q
      for every Q.
    * `complete_consistent`  A1–A3 plus completeness have a model, so the
      collapse result is not vacuous.

  So, on reflexive symmetric frames, the absence of completeness is what
  keeps the weakened argument from collapsing.
-/

namespace OntologicalArguments.WeakenedOA

variable {W D : Type}

/-- Gödel's completeness axiom: every property or its negation is positive. -/
def Complete (M : Model W D) : Prop :=
  ∀ w φ, M.P φ w ∨ M.P (fun x u => ¬ φ x u) w

/-! ## A non-trivial countermodel to collapse -/

/-- Worlds and individuals are both `Bool`; every world sees every world.
    φ is positive iff `true` has φ necessarily. The empty property is negative. -/
def gModel : Model Bool Bool where
  R := fun _ _ => True
  P := fun φ w => Box (fun _ _ => True) (φ true) w
  N := fun ψ _ => ∀ x u, ¬ ψ x u

theorem g_axioms : A1 gModel ∧ A2 gModel ∧ A3 gModel ∧ IsSymmetric gModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨fun _ _ => False, fun _ _ h => h⟩
  · intro w φ ψ hP hB hN
    exact hN true w (hB w trivial true (hP w trivial))
  · intro _ _ _ _ hφ
    exact hφ
  · exact fun _ _ _ => trivial

/-- Positivity here is not trivial: a positive property can fail of another
    individual, and hold of it at one world but not another. -/
def posProp : Bool → Bool → Prop := fun x u => x = true ∨ u = true

theorem g_positive_contingent :
    gModel.P posProp false ∧ posProp false true ∧ ¬ posProp false false := by
  refine ⟨fun _ _ => Or.inl rfl, Or.inr rfl, ?_⟩
  intro h
  rcases h with h | h <;> cases h

theorem g_no_collapse : ¬ ∀ (p : Bool → Prop) (w : Bool), p w → Box gModel.R p w := by
  intro h
  have hbad := h (fun b => b = true) true rfl false trivial
  cases hbad

theorem g_not_complete : ¬ Complete gModel := by
  intro hC
  rcases hC false (fun _ u => u = true) with h | h
  · have hbad := h false trivial
    cases hbad
  · exact h true trivial rfl

/-! ## Completeness forces collapse -/

/-- On reflexive, symmetric frames, the weakened argument plus completeness entails
    modal collapse. -/
theorem collapse_of_complete (M : Model W D) (h1 : A1 M) (h2 : A2 M) (h3 : A3 M)
    (hRefl : ∀ w, M.R w w) (hB : IsSymmetric M) (hC : Complete M)
    (Q : W → Prop) (w : W) (hQ : Q w) : Box M.R Q w := by
  have hex : ∃ x, AP M x w := T1 M h1 h2 h3 hB w w (hRefl w)
  obtain ⟨g, hg⟩ := hex
  rcases hC w (fun _ u => Q u) with hP | hP
  · exact hg _ hP
  · exact absurd hQ (hg _ hP w (hRefl w))

/-- The weakened argument plus completeness is consistent, on a reflexive symmetric frame. -/
theorem complete_consistent :
    A1 trivialModel ∧ A2 trivialModel ∧ A3 trivialModel ∧
    (∀ w, trivialModel.R w w) ∧ IsSymmetric trivialModel ∧ Complete trivialModel := by
  obtain ⟨c1, c2, c3, c4⟩ := consistent
  refine ⟨c1, c2, c3, fun _ => trivial, c4, ?_⟩
  intro w φ
  exact (Classical.em (φ () w)).elim Or.inl Or.inr

/-! ## Reflexivity cannot be dropped

  Two worlds that see only each other: symmetric, but no world sees itself.
  φ is positive at w iff φ holds of the one individual at the other world. -/

def symModel : Model Bool Unit where
  R := fun w v => v = !w
  P := fun φ w => φ () (!w)
  N := fun ψ w => ¬ ψ () (!w)

/-- The axioms and completeness hold on a symmetric, irreflexive frame,
    yet modal collapse fails. So `collapse_of_complete` needs reflexivity. -/
theorem collapse_needs_reflexivity :
    A1 symModel ∧ A2 symModel ∧ A3 symModel ∧ IsSymmetric symModel ∧
    Complete symModel ∧ (∀ w, ¬ symModel.R w w) ∧
    ¬ ∀ (p : Bool → Prop) (w : Bool), p w → Box symModel.R p w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨fun _ _ => False, fun h => h⟩
  · intro w _ _ hP hB hN
    exact hN (hB (!w) rfl () hP)
  · intro _ _ hφ v hv
    subst hv
    exact hφ
  · intro w v h
    subst h
    cases w <;> rfl
  · intro _ _
    exact Classical.em _
  · intro w h
    cases w <;> cases h
  · intro h
    have hbad := h (fun b => b = true) true rfl false rfl
    cases hbad

end OntologicalArguments.WeakenedOA
