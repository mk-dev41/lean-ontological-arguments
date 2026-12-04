import OntologicalArguments.Modal

/-
  Formalization of the weakened ontological argument (A1, A2, A3, Def 1, C1-C3, T1).

  Shallow embedding of higher-order modal logic in plain Lean 4:
    * propositions are predicates on worlds,
    * properties are maps from individuals to such predicates,
    * the domain of individuals is constant across worlds.

  Every theorem quantifies over ALL frames and ALL interpretations of P and N,
  so a proof here is validity in that whole class of models.
-/

namespace OntologicalArguments.WeakenedOA

/-- An interpretation: accessibility, positivity and negativity. -/
structure Model (W D : Type) where
  R : W → W → Prop
  P : (D → W → Prop) → W → Prop
  N : (D → W → Prop) → W → Prop

variable {W D : Type}

/-- Def 1: AP(x) ≡ ∀φ(P(φ) → ☐φ(x)) -/
def AP (M : Model W D) (x : D) : W → Prop :=
  fun w => ∀ φ, M.P φ w → Box M.R (φ x) w

/-- A1: ∃ψ N(ψ), at every world. -/
def A1 (M : Model W D) : Prop :=
  ∀ w, ∃ ψ, M.N ψ w

/-- A2: P(φ) ∧ ☐∀x(φ(x) → ψ(x)) → ¬N(ψ), at every world. -/
def A2 (M : Model W D) : Prop :=
  ∀ w φ ψ, M.P φ w → Box M.R (fun u => ∀ x, φ x u → ψ x u) w → ¬ M.N ψ w

/-- A3: P(AP), at every world. -/
def A3 (M : Model W D) : Prop :=
  ∀ w, M.P (AP M) w

/-- The frame condition characterizing system B. -/
def IsSymmetric (M : Model W D) : Prop :=
  ∀ w v, M.R w v → M.R v w

/-- ∃x AP(x), as a world-indexed proposition. -/
def ExAP (M : Model W D) : W → Prop :=
  fun u => ∃ x, AP M x u

/-! ## Validity -/

/-- C1, read with an existential: P(φ) → ◊∃x φ(x). -/
theorem C1 (M : Model W D) (h1 : A1 M) (h2 : A2 M) (w : W)
    (φ : D → W → Prop) (hP : M.P φ w) :
    Dia M.R (fun u => ∃ x, φ x u) w := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨ψ, hN⟩ := h1 w
  refine h2 w φ ψ hP ?_ hN
  intro v hv x hφ
  exact (hno ⟨v, hv, ⟨x, hφ⟩⟩).elim

/-- C2: ◊∃x AP(x). -/
theorem C2 (M : Model W D) (h1 : A1 M) (h2 : A2 M) (h3 : A3 M) (w : W) :
    Dia M.R (ExAP M) w :=
  C1 M h1 h2 w (AP M) (h3 w)

/-- Key lemma: AP(x) → ☐AP(x). This is where A3 does its work. -/
theorem AP_necessary (M : Model W D) (h3 : A3 M) (w : W) (x : D)
    (h : AP M x w) : Box M.R (AP M x) w :=
  h (AP M) (h3 w)

/-- C3: ◊☐∃x AP(x). -/
theorem C3 (M : Model W D) (h1 : A1 M) (h2 : A2 M) (h3 : A3 M) (w : W) :
    Dia M.R (Box M.R (ExAP M)) w := by
  obtain ⟨v, hv, x, hx⟩ := C2 M h1 h2 h3 w
  exact ⟨v, hv, fun u hu => ⟨x, AP_necessary M h3 v x hx u hu⟩⟩

/-- T1: ☐∃x AP(x), on symmetric (system B) frames. -/
theorem T1 (M : Model W D) (h1 : A1 M) (h2 : A2 M) (h3 : A3 M)
    (hB : IsSymmetric M) (w : W) : Box M.R (ExAP M) w := by
  obtain ⟨v, hv, x, hx⟩ := C2 M h1 h2 h3 w
  have hxw : AP M x w := AP_necessary M h3 v x hx w (hB w v hv)
  exact fun u hu => ⟨x, AP_necessary M h3 w x hxw u hu⟩

/-! ## Consistency: A1-A3 have a model on a symmetric frame -/

def trivialModel : Model Unit Unit where
  R := fun _ _ => True
  P := fun φ w => φ () w
  N := fun φ w => ¬ φ () w

theorem consistent :
    A1 trivialModel ∧ A2 trivialModel ∧ A3 trivialModel ∧ IsSymmetric trivialModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun _ => ⟨fun _ _ => False, fun h => h⟩
  · exact fun w _ _ hP hB hN => hN (hB w trivial () hP)
  · exact fun _ _ hφ _ _ => hφ
  · exact fun _ _ _ => trivial

/-! ## C1 with a free x (as literally written) does not follow -/

def twoIndividuals : Model Unit Bool where
  R := fun _ _ => True
  P := fun φ w => φ true w
  N := fun φ w => ¬ φ true w

theorem C1_literal_fails :
    A1 twoIndividuals ∧ A2 twoIndividuals ∧ A3 twoIndividuals ∧
    ¬ ∀ (φ : Bool → Unit → Prop) (x : Bool) (w : Unit),
        twoIndividuals.P φ w → Dia twoIndividuals.R (φ x) w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun _ => ⟨fun _ _ => False, fun h => h⟩
  · exact fun w _ _ hP hB hN => hN (hB w trivial true hP)
  · exact fun _ _ hφ _ _ => hφ
  · intro h
    obtain ⟨_, _, hv⟩ := h (fun x _ => x = true) false () rfl
    cases hv

/-! ## Symmetry cannot be dropped: T1 fails on a reflexive, transitive frame -/

/-- Worlds: `false` sees both worlds, `true` sees only itself. -/
def s4Model : Model Bool Unit where
  R := fun w v => w = false ∨ v = true
  P := fun φ _ => ∀ x, φ x true
  N := fun φ _ => ∀ x, ¬ φ x true

theorem s4_axioms : A1 s4Model ∧ A2 s4Model ∧ A3 s4Model := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun _ => ⟨fun _ _ => False, fun _ h => h⟩
  · exact fun _ _ _ hP hB hN => hN () (hB true (Or.inr rfl) () (hP ()))
  · intro _ x φ hφ v hv
    rcases hv with h | rfl
    · cases h
    · exact hφ x

theorem s4_frame :
    (∀ w, s4Model.R w w) ∧
    (∀ w v u, s4Model.R w v → s4Model.R v u → s4Model.R w u) ∧
    ¬ IsSymmetric s4Model := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro w v u h1 h2
    rcases h1 with h | rfl
    · exact Or.inl h
    · rcases h2 with h | h
      · cases h
      · exact Or.inr h
  · intro h
    rcases h false true (Or.inl rfl) with h' | h'
    · cases h'
    · cases h'

theorem s4_not_T1 : ¬ Box s4Model.R (ExAP s4Model) false := by
  intro h
  obtain ⟨x, hx⟩ := h false (Or.inl rfl)
  have hbad := hx (fun _ w => w = true) (fun _ => rfl) false (Or.inl rfl)
  cases hbad

/-! ## The axioms do not force modal collapse (p → ☐p) -/

def noCollapseModel : Model Bool Unit where
  R := fun _ _ => True
  P := fun φ _ => ∀ x u, φ x u
  N := fun φ _ => ∀ x u, ¬ φ x u

theorem no_modal_collapse :
    A1 noCollapseModel ∧ A2 noCollapseModel ∧ A3 noCollapseModel ∧
    IsSymmetric noCollapseModel ∧
    ¬ ∀ (p : Bool → Prop) (w : Bool), p w → Box noCollapseModel.R p w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => ⟨fun _ _ => False, fun _ _ h => h⟩
  · exact fun w _ _ hP hB hN => hN () w (hB w trivial () (hP () w))
  · exact fun _ x _ _ hφ v _ => hφ x v
  · exact fun _ _ _ => trivial
  · intro h
    have hbad := h (fun b => b = true) true rfl false trivial
    cases hbad


end OntologicalArguments.WeakenedOA
