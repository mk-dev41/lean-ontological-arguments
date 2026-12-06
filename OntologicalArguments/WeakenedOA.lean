import OntologicalArguments.Modal

/-
  Formalization of the weakened ontological argument (A1*, A2*, A3, Def, C1-C3, T1).
  Lean names A1 and A2 correspond to the paper's (A1*) and (A2*).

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

/-- (Def): AP(x) ≡ ∀φ(P(φ) → ☐φ(x)) -/
def AP (M : Model W D) (x : D) : W → Prop :=
  fun w => ∀ φ, M.P φ w → Box M.R (φ x) w

/-- (A1*): ∃ψ N(ψ), at every world. -/
def A1 (M : Model W D) : Prop :=
  ∀ w, ∃ ψ, M.N ψ w

/-- (A2*): P(φ) ∧ ☐∀x(φ(x) → ψ(x)) → ¬N(ψ), at every world. -/
def A2 (M : Model W D) : Prop :=
  ∀ w φ ψ, M.P φ w → Box M.R (fun u => ∀ x, φ x u → ψ x u) w → ¬ M.N ψ w

/-- (A3): P(AP), at every world. -/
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

/-! ## Consistency: (A1*), (A2*), (A3) have a model on a symmetric frame -/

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
