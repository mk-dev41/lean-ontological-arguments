import OntologicalArguments.Modal

/-
  Plantinga's modal ontological argument (MOA) and the reverse argument (RMOA).

  `G` is "a maximally great being exists". Maximal greatness includes necessary
  existence, so both arguments share the premise that G, if true, is necessary:
  `Valid (G → □G)`. They differ only in their possibility premise:

    MOA:  ◇G,  hence G       RMOA:  ◇¬G,  hence ¬G

  Results:
    * `moa`              MOA is valid on symmetric (KB) frames.
    * `rmoa`             RMOA is valid on EVERY frame (system K).
    * `possibility_premises_incompatible`  on KB frames, ◇G and ◇¬G cannot both hold.
    * `moa_fails_in_S4`  MOA is invalid in S4: symmetry is essential.
    * `both_possible_in_S4`  in S4, ◇G and ◇¬G can hold together.

  So the two arguments are not formally symmetric: RMOA needs no frame
  condition, while MOA needs B. Once B is granted, everything rests on which
  possibility premise is better supported.
-/

namespace OntologicalArguments

variable {W : Type}

/-- The shared premise: G, if true, is necessarily true. -/
def NecIfTrue (R : W → W → Prop) (G : W → Prop) : Prop :=
  Valid (fun w => G w → Box R G w)

/-- MOA: ◇G ⊢ G, on symmetric frames. -/
theorem moa {R : W → W → Prop} {G : W → Prop} (hB : IsB R) (hN : NecIfTrue R G)
    (w : W) (hPoss : Dia R G w) : G w := by
  obtain ⟨v, hv, hG⟩ := hPoss
  exact hN v hG w (hB w v hv)

/-- MOA with the stronger conclusion □G. -/
theorem moa_box {R : W → W → Prop} {G : W → Prop} (hB : IsB R) (hN : NecIfTrue R G)
    (w : W) (hPoss : Dia R G w) : Box R G w :=
  hN w (moa hB hN w hPoss)

/-- RMOA: ◇¬G ⊢ ¬G, with no frame condition at all. -/
theorem rmoa {R : W → W → Prop} {G : W → Prop} (hN : NecIfTrue R G)
    (w : W) (hPoss : Dia R (fun u => ¬ G u) w) : ¬ G w := by
  intro hG
  obtain ⟨v, hv, hnot⟩ := hPoss
  exact hnot (hN w hG v hv)

/-- ¬□G follows from ◇¬G directly, without the shared premise or any frame condition. -/
theorem rmoa_not_box {R : W → W → Prop} {G : W → Prop}
    (w : W) (hPoss : Dia R (fun u => ¬ G u) w) : ¬ Box R G w := by
  intro hbox
  obtain ⟨v, hv, hnot⟩ := hPoss
  exact hnot (hbox v hv)

/-- On KB frames the two possibility premises cannot both be true. -/
theorem possibility_premises_incompatible {R : W → W → Prop} {G : W → Prop}
    (hB : IsB R) (hN : NecIfTrue R G) (w : W) :
    ¬ (Dia R G w ∧ Dia R (fun u => ¬ G u) w) :=
  fun ⟨h1, h2⟩ => rmoa hN w h2 (moa hB hN w h1)

/-- The S5 versions, as corollaries. -/
theorem moa_S5 {R : W → W → Prop} {G : W → Prop} (h5 : IsS5 R) (hN : NecIfTrue R G)
    (w : W) (hPoss : Dia R G w) : Box R G w :=
  moa_box h5.isB hN w hPoss

/-! ## Countermodel: MOA is invalid in S4

  Two worlds. `false` sees both; `true` sees only itself.
  G holds only at `true`. -/

def s4R : Bool → Bool → Prop := fun w v => w = false ∨ v = true
def s4G : Bool → Prop := fun w => w = true

theorem s4R_isS4 : IsS4 s4R := by
  refine ⟨?_, ?_⟩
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

theorem s4R_not_B : ¬ IsB s4R := by
  intro h
  rcases h false true (Or.inl rfl) with h' | h'
  · cases h'
  · cases h'

theorem s4_necIfTrue : NecIfTrue s4R s4G := by
  intro w hG v hv
  subst hG
  rcases hv with h | h
  · cases h
  · exact h

/-- In S4, ◇G and the shared premise hold at `false`, yet G fails there. -/
theorem moa_fails_in_S4 :
    IsS4 s4R ∧ NecIfTrue s4R s4G ∧ Dia s4R s4G false ∧ ¬ s4G false :=
  ⟨s4R_isS4, s4_necIfTrue, ⟨true, Or.inl rfl, rfl⟩, fun h => Bool.noConfusion h⟩

/-- In S4, both possibility premises hold at once at `false`. -/
theorem both_possible_in_S4 :
    Dia s4R s4G false ∧ Dia s4R (fun u => ¬ s4G u) false :=
  ⟨⟨true, Or.inl rfl, rfl⟩, ⟨false, Or.inl rfl, fun h => Bool.noConfusion h⟩⟩

end OntologicalArguments
