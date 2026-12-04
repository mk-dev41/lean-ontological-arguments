import OntologicalArguments.Modal

/-
  Gödel's ontological argument and Scott's variant, on the shared modal base.

  Constant domain `D` of individuals. A property is `D → W → Prop`.
  Positivity `P` is world-relative. Axioms (as in Benzmüller & Woltzenlogel Paleo):

    A1  P(¬φ) ↔ ¬P(φ)
    A2  P(φ) ∧ □∀x(φx → ψx) → P(ψ)
    A3  P(G),   where G(x) ≡ ∀φ(P(φ) → φx)
    A4  P(φ) → □P(φ)
    A5  P(NE),  where NE(x) ≡ ∀φ(ess φ x → □∃y φy)

  Gödel's essence:  ess φ x ≡ ∀ψ(ψx → □∀y(φy → ψy))
  Scott's essence:  ess φ x ≡ φx ∧ ∀ψ(ψx → □∀y(φy → ψy))

  Results:
    * `godel_inconsistent`  With Gödel's essence, A1, A2, A3, A5 are inconsistent
                            on every frame: the empty property is an essence of
                            everything. No frame condition is needed.
    * `scott_necessary_existence`  With Scott's essence, □∃x G(x) on symmetric
                            (KB) frames. Full S5 is not needed.
    * `scott_modal_collapse`  On KB frames, Scott's axioms entail Q → □Q for
                            every proposition Q.
    * `scott_consistent`    Scott's axioms have a model (on an S5 frame).
-/

namespace OntologicalArguments.GodelScott

open OntologicalArguments

variable {W D : Type}

/-- Negation of a property. -/
def neg (φ : D → W → Prop) : D → W → Prop := fun x w => ¬ φ x w

def AxA1 (P : (D → W → Prop) → W → Prop) : Prop :=
  ∀ φ w, P (neg φ) w ↔ ¬ P φ w

def AxA2 (R : W → W → Prop) (P : (D → W → Prop) → W → Prop) : Prop :=
  ∀ φ ψ w, P φ w → Box R (fun u => ∀ x, φ x u → ψ x u) w → P ψ w

/-- God-like: having every positive property. -/
def God (P : (D → W → Prop) → W → Prop) : D → W → Prop :=
  fun x w => ∀ φ, P φ w → φ x w

def AxA3 (P : (D → W → Prop) → W → Prop) : Prop :=
  ∀ w, P (God P) w

def AxA4 (R : W → W → Prop) (P : (D → W → Prop) → W → Prop) : Prop :=
  ∀ φ w, P φ w → Box R (P φ) w

/-- Gödel's original essence: no requirement that x has φ. -/
def EssGodel (R : W → W → Prop) (φ : D → W → Prop) (x : D) : W → Prop :=
  fun w => ∀ ψ : D → W → Prop, ψ x w → Box R (fun u => ∀ y, φ y u → ψ y u) w

/-- Scott's essence: adds the conjunct φ x. -/
def EssScott (R : W → W → Prop) (φ : D → W → Prop) (x : D) : W → Prop :=
  fun w => φ x w ∧ EssGodel R φ x w

/-- Necessary existence, relative to a notion of essence. -/
def NE (R : W → W → Prop) (ess : (D → W → Prop) → D → W → Prop) : D → W → Prop :=
  fun x w => ∀ φ : D → W → Prop, ess φ x w → Box R (fun u => ∃ y, φ y u) w

def AxA5 (R : W → W → Prop) (P : (D → W → Prop) → W → Prop)
    (ess : (D → W → Prop) → D → W → Prop) : Prop :=
  ∀ w, P (NE R ess) w

variable {R : W → W → Prop} {P : (D → W → Prop) → W → Prop}

/-- T1: positive properties are possibly exemplified. Uses A1 and A2 only. -/
theorem possibly_exemplified (h1 : AxA1 P) (h2 : AxA2 R P)
    (φ : D → W → Prop) (w : W) (hP : P φ w) :
    Dia R (fun u => ∃ x, φ x u) w :=
  Classical.byContradiction fun hno =>
    have hbox : Box R (fun u => ∀ x, φ x u → neg φ x u) w :=
      fun v hv x hφ => (hno ⟨v, hv, x, hφ⟩).elim
    (h1 φ w).mp (h2 φ (neg φ) w hP hbox) hP

/-! ## Gödel's original axioms are inconsistent -/

/-- The empty property is a Gödel-essence of every individual. -/
theorem empty_is_godel_essence (x : D) (w : W) :
    EssGodel R (fun (_ : D) (_ : W) => False) x w :=
  fun _ _ _ _ _ hf => hf.elim

/-- On any frame with at least one world, A1, A2, A3 and A5 (with Gödel's
    essence) cannot all hold. A4 is not needed. -/
theorem godel_inconsistent (h1 : AxA1 P) (h2 : AxA2 R P) (h3 : AxA3 P)
    (h5 : AxA5 R P (EssGodel R)) (w₀ : W) : False := by
  obtain ⟨v, _, x, hGx⟩ := possibly_exemplified h1 h2 (God P) w₀ (h3 w₀)
  have hNE : NE R (EssGodel R) x v := hGx _ (h5 v)
  have hbox := hNE _ (empty_is_godel_essence x v)
  obtain ⟨u, hu, _⟩ := possibly_exemplified h1 h2 (God P) v (h3 v)
  obtain ⟨_, hf⟩ := hbox u hu
  exact hf

/-! ## Scott's variant -/

/-- Being God-like is the essence of any God-like individual. Uses A1 and A4. -/
theorem god_is_essence (h1 : AxA1 P) (h4 : AxA4 R P) (x : D) (w : W)
    (hG : God P x w) : EssScott R (God P) x w := by
  refine ⟨hG, ?_⟩
  intro ψ hψ u hu y hGy
  have hPψ : P ψ w := Classical.byContradiction fun hn =>
    hG (neg ψ) ((h1 ψ w).mpr hn) hψ
  exact hGy ψ (h4 ψ w hPψ u hu)

/-- If a God-like being exists, one exists necessarily. No frame condition. -/
theorem exists_to_necessary (h1 : AxA1 P) (h4 : AxA4 R P)
    (h5 : AxA5 R P (EssScott R)) (w : W) (hex : ∃ x, God P x w) :
    Box R (fun u => ∃ y, God P y u) w := by
  obtain ⟨x, hx⟩ := hex
  exact hx _ (h5 w) (God P) (god_is_essence h1 h4 x w hx)

/-- A God-like being exists, on symmetric (KB) frames. -/
theorem scott_exists (hB : IsB R) (h1 : AxA1 P) (h2 : AxA2 R P) (h3 : AxA3 P)
    (h4 : AxA4 R P) (h5 : AxA5 R P (EssScott R)) (w : W) :
    ∃ x, God P x w := by
  obtain ⟨v, hv, hex⟩ := possibly_exemplified h1 h2 (God P) w (h3 w)
  exact exists_to_necessary h1 h4 h5 v hex w (hB w v hv)

/-- □∃x G(x), on symmetric (KB) frames. -/
theorem scott_necessary_existence (hB : IsB R) (h1 : AxA1 P) (h2 : AxA2 R P)
    (h3 : AxA3 P) (h4 : AxA4 R P) (h5 : AxA5 R P (EssScott R)) (w : W) :
    Box R (fun u => ∃ y, God P y u) w :=
  exists_to_necessary h1 h4 h5 w (scott_exists hB h1 h2 h3 h4 h5 w)

/-- The S5 version, as a corollary. -/
theorem scott_necessary_existence_S5 (hS5 : IsS5 R) (h1 : AxA1 P) (h2 : AxA2 R P)
    (h3 : AxA3 P) (h4 : AxA4 R P) (h5 : AxA5 R P (EssScott R)) (w : W) :
    Box R (fun u => ∃ y, God P y u) w :=
  scott_necessary_existence hS5.isB h1 h2 h3 h4 h5 w

/-- Modal collapse: on KB frames, every truth is necessary. -/
theorem scott_modal_collapse (hB : IsB R) (h1 : AxA1 P) (h2 : AxA2 R P)
    (h3 : AxA3 P) (h4 : AxA4 R P) (h5 : AxA5 R P (EssScott R))
    (Q : W → Prop) (w : W) (hQ : Q w) : Box R Q w := by
  obtain ⟨g, hg⟩ := scott_exists hB h1 h2 h3 h4 h5 w
  have hE := (god_is_essence h1 h4 g w hg).2
  unfold EssGodel at hE
  have hess := hE (fun _ u => Q u) hQ
  intro u hu
  obtain ⟨y, hy⟩ := scott_necessary_existence hB h1 h2 h3 h4 h5 w u hu
  exact hess u hu y hy

/-! ## Scott's axioms are consistent -/

def oneR : Unit → Unit → Prop := fun _ _ => True
def oneP : (Unit → Unit → Prop) → Unit → Prop := fun φ w => φ () w

theorem scott_consistent :
    IsS5 oneR ∧ AxA1 oneP ∧ AxA2 oneR oneP ∧ AxA3 oneP ∧ AxA4 oneR oneP ∧
    AxA5 oneR oneP (EssScott oneR) := by
  refine ⟨⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
    fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro φ ψ w hP hbox
    exact hbox w trivial () hP
  · intro w φ hφ
    exact hφ
  · intro φ w hP u _
    cases w; cases u; exact hP
  · intro w φ hess u _
    cases w; cases u
    exact ⟨(), hess.1⟩

end OntologicalArguments.GodelScott
