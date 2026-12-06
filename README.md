# Weakened Gödelian Ontological Argument in Lean

Machine-checked derivation accompanying the paper. Plain Lean 4 (v4.36.0), no Mathlib. Build with `lake build`.

| Claim in the paper | Lean |
|---|---|
| (C1) P(φ) → ◊∃xφ(x) | `WeakenedOA.C1` |
| (C2) ◊∃xAP(x) | `WeakenedOA.C2` |
| (C3) ◊☐∃xAP(x) | `WeakenedOA.C3` |
| (T1) ☐∃xAP(x), assuming symmetry (system B) | `WeakenedOA.T1` |
| The axioms are consistent | `WeakenedOA.consistent` |
| Modal collapse does not follow | `WeakenedOA.no_modal_collapse` |

The Lean definitions `A1` and `A2` are the paper's (A1*) and (A2*); `A3` is (A3) and `AP` is (Def).

Files: `OntologicalArguments/Modal.lean` defines ☐ and ◊; `OntologicalArguments/WeakenedOA.lean` contains the axioms, the definition and the results above.
