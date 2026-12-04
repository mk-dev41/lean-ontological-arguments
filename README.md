# Ontological Arguments in Lean

![Lean build](../../actions/workflows/lean.yml/badge.svg)

Machine-checked formalizations of ontological arguments, all built on one shared
modal base, so their dependencies can be compared directly.

Plain Lean 4 (v4.36.0), no Mathlib. Build with:

```
lake build
```

## Approach

A shallow semantic embedding of modal logic (as in Benzmüller's Isabelle work):
a proposition is a predicate on worlds, and □ / ◇ quantify over accessible worlds.
No modal system is built in. Each system is a hypothesis about the accessibility
relation `R` (reflexive, symmetric, transitive, Euclidean), so every theorem states
exactly which frame conditions its proof needs. Countermodels are small finite
models checked by Lean.

## Files

| File | Contents |
|---|---|
| `OntologicalArguments/Modal.lean` | Shared base: □, ◇, validity, frame conditions, K / B / S4 / S5 |
| `OntologicalArguments/MOA.lean` | Plantinga's modal ontological argument and the reverse argument |
| `OntologicalArguments/GodelScott.lean` | Gödel's original axioms and Scott's variant |
| `OntologicalArguments/WeakenedOA.lean` | The weakened Gödelian argument (A1–A3, Def 1, C1–C3, T1) |
| `OntologicalArguments/WeakenedCollapse.lean` | What blocks modal collapse in the weakened argument |
| `OntologicalArguments/Axioms.lean` | `#print axioms` audit of the main results |

## Results

| Result | Frame condition | Status |
|---|---|---|
| MOA: ◇G ⊢ □G (given G → □G valid) | Symmetric (KB) | Proved (`moa`, `moa_box`) |
| RMOA: ◇¬G ⊢ ¬G (given G → □G valid) | None (K) | Proved (`rmoa`) |
| ◇G and ◇¬G are jointly inconsistent | Symmetric (KB) | Proved (`possibility_premises_incompatible`) |
| MOA in S4 | Reflexive + transitive | **Invalid**: 2-world countermodel (`moa_fails_in_S4`) |
| ◇G and ◇¬G together in S4 | Reflexive + transitive | Satisfiable (`both_possible_in_S4`) |
| Gödel's original axioms (A1, A2, A3, A5) | None (K) | **Inconsistent**: the empty property is an essence of everything (`GodelScott.godel_inconsistent`) |
| Scott: □∃x G(x) | Symmetric (KB) | Proved; full S5 not needed (`GodelScott.scott_necessary_existence`) |
| Scott: modal collapse (Q → □Q for every Q) | Symmetric (KB) | Proved (`GodelScott.scott_modal_collapse`) |
| Scott's axioms consistent | S5 | Model given (`GodelScott.scott_consistent`) |
| Weakened OA: □∃x AP(x) | Symmetric (KB) | Proved (`WeakenedOA.T1`) |
| Weakened OA axioms consistent | Symmetric | Model given (`WeakenedOA.consistent`) |
| Weakened OA in S4 | Reflexive + transitive | **Invalid**: countermodel (`WeakenedOA.s4_not_T1`) |
| Weakened OA forces modal collapse | — | **No**: countermodel (`WeakenedOA.no_modal_collapse`) |
| Weakened OA, non-trivial positivity (φ positive iff g has φ necessarily) | Symmetric (S5 frame) | Axioms hold, **no collapse** (`WeakenedOA.g_axioms`, `WeakenedOA.g_no_collapse`) |
| That model satisfies Gödel's completeness axiom | — | **No** (`WeakenedOA.g_not_complete`) |
| Weakened OA + completeness forces modal collapse | Reflexive + symmetric | Proved (`WeakenedOA.collapse_of_complete`) |
| Same, on symmetric frames without reflexivity | Symmetric, irreflexive | **No collapse**: 2-world countermodel, so reflexivity is required (`WeakenedOA.collapse_needs_reflexivity`) |
| Weakened OA + completeness consistent | Reflexive + symmetric | Model given (`WeakenedOA.complete_consistent`) |
| C1 with a free variable | — | **Does not follow** (`WeakenedOA.C1_literal_fails`) |

An observation the MOA file makes precise: the MOA and RMOA are not formally
symmetric. The reverse argument is valid in plain K, while the MOA needs
symmetry (B). Given B, the two possibility premises exclude each other, and the
dispute reduces to which one is better supported.

The weakened argument avoids the collapse that Scott's variant suffers, and the
library pins down why. Its axioms have a non-trivial model without collapse, in
which a positive property can fail of some individuals and hold of others only
contingently. That model violates Gödel's completeness axiom (φ or ¬φ is
positive), and adding completeness forces collapse on reflexive symmetric
frames. So the missing completeness axiom is what blocks collapse. Unlike
Scott's variant, symmetry alone is not enough here: on a symmetric frame where
no world sees itself, the axioms plus completeness hold without collapse.

## Axiom audit

All results are free of `sorry`. Every MOA result and every model or
countermodel is axiom-free (constructive). `WeakenedOA.T1` and the Gödel/Scott
theorems use classical logic (`Classical.choice`, `propext`, `Quot.sound`),
which enters through proofs by contradiction.

## Roadmap

- [x] Shared modal base
- [x] MOA, RMOA, S4 countermodel
- [x] Weakened Gödelian argument on the shared base
- [x] Gödel's original axioms and their inconsistency
- [x] Scott's variant and modal collapse
- [ ] Anderson's and Hájek's emendations
