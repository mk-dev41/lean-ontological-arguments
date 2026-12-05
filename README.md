# Ontological Arguments in Lean

![Lean build](../../actions/workflows/lean.yml/badge.svg)

Machine-checked formalizations of various ontological arguments. All checks built on one shared 'modal base', so their dependencies can be compared easily.

Plain Lean 4 (v4.36.0), no Mathlib. Build with:

```
lake build
```

## Approach

A shallow semantic embedding of modal logic (as in Benzmüller's Isabelle work):
- A proposition is denoted as a predicate on worlds
- Modal operators like □ / ◇ quantify over accessible worlds.
- No modal system is built in. Each system is a hypothesis about the accessibility
relation `R` (reflexive, symmetric, transitive, euclidean), so every theorem states
exactly which frame conditions its proof needs. 

## Files

| File | Contents |
|---|---|
| `OntologicalArguments/Modal.lean` | Shared base: □, ◇, validity, frame conditions, K / B / S4 / S5 |
| `OntologicalArguments/MOA.lean` | Plantinga's modal ontological argument and the reverse argument |
| `OntologicalArguments/GodelScott.lean` | Gödel's original axioms and Scott's variant |
| `OntologicalArguments/WeakenedOA.lean` | A weakened Gödelian argument (A1–A3, Def 1, C1–C3, T1) |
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

There is an observation the MOA file makes precise: the MOA and RMOA are not 
'formally symmetric'. The reverse argument is valid in plain K, while the MOA presupposes
symmetry (B). This observation was made originally in 'Symmetry Lost: A Modal Ontological 
Argument for Atheism?' authored by Peter Fritz, Tien-Chun Lo & Joseph C. Schmid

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
