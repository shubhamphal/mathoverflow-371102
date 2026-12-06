# mathoverflow-371102

Lean 4 and Mathlib formalization resolving [MathOverflow question 371102](https://mathoverflow.net/questions/371102) (*Difficulty of homeomorphism of effective Cantor dynamics*, posed by Ville Salo on September 7, 2020) in the affirmative: the topological conjugacy problem for effective self-homeomorphisms of the Cantor space `{0, 1}^Nat` is lightface `Sigma^1_1`-complete.

## Summary

Effective transformations of `X = (Nat -> Bool)` (with the product topology) are indexed by a primitive recursive Godel bijection between `Nat` and Kleene partial recursive bit-oracle codes `OracleCode`, operating as sequential one-way stream transducers emitting in `{0, 1}^* union X`. Whenever a code emits an infinite binary stream on every `x in X` and defines a bijection on `X`, continuity of the map and its inverse is automatic (`DefinesCantorHomeo`). For a Cantor-paired code `p = (e_1, e_2)`, `EffectiveCantorIso p` asserts that `e_1` and `e_2` define topologically conjugate homeomorphisms of `X`.

- **Oracle model, automatic continuity, and direct-oracle invariance** (`decodeOracle_encodeOracle_bijection`, `mem_evalOracle_iff_evalOracleN`, `primrec_evalOracleN`, `exists_oracleCode_iff_recursiveIn`, `continuous_of_definesCantorMap`, `exists_definesCantorHomeo_iff_bijective`, `effectiveCantorIso_oneOneEquiv_direct`): explicit Godel bijection, primitive recursive bounded step evaluator, exact equivalence with `Nat.RecursiveIn`, automatic continuity and homeomorphism lifting, and `1`-equivalence between sequential stream conjugacy and direct Type-2 bit-oracle conjugacy `DirectEffectiveCantorIso`.
- **Hierarchy diagonalization, `Pi^0_2`-complete domain sets, and `Sigma^1_1` upper bound** (`hierarchy_separation_of_isSigma11Complete`, `effectiveCantorHomeo_pi02_complete`, `isSigma11_effectiveCantorIso_and_flip`): universal separation of `Sigma^1_1`-complete sets from `Pi^1_1`, `Delta^1_1`, and `IsArithmetical`, `Pi^0_2`-completeness (and `Pi^0_2`-`1`-hardness) of `EffectiveCantorTotal`, `EffectiveCantorInjective`, `EffectiveCantorSurjective`, and `EffectiveCantorHomeo`, and the lightface `Sigma^1_1` upper bound for `EffectiveCantorIso` and `EffectiveCantorFlipIso`.
- **Unary-block heteroclinic Cantor homeomorphisms** (`treeHomeoMap_lookahead_five`, `treeHomeoMap_left_inv`, `treeHomeoMap_right_inv`, `continuous_treeHomeoMap`, `continuous_treeHomeoInvMap`, `not_treeHomeo_lookahead_four`, `treeHomeo_asymptotically_fixed`, `treeHomeo_linear_orbit_complexity`, `treeHomeo_heteroclinic_iff`, `treeHomeo_conjugate_iff_rootedTreesIso`, `treeHomeo_not_conjugate_symm`): for each `S : List Nat -> Bool`, an asymptotically fixed, topologically non-reversible, zero-entropy self-homeomorphism `treeHomeo S` with sharp uniform lookahead `5`, linear orbit complexity bound `2^r + 2^(2r + 1) * (2r + N)`, and exact conjugacy invariant given by rooted-tree isomorphism of the even-child tree of `S`.
- **Lightface `Sigma^1_1`-completeness and `Sigma^0_3`-complete computable conjugacy** (`kleene_brouwer_illFounded_iff`, `kbUnfold_iso_iff_hasInfiniteBranch`, `uniform_oracleCode_for_treeHomeo`, `effectiveCantorIso_sigma11_oneOne_hard`, `effectiveCantorIso_sigma11_complete`, `effectiveCantorFlipIso_sigma11_complete`, `effectiveCantorIso_not_pi11_delta11_arithmetical`, `effectiveCantorComputableIso_sigma03_complete`, `exists_conjugate_not_computably_conjugate`): replicated Kleene-Brouwer graph unfolding and uniform primitive recursive Godel compilation yielding simultaneous injective primitive recursive `Sigma^1_1`-`1`-hardness and `Sigma^1_1`-completeness of `EffectiveCantorIso` and `EffectiveCantorFlipIso`, separation from `Pi^1_1`, `Delta^1_1`, and all arithmetical classes, and sharp `Sigma^0_3`-completeness and strict containment of `EffectiveCantorComputableIso`.

All 30 exported theorems in `Mathoverflow371102.lean` contain no `sorry`, `decide`, `native_decide`, or custom axioms and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Mathoverflow371102.lean` -- self-contained Lean 4 development (56 definitions, 30 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution interface for [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_371102.tex`, `paper/mathoverflow_371102.pdf` -- companion AMS LaTeX paper (21 pages).
- `formalization.yaml` -- [Palomar Registry](https://submit.palomar-registry.org/) `v0.4` metadata.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Mathoverflow371102.lean Challenge.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the Apache License 2.0 (`LICENSE`).
