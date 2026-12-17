# Lean 4 Formalization (`RegularMezardParisi`)

This directory contains the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization accompanying the paper *Mézard–Parisi's (2001) Spin-Glass Formula Holds and Gives Exact Max-Cut on Random Regular Graphs*.

The library proves `26` exported declarations (`0` `sorry`, `0` custom axioms; every declaration depends only on Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`):
- `14` unconditional pure-Mathlib core engines covering structure-preserving bounded regularization (Lemma 2.1), partial-matching counting and Lipschitz control (Lemma 2.2), replica convexity and without-replacement TV bounds (Lemma 2.3), biased-random-walk Hoeffding/Doob maximal bounds (Theorem 2.4), cavity Operation 2 fiber counts, union bounds, and concrete finite-permutation maximal-placement coupling (Lemma 3.1), perturbation bounds and dyadic low-increment selection (Lemmas 3.2–3.3), permutation Doob-martingale variance and log-free finite-permutation variance (Lemma 4.1), finite-alphabet rational polarization and independent-message comparison (Proposition 4.2), Wasserstein-1 stability and rational degree-law density (Lemma 5.1, Theorem 5.2, Corollary 5.3), sub-Gaussian concentration exponents, Cauchy–Schwarz contiguity transfer, and degree-1 simplicity (Lemma 6.1, Proposition 6.2), zero-temperature variational squeeze, Shannon-entropy monotonicity, and the exact penalized independent-set identity (Lemma 7.1, Theorem 1.2), and Concetti's spin-sum factorizations and uniform supremum-CDF step approximants (Proposition A.1);
- `8` additional unconditional concrete configuration-model and zero-temperature limit theorems (`config_switch`, `config_variance`, `config_simple_deviation`, `permutation_mgf`, `config_concentration`, `lem_5_1_concrete_cm_equal_deg_coupling`, `lem_5_1_concrete_cm_p_deletion_step`, and `ground_state_limit`);
- `1` conditional BSDE equality reduction (`prop_A1_concetti_bsde_equality`, taking Concetti (2025) Theorem 1.6(3) and the unformalized Appendix A step-measure bridge as explicit `structure` hypotheses), plus `3` supporting library declarations (`nv_all_interfaces`, `prop_6_2_simple_hypergraph_transfer`, `thm_1_2_zero_temperature_reduction`).

See `WHAT_TO_READ.md` for the full scope breakdown, exact sources of all cited external hypotheses, and verification details.

## How to verify

Install `elan` (which reads `lean-toolchain` for Lean `v4.35.0`), then run from inside `lean/`:

```sh
lake build RegularMezardParisi && lake env lean PrintAxioms.lean
```

A successful run completes with `Build completed successfully`, followed by `#check` types and `#print axioms` lines for all `26` declarations listing only subsets of `[propext, Classical.choice, Quot.sound]`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
