# Axiom Audit (`RegularMezardParisi`)

Generated directly from `lake env lean PrintAxioms.lean` on Lean `v4.35.0` / Mathlib `v4.35.0`.

- **Total audited declarations:** `26` (`15` compared in `comparator/Challenge.lean`, `3` supporting declarations in `Paper/Statements.lean`, `8` concrete configuration-model and ground-state library theorems in `Proofs/`).
- **Custom axioms:** `0` (`26/26` declarations depend only on subsets of `[propext, Classical.choice, Quot.sound]`).
- **Open proofs (`sorry`):** `0`.

| Declaration | Paper Ref | Category | Comparator | Claim Status | Lean Axioms |
|---|---|---|---|---|---|
| `lem_2_1_structure_preserving_regularization` | Lemma 2.1 | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_2_2_single_step_pairing_and_lipschitz` | Lemma 2.2 | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_2_3_replica_convexity_and_tv_bound` | Lemma 2.3 | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `thm_2_4_brw_stopping_and_upper_bound` | Theorem 2.4 (core) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_3_1_cavity_operation2_and_maximal_coupling` | Lemma 3.1 | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_3_1_concrete_cavity_conditioning` | Lemma 3.1 (concrete) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_3_2_and_3_3_increment_and_dyadic_selection` | Lemmas 3.2–3.3 | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_4_1_permutation_doob_martingale_variance` | Lemma 4.1 | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_4_1_concrete_permutation_variance` | Lemma 4.1 (concrete) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `prop_4_2_finite_alphabet_polarization_and_comparison` | Proposition 4.2 (Steps 1, 4) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_5_1_and_thm_5_2_w1_stability_and_rational_approx` | Lemma 5.1, Theorem 5.2, Corollary 5.3 (core) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_6_1_subgaussian_concentration_and_contiguity` | Lemma 6.1, Proposition 6.2(c) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_7_1_zero_temp_and_penalized_is_identity` | Lemma 7.1, Theorem 1.2 (core) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `prop_A1_concetti_factorization_and_sup_cdf_approx` | Proposition A.1 (core) | UNCONDITIONAL-CORE | yes | PROVED | `propext, Classical.choice, Quot.sound` |
| `prop_A1_concetti_bsde_equality` | Proposition A.1 | CONDITIONAL-REDUCTION | yes | PROVED GIVEN Concetti (2025) Thm 1.6(3) and PaperItoStepBridge | `propext, Classical.choice, Quot.sound` |
| `nv_all_interfaces` | Consistency Witness | SUPPORTING-WITNESS | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `prop_6_2_simple_hypergraph_transfer` | Proposition 6.2 | SUPPORTING-REDUCTION | no | PROVED GIVEN Janson (2009) / Blinovsky–Greenhill (2016) and PaperRegularizedPressureBridge | `propext, Classical.choice, Quot.sound` |
| `thm_1_2_zero_temperature_reduction` | Theorem 1.2 | SUPPORTING-REDUCTION | no | PROVED GIVEN Aronow–Lopatto (2026) Thm 1.1 and PaperZeroTempBridge | `propext, Classical.choice, Quot.sound` |
| `config_switch` | Lemma 6.1 (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `config_variance` | Lemma 6.1 (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `config_simple_deviation` | Lemma 6.1(ii) (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_5_1_concrete_cm_equal_deg_coupling` | Lemma 5.1(i) Stage 2 (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `lem_5_1_concrete_cm_p_deletion_step` | Lemma 5.1(i) Stage 1 (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `permutation_mgf` | Lemma 6.1 (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `config_concentration` | Lemma 6.1(i) (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |
| `ground_state_limit` | Theorem 1.2 / Section 7 (concrete) | UNCONDITIONAL-LIBRARY | no | PROVED | `propext, Classical.choice, Quot.sound` |

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
