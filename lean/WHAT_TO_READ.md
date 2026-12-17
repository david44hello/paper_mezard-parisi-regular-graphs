# What to Read (`RegularMezardParisi`)

This guide summarizes what the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) library proves unconditionally, what each conditional reduction takes as an explicit `structure` hypothesis, where proofs strengthen or refine the printed argument, and how the release was checked.

## 1. Unconditional Pure-Mathlib Theorems (`22` Proved Declarations, Zero External Hypotheses)

All `22` declarations below are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero external or bridge hypotheses:

### A. Fourteen Core Engines in `Paper/Statements.lean` (All `14` Compared in `comparator/Challenge.lean`)

1. `lem_2_1_structure_preserving_regularization` (Lemma 2.1): Structure-preserving bounded regularization `regTheta` and `regField` for the Panchenko–Talagrand Ising class and truncation `min β M` for antiferromagnetic `q`-Potts, strict anti-monotonicity of `regLogMap`, uniform `3 · B(θ)` domination, and `L¹` dominated convergence.
2. `lem_2_2_single_step_pairing_and_lipschitz` (Lemma 2.2): Exact cardinality `Nat.descFactorial (totalDeg d) (p * E + S)` of `PartialMatching p d E S`, unmatched half-edge count identity, single-factor log-partition shift bound, and two-coordinate Lipschitz control.
3. `lem_2_3_replica_convexity_and_tv_bound` (Lemma 2.3): Without-replacement distinctness bound `1 - p(p - 1)/(2R) ≤ (R)_p / R^p`, exact replica convexity `X^p - p X Y^{p-1} + (p - 1) Y^p ≥ 0` (all real `X, Y` for even `p`, all nonnegative `X, Y` for every `p ≥ 2`), and the `log(1 + z)` power series yielding `Δ_step ≤ 0`.
4. `thm_2_4_brw_stopping_and_upper_bound` (Theorem 2.4 core): Zero-mean biased-random-walk increment Hoeffding MGF bound `exp(λ² p² / 8)`, finite-space Doob exponential maximal inequality `2 exp(-L² / (2 p² T))` on `Fin T → Bool`, and finite-size stopped-telescoping upper bound.
5. `lem_3_1_cavity_operation2_and_maximal_coupling` (Lemma 3.1): Exact Operation 2 fiber cardinality `(E_ret)_{pd} · p^{pd} · (dN)!`, positivity of `IsCavityGoodEvent`, exact union bound for `ℙ(E₀^c)`, and the measure-theoretic maximal-placement coupling integral bound.
6. `lem_3_1_concrete_cavity_conditioning` (Lemma 3.1 concrete): Finite-permutation maximal-placement coupling directly on `IsCavityGoodEvent` proving the `2pd` total slot edit bound and `pd` cavity slot edit bound.
7. `lem_3_2_and_3_3_increment_and_dyadic_selection` (Lemmas 3.2–3.3): Uniform cavity perturbation bounds `1/2 < ψ < 3/2`, `log 2` and `log 3` shifts, dyadic fixed-`m'` low-increment selection across every admissible residue class, and macroscopic scaling relations.
8. `lem_4_1_permutation_doob_martingale_variance` (Lemma 4.1): Harmonic double-sum reversal `≤ (1 + log n) ∑ w²`, quadratic Doob-martingale variance bound, `o(N)` slot-load decay, and `O(N^{-1/8})` score-concentration decay.
9. `lem_4_1_concrete_permutation_variance` (Lemma 4.1 concrete): Weighted finite-permutation variance directly on `Equiv.Perm A`, yielding `8 B² |A| + 2 L² ∑ w_i²` by revealing the heaviest remaining slot first (eliminating the `log(dN)` harmonic factor).
10. `prop_4_2_finite_alphabet_polarization_and_comparison` (Proposition 4.2 Steps 1 & 4): Finite-alphabet rational polarization weights `polWeight`, exact multilinear extraction over `ε : Fin k → Bool`, `cosh`/`tanh` rescaling, telescoping product TV bound, and geometric logarithmic series cutoff.
11. `lem_5_1_and_thm_5_2_w1_stability_and_rational_approx` (Lemma 5.1, Theorem 5.2, Corollary 5.3 core): Intermediate degree-vector construction `d*`, exact `2 B · W₁` Lipschitz stability of `mpFunctional`, `W₁` density of finitely supported rational degree laws, and centering shift cancellation.
12. `lem_6_1_subgaussian_concentration_and_contiguity` (Lemma 6.1, Proposition 6.2(c)): Three-block bounded-difference exponent `(4 + 10 p d̄) B²`, Cauchy–Schwarz contiguity transfer on general probability spaces, and automatic simplicity `IsSimpleConfig` whenever `∀ i, d i ≤ 1`.
13. `lem_7_1_zero_temp_and_penalized_is_identity` (Lemma 7.1, Theorem 1.2 core): Zero-temperature variational squeeze, exact Shannon-entropy derivative and antitone monotonicity of `zeroTempFreeEnergy`, exact penalized independent-set identity `max H_IS = α(G)` on every `SimpleHypergraph N p` (`p ≥ 1`), Panchenko–Talagrand / Potts / spin-glass interaction memberships, and Lelarge–Oulamara interior rescaling invariance.
14. `prop_A1_concetti_factorization_and_sup_cdf_approx` (Proposition A.1 core): Exact spin-sum factorizations of Concetti's two-vertex and `d`-edge functions `concettiPsiV` and `concettiPsiE`, factor-of-2 normalization `ψ_J^{(v)} - ψ_J^{(e)} = 2 log 2` at `β = 0`, and strict step-function CDF approximants `supCdfApprox G n` with uniform sup-norm error `≤ 2 / (n + 2)`.

### B. Eight Additional Concrete Configuration-Model & Ground-State Library Theorems (`Proofs/`)

- `Proofs/ConfigVariance.lean`: `config_switch` (single-slot swap shift `≤ 4B` on `configPartitionFn`), `config_variance` (exact configuration variance `≤ 4 B² M p` about `cmAvgLogZ`), and `config_simple_deviation` (`simpleProb` times squared mean absolute deviation on `IsSimpleConfig` `≤ 4 B² M p`).
- `Proofs/ConfigConcentration.lean`: `permutation_mgf` (exact sub-Gaussian MGF bound on `Equiv.Perm A` under weighted transposition costs) and `config_concentration` (two-sided sub-Gaussian tail probability `≤ 2 exp(-u² / (8 B² M p))` directly on `configPartitionFn`).
- `Proofs/ConcreteCMW1.lean`: `lem_5_1_concrete_cm_equal_deg_coupling` (exact Stage 2 common-half-edge coupling bound `≤ B ∑ |d₁ i - d₂ i|` directly on `cmAvgLogZ`) and `lem_5_1_concrete_cm_p_deletion_step` (exact Stage 1 `Perm (HalfEdge d')`-equivariant single `p`-half-edge deletion bound `≤ (2p - 1) B` directly on `cmAvgLogZ`).
- `Proofs/GroundStateLimit.lean`: `ground_state_limit` (complete measure-theoretic zero-temperature limit on arbitrary size-dependent probability spaces `(Ω n, μ n)` and finite-alphabet Hamiltonians `H n ω`: from `L¹` convergence of `zeroTempFreeEnergy` at each `β > 0`, proves boundedness below and antitonicity of the limit `φ`, integrability of `maxEnergy / N`, and convergence of `maxEnergy / N` in `L¹`, expectation, and probability to `sInf (φ '' Set.Ioi 0)`).

## 2. Explicit External Cited Inputs & Honest Scope Boundary

Zero custom axioms appear anywhere in the library. Three cited external theorems enter strictly as explicit named `structure` hypotheses in `Defs/Interfaces.lean` Section 1:

1. `SimplicityPositivityInput` – Janson (2009), Theorem 1.1 & Corollary 1.5 (`p = 2`); Blinovsky–Greenhill (2016), Theorem 1.1 & Corollary 1.2 (`p ≥ 3`): `liminf ℙ(S_N) > 0`.
2. `AL26BisectionParityInput` – Aronow–Lopatto (2026), Theorem 1.1: `N⁻¹ (𝔼 MaxCut - 𝔼 MaxBis) → 0` along even `N > d`.
3. `ConcettiSupCDFContinuityInput` – Concetti (2025), Theorem 1.6(3): continuity of `pNorm m G` under uniform CDF convergence on `[0, 1]`.

Three unformalized paper-internal bridges (where full infinite-volume measure-theoretic Brownian BSDEs, Ruelle probability cascades, or finite-depth cavity tree-calculus decorrelation are not rebuilt from scratch in Mathlib) are cleanly separated in `Defs/Interfaces.lean` Section 2: `PaperItoStepBridge`, `PaperRegularizedPressureBridge`, and `PaperZeroTempBridge`. Simultaneous non-vacuity of all six structures is witnessed unconditionally by `nv_all_interfaces`.

- `prop_A1_concetti_bsde_equality` (compared in `comparator/Challenge.lean`) derives exact BSDE infimum equality from our proved `supCdfApprox` uniform approximation together with `ConcettiSupCDFContinuityInput` and `PaperItoStepBridge`.
- `prop_6_2_simple_hypergraph_transfer` and `thm_1_2_zero_temperature_reduction` (supporting library reductions, outside `comparator.json`) derive full expectation, `L¹`, and in-probability transfer from `SimplicityPositivityInput` / `AL26BisectionParityInput` and their respective paper bridges.

## 3. Route Refinements

- **Stronger finite-permutation variance bound (`lem_4_1_concrete_permutation_variance`, `config_variance`, `config_concentration`):** In addition to formalizing the paper's harmonic double-sum reversal `≤ (1 + log n) ∑ w²` (`lem_4_1_permutation_doob_martingale_variance`), the library proves the sharper log-free variance bound `8 B² |A| + 2 L² ∑ w_i²` and sub-Gaussian MGF bound directly on `Equiv.Perm A` by exposing the slot with largest remaining cost first.
- **Concrete zero-temperature limit (`ground_state_limit`):** Replaces the abstract `PaperZeroTempBridge` with a direct proof on arbitrary probability spaces and finite-alphabet Hamiltonians using `lem_7_1_zero_temp_and_penalized_is_identity`.

## 4. Verification Summary

Checked on Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `v4.35.0`:

- **Clean build from empty & axiom audit:** `lake build RegularMezardParisi` completed (`3,302` jobs, exit `0`, clean working tree), and `lake env lean PrintAxioms.lean` confirmed all `26` declarations depend only on subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorry`).
- **Independent kernel replay:** On the full all-module declaration export (`48,592` records across all `23` library modules, SHA-256 `a410dcce8eb409820ebe1050e90747f626ca58dcd2b7e9e1abed649e027ad3bb`), all seven checker runs passed:
  1. `leanchecker --from-export` (default mode): PASS
  2. `leanchecker-paranoid --from-export` (paranoid mode): PASS
  3. `lean4lean --import`: PASS (`48,589` declarations checked)
  4. `nanoda` (bundled): PASS (`50,566` declarations checked)
  5. `nanoda 0.4.32` (standalone): PASS (`50,566` declarations checked)
  6. `con-leche --verified`: PASS (`48,592` declarations accepted)
  7. `con-ron --verified`: PASS (`48,592` declarations accepted)
- **Statement comparison (`lake comparator`):** All three comparison runs on the `15` targets in `comparator/Challenge.lean` returned `Your solution is okay!`:
  1. Standard (`lake --no-cache comparator --config=comparator.json`): PASS
  2. Paranoid with bundled checkers (`--paranoid`): PASS
  3. Paranoid with standalone `nanoda 0.4.32` (`enable_nanoda: false`, `external_kernels.nanoda` pointing to `nanoda 0.4.32`): PASS

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
