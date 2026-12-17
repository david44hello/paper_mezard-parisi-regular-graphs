-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import RegularMezardParisi.Defs.Interfaces
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
import RegularMezardParisi.Proofs.Regularization
import RegularMezardParisi.Proofs.SingleStepConvexity
import RegularMezardParisi.Proofs.BRWUpperBound
import RegularMezardParisi.Proofs.CavityCoupling
import RegularMezardParisi.Proofs.Cavity
import RegularMezardParisi.Proofs.DyadicIncrement
import RegularMezardParisi.Proofs.PermutationVariance
import RegularMezardParisi.Proofs.Permutation
import RegularMezardParisi.Proofs.PolarizationComparison
import RegularMezardParisi.Proofs.W1Stability
import RegularMezardParisi.Proofs.SubGaussianContiguity
import RegularMezardParisi.Proofs.ZeroTempPenalizedIS
import RegularMezardParisi.Proofs.ConcettiCore
import RegularMezardParisi.Proofs.MainAssembly

/-!
# Frozen Statements for `RegularMezardParisi`

Single-writer statement file containing `18` declarations:
- `14` unconditional pure-Mathlib core engines covering every novel analytic, combinatorial,
  probabilistic, and variational engine of the paper (zero external hypotheses), all `14`
  compared in `comparator/Challenge.lean`;
- `1` substantive conditional reduction (`prop_A1_concetti_bsde_equality`, also compared in
  `comparator/Challenge.lean`) cleanly separating Concetti (2025) Theorem 1.6(3) from the
  unformalized Appendix A step-measure bridge;
- `3` supporting library declarations (`nv_all_interfaces`, `prop_6_2_simple_hypergraph_transfer`,
  `thm_1_2_zero_temperature_reduction`), kept in the library and excluded from
  `comparator/comparator.json`.
-/

public section

open Filter MeasureTheory Equiv Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

/-! ### Part 1: 14 Unconditional Pure-Mathlib Core Engines (Comparator Targets) -/

/-- Lemma 2.1: Structure-preserving bounded regularization for the Panchenko--Talagrand Ising
class and the antiferromagnetic `q`-Potts class, including strict monotonicity of `g_λ`,
pointwise `3 B(θ)` domination, and `L¹` convergence under dominated convergence. -/
theorem lem_2_1_structure_preserving_regularization :
    (∀ {p q : ℕ} (lam M : ℝ) (θ : (Fin p → Fin 2) → ℝ) (a b : ℝ)
      (f : Fin p → Fin 2 → ℝ) (h : Fin q → ℝ),
      0 < lam → lam < 1 → 0 ≤ M → IsIsingPTPointwise θ a b f →
      let u := isingProd b f
      0 < regFactor lam M θ u ∧
      (∀ s, |isingProd (lam * b) f s| < 1) ∧
      (∀ s, Real.exp (regTheta lam M θ u s) =
        regFactor lam M θ u * (1 + isingProd (lam * b) f s)) ∧
      (∀ n : ℕ, (-(lam * b)) ^ n = lam ^ n * (-b) ^ n) ∧
      amp (regTheta lam M θ u) ≤ M + Real.log ((1 + lam) / (1 - lam)) ∧
      fieldNorm (regField M h) ≤ M ∧
      StrictAntiOn (regLogMap lam) (Set.Ioo (-1 : ℝ) 1) ∧
      amp (fun s => regTheta lam M θ u s - θ s) ≤ 3 * amp θ ∧
      fieldNorm (fun c => regField M h c - h c) ≤ fieldNorm h) ∧
    (∀ {p q : ℕ} (M β : ℝ), 0 ≤ M → 0 ≤ β →
      0 ≤ min β M ∧ min β M ≤ M ∧
      amp (fun s : Fin p → Fin q => pottsTheta (min β M) s - pottsTheta β s) ≤ max 0 (β - M)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {p q : ℕ} (θ : Ω → (Fin p → Fin 2) → ℝ) (a b : Ω → ℝ)
      (f : Fin p → Ω → Fin 2 → ℝ) (h : Ω → Fin q → ℝ)
      (lamSeq MSeq : ℕ → ℝ),
      (∀ n, 0 < lamSeq n ∧ lamSeq n < 1) →
      Tendsto lamSeq atTop (𝓝 1) →
      (∀ n, 0 ≤ MSeq n) →
      Tendsto MSeq atTop atTop →
      (∀ ω, IsIsingPTPointwise (θ ω) (a ω) (b ω) (fun ℓ => f ℓ ω)) →
      (∀ n, AEStronglyMeasurable (fun ω =>
        amp (fun s => regTheta (lamSeq n) (MSeq n) (θ ω) (isingProd (b ω) (fun ℓ => f ℓ ω)) s - θ ω s)) μ) →
      (∀ n, AEStronglyMeasurable (fun ω =>
        fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c)) μ) →
      Integrable (fun ω => amp (θ ω)) μ →
      Integrable (fun ω => fieldNorm (h ω)) μ →
      Tendsto (fun n => ∫ ω, amp (fun s =>
        regTheta (lamSeq n) (MSeq n) (θ ω) (isingProd (b ω) (fun ℓ => f ℓ ω)) s - θ ω s) ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c) ∂μ)
        atTop (𝓝 0)) :=
  lem_2_1_structure_preserving_regularization_proved

/-- Lemma 2.2: Exact finite extension counting for partial hyperedge-and-site matchings
`M(d, E, S)`, single-factor log-partition ratio shift, and two-coordinate Lipschitz control. -/
theorem lem_2_2_single_step_pairing_and_lipschitz :
    (∀ {N p E S : ℕ} (d : Fin N → ℕ),
      Fintype.card (PartialMatching p d E S) = Nat.descFactorial (totalDeg d) (p * E + S)) ∧
    (∀ {N p E S : ℕ} (d : Fin N → ℕ) (π : PartialMatching p d E S),
      (unmatchedHalfEdges π).card + (p * E + S) = totalDeg d) ∧
    (∀ {α : Type*} [Fintype α] [Nonempty α] (w g : α → ℝ) (B : ℝ),
      0 ≤ B → (∀ x, 0 < w x) → (∀ x, Real.exp (-B) ≤ g x ∧ g x ≤ Real.exp B) →
      |Real.log (∑ x, w x * g x) - Real.log (∑ x, w x)| ≤ B) ∧
    (∀ (F : ℕ → ℕ → ℝ) (B : ℝ),
      0 ≤ B →
      (∀ E S, |F (E + 1) S - F E S| ≤ B) →
      (∀ E S, |F E (S + 1) - F E S| ≤ B) →
      ∀ E S E' S',
        |F E S - F E' S'| ≤ B * (|(E : ℝ) - (E' : ℝ)| + |(S : ℝ) - (S' : ℝ)|)) :=
  lem_2_2_single_step_pairing_and_lipschitz_proved

/-- Lemma 2.3: Without-replacement to i.i.d. distinctness/TV bound `p(p - 1)/(2R)`, exact
replica convexity `X^p - p X Y^{p-1} + (p - 1) Y^p ≥ 0` (all real `X, Y` for even `p`, all
nonnegative `X, Y` for every `p ≥ 2`), and power-series expansion of `log(1 + z)` yielding
`Δ_step ≤ 0` for both Ising and `q`-Potts classes. -/
theorem lem_2_3_replica_convexity_and_tv_bound :
    (∀ (p R : ℕ), 2 ≤ p → p ≤ R →
      1 - (p : ℝ) * ((p : ℝ) - 1) / (2 * (R : ℝ)) ≤
        (Nat.descFactorial R p : ℝ) / (R : ℝ) ^ p) ∧
    (∀ (p : ℕ) (X Y : ℝ), 2 ≤ p → Even p →
      0 ≤ X ^ p - (p : ℝ) * X * Y ^ (p - 1) + ((p : ℝ) - 1) * Y ^ p) ∧
    (∀ (p : ℕ) (X Y : ℝ), 2 ≤ p → 0 ≤ X → 0 ≤ Y →
      0 ≤ X ^ p - (p : ℝ) * X * Y ^ (p - 1) + ((p : ℝ) - 1) * Y ^ p) ∧
    (∀ (z : ℝ), |z| < 1 →
      HasSum (fun n : ℕ => -((-z) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) (Real.log (1 + z))) ∧
    (∀ (p : ℕ) (w X Y : ℕ → ℝ), 2 ≤ p →
      (∀ n, 0 ≤ w n) →
      (Even p ∨ ∀ n, 0 ≤ X n ∧ 0 ≤ Y n) →
      Summable (fun n => w n * (X n ^ p - (p : ℝ) * X n * Y n ^ (p - 1) + ((p : ℝ) - 1) * Y n ^ p)) →
      - (∑' n, w n * (X n ^ p - (p : ℝ) * X n * Y n ^ (p - 1) + ((p : ℝ) - 1) * Y n ^ p)) ≤ 0) :=
  lem_2_3_replica_convexity_and_tv_bound_proved

/-- Theorem 2.4 core: Biased-random-walk increment Hoeffding MGF bound, finite-space Doob
exponential maximal inequality `ℙ(max_{0 ≤ t ≤ T} |R_t - L| ≥ L/2) ≤ 2 exp(-L²/(2 p² T))`,
and finite-size stopped-telescoping interpolation upper bound. -/
theorem thm_2_4_brw_stopping_and_upper_bound :
    (∀ (p : ℕ) (lam : ℝ), 2 ≤ p →
      (1 / (p : ℝ)) * (1 - (p : ℝ)) + (1 - 1 / (p : ℝ)) * 1 = 0 ∧
      (1 / (p : ℝ)) * Real.exp (lam * (1 - (p : ℝ))) + (1 - 1 / (p : ℝ)) * Real.exp lam ≤
        Real.exp (lam ^ 2 * (p : ℝ) ^ 2 / 8)) ∧
    (∀ (p T : ℕ) (L : ℝ), 2 ≤ p → 1 ≤ T → 0 < L →
      let prob : (Fin T → Bool) → ℝ := fun ω =>
        ∏ i : Fin T, if ω i then (1 / (p : ℝ)) else (1 - 1 / (p : ℝ))
      let walk : (Fin T → Bool) → ℕ → ℝ := fun ω t =>
        ∑ i : Fin T, if i.1 < t then (if ω i then 1 - (p : ℝ) else 1) else 0
      (∑ ω : Fin T → Bool,
        if ∃ t ≤ T, L / 2 ≤ |walk ω t| then prob ω else 0) ≤
        2 * Real.exp (-(L ^ 2) / (2 * (p : ℝ) ^ 2 * (T : ℝ)))) ∧
    (∀ (p D_N L : ℕ) (B Φ_edge F_end F_start E_tau : ℝ) (P_bad : ℝ),
      2 ≤ p → 1 ≤ L → L ≤ D_N → 0 ≤ B → 0 ≤ P_bad → P_bad ≤ 1 →
      let T : ℕ := D_N - L
      0 ≤ E_tau → E_tau ≤ (T : ℝ) →
      (T : ℝ) - E_tau ≤ (T : ℝ) * P_bad →
      |Φ_edge| ≤ B →
      F_end - F_start ≤ -(((p : ℝ) - 1) / (p : ℝ)) * E_tau * Φ_edge +
        2 * B * ((p : ℝ) - 1) * (T : ℝ) / (L : ℝ) →
      F_end - F_start ≤ -(((p : ℝ) - 1) / (p : ℝ)) * (D_N : ℝ) * Φ_edge +
        B * (L : ℝ) + B * (D_N : ℝ) * P_bad +
        2 * B * ((p : ℝ) - 1) * (D_N : ℝ) / (L : ℝ)) :=
  thm_2_4_brw_stopping_and_upper_bound_proved

/-- Lemma 3.1: Exact Operation 2 fiber cardinality and positivity of the cavity good event `E₀`,
union bound for `ℙ(E₀^c)`, and maximal-placement coupling error bound on `(Ω, μ)`. -/
theorem lem_3_1_cavity_operation2_and_maximal_coupling :
    (∀ (N p d E_ret m' : ℕ),
      2 ≤ p → 2 ≤ d →
      E_ret * p + m' = d * (N + p) →
      m' + p * d * (p - 1) ≤ d * N →
      letI := Classical.decPred (fun πExt : Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d =>
        IsCavityGoodEvent πExt)
      let total : ℕ := Fintype.card (Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d)
      let good : ℕ := (Finset.univ.filter (fun πExt : Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d =>
        IsCavityGoodEvent πExt)).card
      good = Nat.descFactorial E_ret (p * d) * p ^ (p * d) * Nat.factorial (d * N) ∧
      0 < good ∧
      ((total - good : ℕ) : ℝ) / (total : ℝ) ≤
        (p : ℝ) * (m' : ℝ) / ((N : ℝ) + (p : ℝ)) +
        ((p * d : ℝ) * ((p * d : ℝ) - 1) * ((p : ℝ) - 1)) /
          (2 * ((d * (N + p) : ℝ) - 1))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (p d m' : ℕ) (B Λ : ℝ) (X X₀ : Ω → ℝ) (E_diff : Set Ω)
      (M : Fin m' → Ω → ℝ) (K_diff : Ω → Finset (Fin m')),
      1 ≤ m' → 0 ≤ B → 0 ≤ Λ →
      MeasurableSet E_diff →
      (∀ k, MeasurableSet {ω | k ∈ K_diff ω}) →
      Integrable X μ → Integrable X₀ μ →
      (∀ k, Integrable (fun ω => if k ∈ K_diff ω then M k ω else 0) μ) →
      (∀ ω, ω ∉ E_diff → X ω = X₀ ω) →
      (∀ ω, ω ∈ E_diff →
        |X ω - X₀ ω| ≤ 4 * (p : ℝ) * (d : ℝ) * B +
          Real.log 3 * ∑ k ∈ K_diff ω, M k ω) →
      (∀ ω, (K_diff ω).card ≤ p * d) →
      (∀ k, ∫ ω in E_diff, (if k ∈ K_diff ω then M k ω else 0) ∂μ =
        (μ (E_diff ∩ {ω | k ∈ K_diff ω})).toReal * (Λ / (m' : ℝ))) →
      |∫ ω, X ω ∂μ - ∫ ω, X₀ ω ∂μ| ≤
        (4 * (p : ℝ) * (d : ℝ) * B + Real.log 3 * ((p : ℝ) * (d : ℝ) * Λ / (m' : ℝ))) *
          (μ E_diff).toReal) :=
  lem_3_1_cavity_operation2_and_maximal_coupling_proved

/-- Lemma 3.1 concrete finite-permutation maximal-placement coupling directly on
`IsCavityGoodEvent`: proves the `≤ 2pd` total slot edits and `≤ pd` cavity slot edits
and bounds `|𝔼[f] - 𝔼[f | E₀]| ≤ ℙ(E₀^c) · K`. -/
theorem lem_3_1_concrete_cavity_conditioning :
    ∀ {N p d E m : ℕ} (hp : 0 < p) (hE : p * d ≤ E)
      (e : Fin (E * p + m) ≃ Fin (N + p) × Fin d)
      (good : Finset (Perm (Fin (E * p + m))))
      (event : ∀ π, π ∈ good ↔ IsCavityGoodEvent (π.trans e))
      (f : Perm (Fin (E * p + m)) → ℝ) (K : ℝ)
      (cost : ∀ π σ : Perm (Fin (E * p + m)), π ∉ good → σ ∈ good →
        (univ.filter fun i => π i ≠ σ i).card ≤ 2 * (p * d) →
        ((univ.filter fun i : Fin (E * p + m) => E * p ≤ i.val).filter
          fun i => π i ≠ σ i).card ≤ p * d → |f π - f σ| ≤ K),
      |(𝔼 π, f π) - good.expect f| ≤
        ((goodᶜ.card : ℝ) / Fintype.card (Perm (Fin (E * p + m)))) * K :=
  fun hp hE e good event f K cost => cavity_conditioning hp hE e good event f K cost

/-- Lemmas 3.2 and 3.3: Uniform cavity perturbation bounds `1/2 < ψ < 3/2`, fixed-cavity
increment remainder aggregation, and dyadic fixed-`m'` low-increment selection with macroscopic
scaling relations across every admissible residue class. -/
theorem lem_3_2_and_3_3_increment_and_dyadic_selection :
    (∀ {q : ℕ} (t u g₀ : ℝ) (g F₀ : Fin q → ℝ) (τ τ' : Fin q),
      0 ≤ t → t ≤ 1 / 4 → 0 ≤ u → u ≤ 2 / (4 : ℝ) ^ 4 →
      |g₀| ≤ 1 → (∀ c, |g c| ≤ 1) → (∀ c, |F₀ c| ≤ 1) →
      (1 / 2 : ℝ) < pertPsi t u g g₀ F₀ τ ∧
      pertPsi t u g g₀ F₀ τ < 3 / 2 ∧
      |Real.log (pertPsi t u g g₀ F₀ τ)| ≤ Real.log 2 ∧
      |Real.log (pertPsi t u g g₀ F₀ τ) - Real.log (pertPsi t u g g₀ F₀ τ')| ≤ Real.log 3) ∧
    (∀ (p d r₀ : ℕ) (B C₀ F_inf ε : ℝ) (b : ℕ → ℝ)
      (P : ℕ → ℕ → ℝ),
      2 ≤ p → 2 ≤ d → 0 ≤ B → 0 ≤ C₀ → 0 < ε → ε < 1 / (10 * (p : ℝ)) →
      (∀ k, |b (k + 1) - b k| ≤ C₀) →
      (∀ δ > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, F_inf - δ ≤ b n / ((r₀ + n * p : ℕ) : ℝ)) →
      (∀ δ > 0, ∀ N₁ : ℕ, ∃ n ≥ N₁, b n / ((r₀ + n * p : ℕ) : ℝ) ≤ F_inf + δ) →
      (∀ (k₀ k : ℕ),
        let m' : ℕ := p * ⌊ε * (k₀ : ℝ)⌋₊
        let lam : ℝ := ((k₀ * p : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
        |P k₀ k - b k| ≤ ((m' : ℝ) / (p : ℝ)) * B + Real.log 2 * lam) →
      ∀ K_min : ℕ, ∃ k₀ ≥ K_min, ∃ k ∈ Finset.Ico k₀ (2 * k₀),
        let N : ℕ := r₀ + k * p
        let m' : ℕ := p * ⌊ε * (k₀ : ℝ)⌋₊
        let Δ₀ : ℕ := p * d * (p - 1)
        let lam : ℝ := ((k₀ * p : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
        (P k₀ (k + 1) - P k₀ k) / (p : ℝ) ≤
          F_inf + (1 + 2 * B / (p : ℝ)) * ε +
            2 * Real.log 2 / ((k₀ * p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ∧
        (ε / 3) * (N : ℝ) ≤ (m' : ℝ) ∧
        (m' : ℝ) + (Δ₀ : ℝ) ≤ ε * (N : ℝ) + (Δ₀ : ℝ) ∧
        (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ lam ∧
        lam ≤ (N : ℝ) ^ ((3 : ℝ) / 4)) :=
  lem_3_2_and_3_3_increment_and_dyadic_selection_proved

/-- Lemma 4.1: Permutation Doob-martingale harmonic-sum reversal `≤ (1 + log n) ∑ w²`, quadratic
variance bound on `S_{dN}`, asymptotic `o(N)` slot-load decay, and convex difference-quotient
`O(N^{-1/8})` score-concentration decay. -/
theorem lem_4_1_permutation_doob_martingale_variance :
    (∀ {n : ℕ} (w Δ : Fin n → ℝ) (B : ℝ),
      1 ≤ n → 0 ≤ B → (∀ t, 0 ≤ w t) →
      (∀ t, |Δ t| ≤ 4 * B + Real.log 3 * w t + Real.log 3 * tailAvg w t) →
      (∑ t : Fin n, ((n - t.1 : ℕ) : ℝ)⁻¹ *
        (∑ t' : Fin n, if t.1 ≤ t'.1 then (w t') ^ 2 else 0)) ≤
        (1 + Real.log (n : ℝ)) * ∑ t' : Fin n, (w t') ^ 2 ∧
      ∑ t : Fin n, (Δ t) ^ 2 ≤
        48 * B ^ 2 * (n : ℝ) +
          3 * (Real.log 3) ^ 2 * (2 + Real.log (n : ℝ)) * ∑ t' : Fin n, (w t') ^ 2) ∧
    (∀ (d : ℕ) (ε : ℝ), 2 ≤ d → 0 < ε →
      Tendsto (fun N : ℕ =>
        ((2 + Real.log ((d * N : ℕ) : ℝ)) *
          ((N : ℝ) ^ ((3 : ℝ) / 4) + 3 * ε⁻¹ * (N : ℝ) ^ ((1 : ℝ) / 2))) / (N : ℝ))
        atTop (𝓝 0)) ∧
    (∀ (c_ι lenI C : ℝ) (lam : ℕ → ℝ),
      0 < c_ι → 0 < lenI → 0 ≤ C →
      (∀ N : ℕ, 1 ≤ N → (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ lam N) →
      Tendsto (fun N : ℕ =>
        let ρ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 8)
        C * (Real.sqrt (N : ℝ) / (ρ * c_ι * lam N) + ρ / lenI))
        atTop (𝓝 0)) :=
  lem_4_1_permutation_doob_martingale_variance_proved

/-- Lemma 4.1 concrete finite-permutation variance theorem directly on `Equiv.Perm A`:
exposing the heaviest remaining slot first eliminates the `log(dN)` factor and yields
`𝔼_π (f π - 𝔼 f)² ≤ 8 B² |A| + 2 L² ∑ w_i²`. -/
theorem lem_4_1_concrete_permutation_variance :
    ∀ {A : Type*} [DecidableEq A] [Fintype A] (f : Perm A → ℝ) (w : A → ℝ) (B L : ℝ),
      (∀ π : Perm A, ∀ i j : A, |f π - f (π * swap i j)| ≤ 4 * B + L * (w i + w j)) →
      (𝔼 π, (f π - 𝔼 σ, f σ) ^ 2) ≤
        8 * B ^ 2 * Fintype.card A + 2 * L ^ 2 * ∑ i, (w i) ^ 2 :=
  fun f w B L hswap => PermutationExposure.reservoir_variance f w B L hswap

/-- Proposition 4.2 core (Steps 1 & 4): Exact finite-alphabet rational polarization identity
`g_c^{(ε)}`, multilinear extraction, `cosh`/`tanh` bounded rescaling, telescoping product TV
bound, and geometric logarithmic series cutoff. -/
theorem prop_4_2_finite_alphabet_polarization_and_comparison :
    (∀ {k q : ℕ} (c : Fin k → Fin q) (ε w : Fin k → ℝ),
      1 ≤ k → (∀ ℓ, |ε ℓ| ≤ 1) → (∀ ℓ, |w ℓ| ≤ 1) →
      (∀ a, |polWeight c ε w a| ≤ 1) ∧
      (∀ τ : Fin q,
        ∑ a : Fin q, polWeight c ε w a * (if τ = a then (1 : ℝ) else 0) =
          (k : ℝ)⁻¹ * ∑ ℓ : Fin k, ε ℓ * w ℓ * (if τ = c ℓ then 1 else 0))) ∧
    (∀ {k : ℕ} (X : Fin k → ℝ), 1 ≤ k →
      ((k : ℝ) ^ k / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) *
        ∑ ε : Fin k → Bool, (∏ ℓ : Fin k, boolSign (ε ℓ)) *
          ((k : ℝ)⁻¹ * ∑ ℓ : Fin k, boolSign (ε ℓ) * X ℓ) ^ k =
        ∏ ℓ : Fin k, X ℓ) ∧
    (∀ (C A : ℝ), 0 ≤ C → Real.exp (-C) ≤ A → A ≤ Real.exp C →
      let D : ℝ := A / Real.cosh C - 1
      A = Real.cosh C * (1 + D) ∧ |D| ≤ Real.tanh C ∧ Real.tanh C < 1) ∧
    (∀ {α : Type*} [Fintype α] (p q : α → ℝ) (Δ₀ : ℕ),
      (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      (1 / 2 : ℝ) * ∑ x : Fin Δ₀ → α, |∏ i : Fin Δ₀, p (x i) - ∏ i : Fin Δ₀, q (x i)| ≤
        (Δ₀ : ℝ) * ((1 / 2 : ℝ) * ∑ a : α, |p a - q a|)) ∧
    (∀ (c : ℝ), 0 ≤ c → c < 1 →
      Summable (fun k : ℕ => c ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun K₀ : ℕ =>
        2 * ∑' k : ℕ, c ^ (K₀ + k + 1) / ((K₀ + k + 1 : ℕ) : ℝ)) atTop (𝓝 0)) :=
  prop_4_2_finite_alphabet_polarization_and_comparison_proved

/-- Lemma 5.1, Theorem 5.2 core, and Corollary 5.3 core: Intermediate degree-vector
decomposition for two-stage `W₁` coupling on `CM(N, d; p)`, exact `W₁` stability of
`mpFunctional`, `W₁` density of finitely supported rational degree distributions, and
exact centering shift cancellation. -/
theorem lem_5_1_and_thm_5_2_w1_stability_and_rational_approx :
    (∀ {N p : ℕ} (d d' : Fin N → ℕ),
      2 ≤ p → AdmissibleDeg p d → AdmissibleDeg p d' → totalDeg d' ≤ totalDeg d →
      ∃ dStar : Fin N → ℕ,
        totalDeg dStar = totalDeg d' ∧
        (∀ i, (d' i < d i → d' i ≤ dStar i ∧ dStar i ≤ d i) ∧
              (¬ d' i < d i → dStar i = d i)) ∧
        (∑ i : Fin N, ((d i : ℝ) - (dStar i : ℝ))) = (totalDeg d : ℝ) - (totalDeg d' : ℝ) ∧
        (∑ i : Fin N, |(dStar i : ℝ) - (d' i : ℝ)|) =
          (∑ i : Fin N, |(d i : ℝ) - (d' i : ℝ)|) - ((totalDeg d : ℝ) - (totalDeg d' : ℝ))) ∧
    (∀ (p : ℕ) (ν₁ ν₂ : ℕ → ℝ) (Φ_site : ℕ → ℝ) (Φ_edge B : ℝ),
      2 ≤ p → 0 ≤ B → HasFinitePosMean ν₁ → HasFinitePosMean ν₂ →
      (∀ k k' : ℕ, |Φ_site k - Φ_site k'| ≤ B * |(k : ℝ) - (k' : ℝ)|) →
      |Φ_edge| ≤ B →
      |mpFunctional p ν₁ Φ_site Φ_edge - mpFunctional p ν₂ Φ_site Φ_edge| ≤
        2 * B * w1Dist ν₁ ν₂) ∧
    (∀ (ν : ℕ → ℝ) (η : ℝ), HasFinitePosMean ν → 0 < η →
      ∃ (Q D_max : ℕ) (a : ℕ → ℕ),
        1 ≤ Q ∧
        (∑ k ∈ Finset.range (D_max + 1), a k) = Q ∧
        0 < ∑ k ∈ Finset.range (D_max + 1), k * a k ∧
        let ν_η : ℕ → ℝ := fun k => if k ≤ D_max then (a k : ℝ) / (Q : ℝ) else 0
        HasFinitePosMean ν_η ∧ w1Dist ν ν_η < η) ∧
    (∀ (p : ℕ) (ν : ℕ → ℝ) (Φ_site : ℕ → ℝ) (Φ_edge c : ℝ),
      2 ≤ p → HasFinitePosMean ν → Summable (fun k => ν k * Φ_site k) →
      mpFunctional p ν (fun k => Φ_site k - (k : ℝ) * c) (Φ_edge - c) =
        mpFunctional p ν Φ_site Φ_edge - (degMean ν / (p : ℝ)) * c) :=
  lem_5_1_and_thm_5_2_w1_stability_and_rational_approx_proved

/-- Lemma 6.1: Exact three-block bounded-difference variance and sub-Gaussian exponent
`(4 + 10 p d̄_N) B²`, Cauchy--Schwarz contiguity transfer on any event `S_N` with
`ℙ(S_N) ≥ c₀ > 0`, and automatic simplicity when `max_i d_i ≤ 1`. -/
theorem lem_6_1_subgaussian_concentration_and_contiguity :
    (∀ (p N : ℕ) (dbar B : ℝ), 2 ≤ p → 0 ≤ dbar → 0 ≤ B →
      2 * ((p : ℝ) + 1) * B ≤ 3 * (p : ℝ) * B ∧
      (N : ℝ) * (2 * B) ^ 2 + ((dbar * (N : ℝ)) / (p : ℝ)) * (3 * (p : ℝ) * B) ^ 2 +
        ((dbar * (N : ℝ)) / (p : ℝ)) * (2 * B) ^ 2 ≤
        (4 + 10 * (p : ℝ) * dbar) * B ^ 2 * (N : ℝ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (X : Ω → ℝ) (S : Set Ω) (c₀ u : ℝ),
      0 < c₀ → 0 < u →
      MeasurableSet S →
      c₀ ≤ (μ S).toReal →
      MemLp X 2 μ →
      let mX : ℝ := ∫ ω, X ω ∂μ
      let mS : ℝ := (μ S).toReal⁻¹ * ∫ ω in S, X ω ∂μ
      let varX : ℝ := ∫ ω, (X ω - mX) ^ 2 ∂μ
      |mS - mX| ≤ Real.sqrt (varX / c₀) ∧
      (μ ({ω | u ≤ |X ω - mX|} ∩ S)).toReal / (μ S).toReal ≤
        c₀⁻¹ * (μ {ω | u ≤ |X ω - mX|}).toReal) ∧
    (∀ {N M p : ℕ} (d : Fin N → ℕ),
      1 ≤ p → (∀ i, d i ≤ 1) →
      ∀ π : Fin (M * p) ≃ HalfEdge d, IsSimpleConfig π) :=
  lem_6_1_subgaussian_concentration_and_contiguity_proved

/-- Lemma 7.1 and Theorem 1.2 core: Zero-temperature variational squeeze, Shannon-entropy
derivative and monotonicity of `f_G(β)`, exact penalized independent-set identity
`max H_IS = α(G)` on every simple `p`-uniform hypergraph, Panchenko--Talagrand / Potts
interaction memberships, and Lelarge--Oulamara interior rescaling invariance. -/
theorem lem_7_1_zero_temp_and_penalized_is_identity :
    (∀ {N q : ℕ} (H : (Fin N → Fin q) → ℝ) (β : ℝ),
      1 ≤ N → 1 ≤ q → 0 < β →
      maxEnergy H / (N : ℝ) ≤ zeroTempFreeEnergy H β ∧
      zeroTempFreeEnergy H β ≤ maxEnergy H / (N : ℝ) + Real.log (q : ℝ) / β ∧
      0 ≤ shannonEntropy (gibbsWeight H β) ∧
      HasDerivAt (zeroTempFreeEnergy H)
        (- shannonEntropy (gibbsWeight H β) / (β ^ 2 * (N : ℝ))) β) ∧
    (∀ {N q : ℕ} (H : (Fin N → Fin q) → ℝ),
      1 ≤ N → 1 ≤ q → AntitoneOn (zeroTempFreeEnergy H) (Set.Ioi (0 : ℝ))) ∧
    (∀ {N p : ℕ} (G : SimpleHypergraph N p),
      1 ≤ p → sSup (Set.range (penalizedISHamiltonian G)) = (indepNumber G : ℝ)) ∧
    (∀ {p : ℕ} (β : ℝ), 0 < β →
      IsIsingPTPointwise (penalizedISTheta (p := p) β) 1 (-(1 - Real.exp (-2 * β)))
        (fun (_ : Fin p) (s : Fin 2) => (1 + isingSign s) / 2) ∧
      (∀ s : Fin 2, 0 ≤ (1 + isingSign s) / 2) ∧
      (∀ n : ℕ, 0 < (-( -(1 - Real.exp (-2 * β)))) ^ n)) ∧
    (∀ {p : ℕ} (β J : ℝ) (s : Fin p → Fin 2),
      Real.exp (β * J * ∏ ℓ : Fin p, isingSign (s ℓ)) =
        Real.cosh (β * J) * (1 + Real.tanh (β * J) * ∏ ℓ : Fin p, isingSign (s ℓ)) ∧
      |Real.tanh (β * J)| < 1) ∧
    (∀ {p q : ℕ} (β : ℝ) (s : Fin p → Fin q),
      1 ≤ p → 0 ≤ β →
      Real.exp (pottsTheta β s) =
        1 - (1 - Real.exp (-β)) * ∑ c : Fin q, ∏ ℓ : Fin p, (if s ℓ = c then (1 : ℝ) else 0)) ∧
    (∀ (A x₁ x₂ : ℝ), 0 < A → 0 < x₁ → x₁ < 1 → 0 < x₂ → x₂ < 1 →
      let r : ℝ := Real.sqrt (1 - Real.exp (-A))
      1 - (1 - Real.exp (-A)) * x₁ * x₂ = 1 - (r * x₁) * (r * x₂) ∧ r * x₁ ≤ x₁) :=
  lem_7_1_zero_temp_and_penalized_is_identity_proved

/-- Proposition A.1 core: Exact spin-sum factorizations of Concetti's two-vertex and `d`-edge
functions `ψ_J^{(v)}` and `ψ_J^{(e)}`, factor-of-2 per-spin normalization at `β = 0`, and
uniform supremum-CDF step-function approximation `|G_n - G| ≤ 2 / (n + 2)`. -/
theorem prop_A1_concetti_factorization_and_sup_cdf_approx :
    (∀ (d : ℕ) (β : ℝ) (J : Fin d → ℝ) (m : Fin (d + d) → ℝ),
      (∀ i, -1 ≤ m i ∧ m i ≤ 1) →
      concettiPsiV d β J m =
        2 * (d : ℝ) * Real.log 2 +
        Real.log (∑ τ₁ : Bool, ∏ i : Fin d, ∑ σ : Bool,
          Real.exp (β * J i * boolSign τ₁ * boolSign σ) *
            ((1 + m (Fin.castAdd d i) * boolSign σ) / 2)) +
        Real.log (∑ τ₂ : Bool, ∏ i : Fin d, ∑ σ : Bool,
          Real.exp (β * J i * boolSign τ₂ * boolSign σ) *
            ((1 + m (Fin.natAdd d i) * boolSign σ) / 2)) ∧
      concettiPsiE d β J m =
        2 * (d : ℝ) * Real.log 2 +
        ∑ i : Fin d, Real.log (∑ σ₁ : Bool, ∑ σ₂ : Bool,
          Real.exp (β * J i * boolSign σ₁ * boolSign σ₂) *
            ((1 + m (Fin.castAdd d i) * boolSign σ₁) / 2) *
            ((1 + m (Fin.natAdd d i) * boolSign σ₂) / 2)) ∧
      concettiPsiV d 0 J m - concettiPsiE d 0 J m = 2 * Real.log 2) ∧
    (∀ (G : ℝ → ℝ) (n : ℕ), IsCDFOnUnit G →
      IsStrictStepCDF (supCdfApprox G n) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |supCdfApprox G n t - G t| ≤ 2 / ((n : ℝ) + 2)) :=
  prop_A1_concetti_factorization_and_sup_cdf_approx_proved

/-! ### Part 2: Substantive Conditional BSDE Reduction (Comparator Target) -/

/-- Proposition A.1 (Appendix A): Exact equality between Concetti's per-spin normalized
full-RSB BSDE infimum and the finite-depth Mézard--Parisi infimum on `G_simple(N, d)`,
combining our unconditional `supCdfApprox` uniform approximation with Concetti (2025)
Theorem 1.6(3) (`hCont`) and the Appendix A step-measure bridge (`hStep`). -/
theorem prop_A1_concetti_bsde_equality
    {d : ℕ} {E_B E_H : ℝ} {spec : TrialFamilySpec 2 2 E_B E_H}
    {MagSpace : Type} {pNorm : MagSpace → (ℝ → ℝ) → ℝ}
    (hd : 3 ≤ d) (hB : 0 ≤ E_B) (hH : 0 ≤ E_H)
    (hCont : ConcettiSupCDFContinuityInput MagSpace pNorm)
    (hStep : PaperItoStepBridge d E_B E_H spec MagSpace pNorm) :
    sInf { v : ℝ | ∃ (m : MagSpace) (G : ℝ → ℝ), IsCDFOnUnit G ∧ v = pNorm m G } =
      mpInfimum 2 (diracMass d) spec.trials :=
  prop_A1_concetti_bsde_equality_proved hd hB hH hCont hStep

/-! ### Part 3: Supporting Library Reductions & Non-Vacuity (Outside Comparator) -/

/-- Non-vacuity witness: all cited-result interfaces and unformalized paper-internal bridges
are simultaneously satisfiable. -/
theorem nv_all_interfaces :
    ∃ (E_B E_H : ℝ) (spec : TrialFamilySpec 2 2 E_B E_H)
      (probS maxCut maxBis bisGap : ℕ → ℝ)
      (MagSpace : Type) (pNorm : MagSpace → (ℝ → ℝ) → ℝ),
      Nonempty (SimplicityPositivityInput probS) ∧
      Nonempty (AL26BisectionParityInput maxCut maxBis bisGap) ∧
      Nonempty (ConcettiSupCDFContinuityInput MagSpace pNorm) ∧
      Nonempty (PaperItoStepBridge 3 E_B E_H spec MagSpace pNorm) ∧
      Nonempty (PaperRegularizedPressureBridge 2 2 (diracMass 3) E_B E_H spec) ∧
      Nonempty (PaperZeroTempBridge 2) :=
  nv_all_interfaces_proved

/-- Proposition 6.2 transfer reduction: combines `PaperRegularizedPressureBridge` with
Janson (2009) / Blinovsky--Greenhill (2016) simplicity positivity (`SimplicityPositivityInput`)
to derive expectation, `L¹`, and in-probability convergence on both `CM` and `G_simple`. -/
theorem prop_6_2_simple_hypergraph_transfer
    {p q : ℕ} {ν : ℕ → ℝ} {E_B E_H : ℝ} {spec : TrialFamilySpec p q E_B E_H}
    (sys : PaperRegularizedPressureBridge p q ν E_B E_H spec)
    (hSimple : SimplicityPositivityInput sys.probSimple) :
    let L := mpInfimum p ν spec.trials
    Tendsto sys.cmExp atTop (𝓝 L) ∧
    Tendsto sys.gsimExp atTop (𝓝 L) ∧
    Tendsto (fun N => sys.cmL1Err N L) atTop (𝓝 0) ∧
    Tendsto (fun N => sys.gsimL1Err N L) atTop (𝓝 0) ∧
    (∀ u > 0, Tendsto (fun N => sys.cmProbErr N L u) atTop (𝓝 0)) ∧
    (∀ u > 0, Tendsto (fun N => sys.gsimProbErr N L u) atTop (𝓝 0)) :=
  prop_6_2_simple_hypergraph_transfer_proved sys hSimple

/-- Theorem 1.2 zero-temperature reduction: combines `PaperZeroTempBridge` with
Aronow--Lopatto (2026) Theorem 1.1 (`AL26BisectionParityInput`) to derive `L¹` and
in-probability convergence to `inf_{β > 0} φ(β)` and Max-Bisection parity. -/
theorem thm_1_2_zero_temperature_reduction
    {q : ℕ} (obs : PaperZeroTempBridge q)
    {maxCutExp maxBisExp maxBisL1Gap maxBisL1To : ℕ → ℝ}
    {maxBisProbTo : ℕ → ℝ → ℝ}
    (hAL : AL26BisectionParityInput maxCutExp maxBisExp maxBisL1Gap)
    (hBisNonneg : ∀ N, 0 ≤ maxBisL1To N)
    (hBisTri : ∀ N, maxBisL1To N ≤ obs.obsL1To N (sInf (obs.phi '' Set.Ioi (0 : ℝ))) + maxBisL1Gap N)
    (hBisProbNonneg : ∀ N u, 0 ≤ maxBisProbTo N u)
    (hBisProbMarkov : ∀ N u, 0 < u → maxBisProbTo N u ≤ maxBisL1To N / u) :
    let L := sInf (obs.phi '' Set.Ioi (0 : ℝ))
    Tendsto obs.phi atTop (𝓝 L) ∧
    Tendsto (fun N => obs.obsL1To N L) atTop (𝓝 0) ∧
    (∀ u > 0, Tendsto (fun N => obs.obsProbTo N L u) atTop (𝓝 0)) ∧
    Tendsto maxBisL1To atTop (𝓝 0) ∧
    (∀ u > 0, Tendsto (fun N => maxBisProbTo N u) atTop (𝓝 0)) :=
  thm_1_2_zero_temperature_reduction_proved obs hAL hBisNonneg hBisTri hBisProbNonneg hBisProbMarkov

end RegularMezardParisi
