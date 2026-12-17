-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.Order.Filter.Tendsto

/-!
# Explicit Cited-Result Interfaces and Unformalized Paper-Internal Bridges

All external cited results and any unformalized paper-internal bridge hypotheses enter strictly
as explicit named `Prop`-level `structure` hypotheses (zero custom declarations outside Lean's
standard foundations).

## Section 1 — Genuine Cited Prior Results
- `SimplicityPositivityInput`: Janson (2009), Theorem 1.1 & Corollary 1.5 (`p = 2`);
  Blinovsky--Greenhill (2016), Theorem 1.1 & Corollary 1.2 (`p ≥ 3`).
- `AL26BisectionParityInput`: Aronow--Lopatto (2026), Theorem 1.1 (`MaxCut - MaxBis = o(N)`).
- `ConcettiSupCDFContinuityInput`: Concetti (2025), Theorem 1.6(3) (continuity of Concetti's
  per-spin normalized BSDE functional in the supremum-CDF metric).

## Section 2 — Honestly Named Unformalized Paper-Internal Bridges
- `PaperItoStepBridge`: Our paper's Appendix A Itô-martingale and Gaussian-CDF coding
  identifications on strict step CDFs.
- `PaperRegularizedPressureBridge`: Our paper's Sections 2--6 regularized configuration-model
  convergence and variance-decay bridge.
- `PaperZeroTempBridge`: Our paper's Section 7 finite-`β` free-energy convergence bridge.
-/

@[expose] public section

open Filter
open scoped Topology

namespace RegularMezardParisi

/-- Structural bounds of a finite-depth Mézard--Parisi trial family `(Φ_site, Φ_edge)` at
first-moment disorder bounds `(E_B, E_H)` (`E_B ≥ 0`, `E_H ≥ 0`). -/
structure TrialFamilySpec (p q : ℕ) (E_B E_H : ℝ) where
  trials : ℕ → Set ((ℕ → ℝ) × ℝ)
  nonempty : ∀ r : ℕ, (trials r).Nonempty
  mono : ∀ r : ℕ, trials r ⊆ trials (r + 1)
  site_bound : ∀ r t, t ∈ trials r → ∀ k : ℕ,
    |t.1 k - Real.log (q : ℝ)| ≤ (k : ℝ) * E_B + E_H
  site_lip : ∀ r t, t ∈ trials r → ∀ k k' : ℕ,
    |t.1 k - t.1 k'| ≤ E_B * |(k : ℝ) - (k' : ℝ)|
  edge_bound : ∀ r t, t ∈ trials r → |t.2| ≤ E_B

/-! ### Section 1: Genuine Cited Prior Results -/

/-- Cited external input (Janson 2009, Thm. 1.1 & Cor. 1.5; Blinovsky--Greenhill 2016,
Thm. 1.1 & Cor. 1.2): asymptotic uniform positivity of the simplicity event `S_N`. -/
structure SimplicityPositivityInput (probSimple : ℕ → ℝ) where
  c₀ : ℝ
  hc₀_pos : 0 < c₀
  eventually_ge : ∃ N₀ : ℕ, ∀ N ≥ N₀, c₀ ≤ probSimple N

/-- Cited external input (Aronow--Lopatto 2026, Theorem 1.1):
asymptotic parity of Max-Cut and Max-Bisection on uniform simple `d`-regular graphs along
even sizes `N`. -/
structure AL26BisectionParityInput (maxCutExp maxBisExp : ℕ → ℝ)
    (maxBisL1Gap : ℕ → ℝ) where
  gap_nonneg : ∀ N, 0 ≤ maxBisL1Gap N
  gap_eq_diff : ∀ N, maxBisL1Gap N = maxCutExp N - maxBisExp N
  gap_tendsto : Tendsto maxBisL1Gap atTop (𝓝 0)

/-- Cited external input (Concetti 2025, Theorem 1.6(3)):
continuity of Concetti's per-spin normalized BSDE functional `pNorm m G` in the
supremum-CDF metric on `[0, 1]`. -/
structure ConcettiSupCDFContinuityInput (MagSpace : Type)
    (pNorm : MagSpace → (ℝ → ℝ) → ℝ) where
  sup_cdf_cont : ∀ (m : MagSpace) (G : ℝ → ℝ) (Gseq : ℕ → ℝ → ℝ),
    IsCDFOnUnit G → (∀ n, IsCDFOnUnit (Gseq n)) →
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, |Gseq n t - G t| ≤ ε) →
    Tendsto (fun n => pNorm m (Gseq n)) atTop (𝓝 (pNorm m G))

/-! ### Section 2: Unformalized Paper-Internal Bridges (Explicit Scope Boundary) -/

/-- Unformalized paper-internal bridge (Appendix A, Proposition A.1 step-measure reduction):
identifies `pNorm m G` on strict step CDFs `G` with finite-depth Mézard--Parisi trials
via our Appendix A Itô-martingale and Gaussian-CDF coding arguments. -/
structure PaperItoStepBridge (d : ℕ) (E_B E_H : ℝ)
    (spec : TrialFamilySpec 2 2 E_B E_H)
    (MagSpace : Type) (pNorm : MagSpace → (ℝ → ℝ) → ℝ) where
  step_eq_mp : ∀ (m : MagSpace) (G : ℝ → ℝ), IsStrictStepCDF G →
    ∃ r : ℕ, ∃ t ∈ spec.trials r,
      pNorm m G = mpFunctional 2 (diracMass d) t.1 t.2
  mp_eq_step : ∀ (r : ℕ), ∀ t ∈ spec.trials r,
    ∃ (m : MagSpace) (G : ℝ → ℝ), IsStrictStepCDF G ∧
      pNorm m G = mpFunctional 2 (diracMass d) t.1 t.2

/-- Unformalized paper-internal bridge (Sections 2--6): supplies the regularized
configuration-model limit sequence, variance decay, and `L¹` regularization error bounds
feeding into Proposition 6.2's contiguity transfer. -/
structure PaperRegularizedPressureBridge (p q : ℕ) (ν : ℕ → ℝ)
    (E_B E_H : ℝ) (spec : TrialFamilySpec p q E_B E_H) where
  cmExp : ℕ → ℝ
  gsimExp : ℕ → ℝ
  cmL1Err : ℕ → ℝ → ℝ
  gsimL1Err : ℕ → ℝ → ℝ
  cmProbErr : ℕ → ℝ → ℝ → ℝ
  gsimProbErr : ℕ → ℝ → ℝ → ℝ
  probSimple : ℕ → ℝ
  regCmExp : ℕ → ℕ → ℝ
  regGsimExp : ℕ → ℕ → ℝ
  regCmVar : ℕ → ℕ → ℝ
  regCmL1ToMean : ℕ → ℕ → ℝ
  regGsimL1ToMean : ℕ → ℕ → ℝ
  regTarget : ℕ → ℝ
  regGap : ℕ → ℝ
  cmL1_nonneg : ∀ N L, 0 ≤ cmL1Err N L
  gsimL1_nonneg : ∀ N L, 0 ≤ gsimL1Err N L
  cmProb_nonneg : ∀ N L u, 0 ≤ cmProbErr N L u
  gsimProb_nonneg : ∀ N L u, 0 ≤ gsimProbErr N L u
  regVar_nonneg : ∀ K N, 0 ≤ regCmVar K N
  regGap_tendsto : Tendsto regGap atTop (𝓝 0)
  regTarget_tendsto : Tendsto regTarget atTop (𝓝 (mpInfimum p ν spec.trials))
  regCmExp_tendsto : ∀ K, Tendsto (regCmExp K) atTop (𝓝 (regTarget K))
  cmExp_approx : ∀ K N, |cmExp N - regCmExp K N| ≤ regGap K
  gsimExp_approx : ∀ K N, |gsimExp N - regGsimExp K N| ≤ regGap K
  cmL1_triangle : ∀ K N L,
    cmL1Err N L ≤ regGap K + regCmL1ToMean K N + |regCmExp K N - L|
  gsimL1_triangle : ∀ K N L,
    gsimL1Err N L ≤ regGap K + regGsimL1ToMean K N + |regCmExp K N - L|
  regCmL1_le_sqrt_var : ∀ K N, regCmL1ToMean K N ≤ Real.sqrt (regCmVar K N)
  regGsimExp_diff_le : ∀ K N c₀, 0 < c₀ → c₀ ≤ probSimple N →
    |regGsimExp K N - regCmExp K N| ≤ Real.sqrt (regCmVar K N / c₀)
  regGsimL1_le : ∀ K N c₀, 0 < c₀ → c₀ ≤ probSimple N →
    regGsimL1ToMean K N ≤ Real.sqrt (regCmVar K N / c₀)
  regCmVar_tendsto : ∀ K, Tendsto (regCmVar K) atTop (𝓝 0)
  cmProb_markov : ∀ N L u, 0 < u → cmProbErr N L u ≤ cmL1Err N L / u
  gsimProb_markov : ∀ N L u, 0 < u → gsimProbErr N L u ≤ gsimL1Err N L / u

/-- Unformalized paper-internal bridge (Section 7): finite-`β` limiting free-energy
convergence feeding into Theorem 1.2's zero-temperature reduction. -/
structure PaperZeroTempBridge (q : ℕ) where
  hq : 1 ≤ q
  phi : ℝ → ℝ
  obsL1Err : ℕ → ℝ → ℝ
  obsL1To : ℕ → ℝ → ℝ
  obsProbTo : ℕ → ℝ → ℝ → ℝ
  freeEnergyL1Err : ℕ → ℝ → ℝ
  phi_antitone : AntitoneOn phi (Set.Ioi (0 : ℝ))
  freeEnergy_tendsto : ∀ β > 0, Tendsto (fun N => freeEnergyL1Err N β) atTop (𝓝 0)
  squeeze_l1 : ∀ N β, 0 < β →
    obsL1Err N β ≤ freeEnergyL1Err N β + Real.log (q : ℝ) / β
  obsL1To_nonneg : ∀ N L, 0 ≤ obsL1To N L
  obsL1To_triangle : ∀ N β L, 0 < β → obsL1To N L ≤ obsL1Err N β + |phi β - L|
  obsProb_nonneg : ∀ N L u, 0 ≤ obsProbTo N L u
  obsProb_markov : ∀ N L u, 0 < u → obsProbTo N L u ≤ obsL1To N L / u
  phi_bddBelow : BddBelow (phi '' Set.Ioi (0 : ℝ))

end RegularMezardParisi
