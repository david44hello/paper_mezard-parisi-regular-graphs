-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import RegularMezardParisi.Defs.Interfaces
public import RegularMezardParisi.Proofs.ConcettiCore
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Proof of Proposition A.1 Reduction, Non-Vacuity Witness, and Supporting Transfer Reductions

Proves `prop_A1_concetti_bsde_equality_proved`, `nv_all_interfaces_proved`,
`prop_6_2_simple_hypergraph_transfer_proved`, and `thm_1_2_zero_temperature_reduction_proved`
from Lean's standard foundations alone.
-/

public section

open Filter
open scoped BigOperators Topology

namespace RegularMezardParisi

private lemma diracMass_hasFinitePosMean {d : ℕ} (hd : 1 ≤ d) :
    HasFinitePosMean (diracMass d) := by
  refine ⟨⟨fun k => by unfold diracMass; split_ifs <;> norm_num, ?_⟩, ?_, ?_⟩
  · have h : HasSum (fun k => if k = d then (1 : ℝ) else 0) 1 := by
      simpa using hasSum_ite_eq d (1 : ℝ)
    exact h
  · exact summable_of_ne_finset_zero (s := {d}) (fun k hk => by
      simp only [Finset.mem_singleton] at hk
      simp [diracMass, hk])
  · unfold degMean diracMass
    have h : (∑' k : ℕ, (k : ℝ) * if k = d then (1 : ℝ) else 0) = (d : ℝ) := by
      have hrew : (fun k : ℕ => (k : ℝ) * if k = d then (1 : ℝ) else 0) =
          (fun k : ℕ => if k = d then (d : ℝ) else 0) := by
        funext k; split_ifs with hk
        · subst hk; ring
        · ring
      rw [hrew, tsum_ite_eq]
    rw [h]
    exact_mod_cast hd

private lemma mpFunctional_bddBelow_of_spec {p q : ℕ} {ν : ℕ → ℝ} {E_B E_H : ℝ}
    (spec : TrialFamilySpec p q E_B E_H)
    (hp : 2 ≤ p) (hν : HasFinitePosMean ν) (_hB : 0 ≤ E_B) (_hH : 0 ≤ E_H) :
    ∃ M : ℝ, ∀ r : ℕ, ∀ t ∈ spec.trials r, M ≤ mpFunctional p ν t.1 t.2 := by
  rcases hν with ⟨⟨hν_nn, hν_sum⟩, hν_mean_sum, hν_mean_pos⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_nn : (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (by linarith) hp_pos.le
  refine ⟨Real.log (q : ℝ) - degMean ν * E_B - E_H - (degMean ν * ((p : ℝ) - 1) / (p : ℝ)) * E_B, ?_⟩
  intro r t ht
  have hlow : ∀ k : ℕ,
      ν k * (Real.log (q : ℝ) - (k : ℝ) * E_B - E_H) ≤ ν k * t.1 k := by
    intro k
    have hsb := spec.site_bound r t ht k
    have h1 : Real.log (q : ℝ) - (k : ℝ) * E_B - E_H ≤ t.1 k := by
      linarith [(abs_le.mp hsb).1]
    exact mul_le_mul_of_nonneg_left h1 (hν_nn k)
  have hsum_low : Summable (fun k : ℕ => ν k * (Real.log (q : ℝ) - (k : ℝ) * E_B - E_H)) := by
    have h1 : Summable (fun k : ℕ => ν k * (Real.log (q : ℝ) - E_H)) :=
      hν_sum.summable.mul_right _
    have h2 : Summable (fun k : ℕ => ((k : ℝ) * ν k) * E_B) := hν_mean_sum.mul_right E_B
    exact (h1.sub h2).congr (fun k => by ring)
  have hsum_site : Summable (fun k : ℕ => ν k * t.1 k) := by
    have hdom : Summable (fun k : ℕ => ν k * (|Real.log (q : ℝ)| + (k : ℝ) * E_B + E_H)) := by
      have h1 : Summable (fun k : ℕ => ν k * (|Real.log (q : ℝ)| + E_H)) :=
        hν_sum.summable.mul_right _
      have h2 : Summable (fun k : ℕ => ((k : ℝ) * ν k) * E_B) := hν_mean_sum.mul_right E_B
      exact (h1.add h2).congr (fun k => by ring)
    refine Summable.of_norm_bounded hdom (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hν_nn k)]
    have hsb := spec.site_bound r t ht k
    have ht_le : |t.1 k| ≤ |Real.log (q : ℝ)| + (k : ℝ) * E_B + E_H := by
      have htr : |t.1 k| - |Real.log (q : ℝ)| ≤ |t.1 k - Real.log (q : ℝ)| := abs_sub_abs_le_abs_sub _ _
      linarith
    exact mul_le_mul_of_nonneg_left ht_le (hν_nn k)
  have htsum_ge : Real.log (q : ℝ) - degMean ν * E_B - E_H ≤ ∑' k : ℕ, ν k * t.1 k := by
    have hts := hsum_low.tsum_le_tsum hlow hsum_site
    have hval : (∑' k : ℕ, ν k * (Real.log (q : ℝ) - (k : ℝ) * E_B - E_H)) =
        Real.log (q : ℝ) - degMean ν * E_B - E_H := by
      have h1 : HasSum (fun k : ℕ => ν k * (Real.log (q : ℝ) - E_H)) (1 * (Real.log (q : ℝ) - E_H)) :=
        hν_sum.mul_right _
      have h2 : HasSum (fun k : ℕ => ((k : ℝ) * ν k) * E_B) (degMean ν * E_B) :=
        hν_mean_sum.hasSum.mul_right E_B
      have h3 := (h1.sub h2).tsum_eq
      have hrew : (fun k : ℕ => ν k * (Real.log (q : ℝ) - (k : ℝ) * E_B - E_H)) =
          (fun k : ℕ => ν k * (Real.log (q : ℝ) - E_H) - ((k : ℝ) * ν k) * E_B) := by
        funext k; ring
      rw [hrew, h3]; ring
    linarith
  have hedge : (degMean ν * ((p : ℝ) - 1) / (p : ℝ)) * t.2 ≤
      (degMean ν * ((p : ℝ) - 1) / (p : ℝ)) * E_B := by
    have hcoef_nn : 0 ≤ degMean ν * ((p : ℝ) - 1) / (p : ℝ) := by
      rw [mul_div_assoc]; exact mul_nonneg hν_mean_pos.le hp1_nn
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (spec.edge_bound r t ht)) hcoef_nn
  unfold mpFunctional
  linarith

private lemma mpInfimum_le_trial {p q : ℕ} {ν : ℕ → ℝ} {E_B E_H : ℝ}
    (spec : TrialFamilySpec p q E_B E_H)
    (hp : 2 ≤ p) (hν : HasFinitePosMean ν) (hB : 0 ≤ E_B) (hH : 0 ≤ E_H)
    (r : ℕ) (t : (ℕ → ℝ) × ℝ) (ht : t ∈ spec.trials r) :
    mpInfimum p ν spec.trials ≤ mpFunctional p ν t.1 t.2 := by
  obtain ⟨M, hM⟩ := mpFunctional_bddBelow_of_spec spec hp hν hB hH
  have hbdd_r : ∀ r' : ℕ, BddBelow { v : ℝ | ∃ s ∈ spec.trials r', v = mpFunctional p ν s.1 s.2 } := by
    intro r'
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hM r' s hs
  have hbdd_all : BddBelow (Set.range (mpDepthInf p ν spec.trials)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨r', rfl⟩
    rcases spec.nonempty r' with ⟨s, hs⟩
    exact le_csInf ⟨mpFunctional p ν s.1 s.2, s, hs, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hM r' u hu)
  exact le_trans (ciInf_le hbdd_all r) (csInf_le (hbdd_r r) ⟨t, ht, rfl⟩)

private lemma exists_trial_lt_mpInfimum_add {p q : ℕ} {ν : ℕ → ℝ} {E_B E_H : ℝ}
    (spec : TrialFamilySpec p q E_B E_H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∃ t ∈ spec.trials r, mpFunctional p ν t.1 t.2 < mpInfimum p ν spec.trials + ε := by
  obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt (by linarith : mpInfimum p ν spec.trials < mpInfimum p ν spec.trials + ε / 2)
  have hne_r : { v : ℝ | ∃ s ∈ spec.trials r, v = mpFunctional p ν s.1 s.2 }.Nonempty := by
    rcases spec.nonempty r with ⟨s, hs⟩
    exact ⟨mpFunctional p ν s.1 s.2, s, hs, rfl⟩
  obtain ⟨v, ⟨t, ht, rfl⟩, hvt⟩ := exists_lt_of_csInf_lt hne_r (by linarith : mpDepthInf p ν spec.trials r < mpInfimum p ν spec.trials + ε)
  exact ⟨r, t, ht, hvt⟩

/-- Complete proof of `prop_A1_concetti_bsde_equality`. -/
theorem prop_A1_concetti_bsde_equality_proved
    {d : ℕ} {E_B E_H : ℝ} {spec : TrialFamilySpec 2 2 E_B E_H}
    {MagSpace : Type} {pNorm : MagSpace → (ℝ → ℝ) → ℝ}
    (hd : 3 ≤ d) (hB : 0 ≤ E_B) (hH : 0 ≤ E_H)
    (hCont : ConcettiSupCDFContinuityInput MagSpace pNorm)
    (hStep : PaperItoStepBridge d E_B E_H spec MagSpace pNorm) :
    sInf { v : ℝ | ∃ (m : MagSpace) (G : ℝ → ℝ), IsCDFOnUnit G ∧ v = pNorm m G } =
      mpInfimum 2 (diracMass d) spec.trials := by
  have hν : HasFinitePosMean (diracMass d) := diracMass_hasFinitePosMean (by omega)
  set S : Set ℝ := { v : ℝ | ∃ (m : MagSpace) (G : ℝ → ℝ), IsCDFOnUnit G ∧ v = pNorm m G }
  have hS_ne : S.Nonempty := by
    rcases spec.nonempty 0 with ⟨t, ht⟩
    rcases hStep.mp_eq_step 0 t ht with ⟨m, G, hG, _⟩
    exact ⟨pNorm m G, m, G, hG.1, rfl⟩
  have hlower_all : ∀ m : MagSpace, ∀ G : ℝ → ℝ, IsCDFOnUnit G →
      mpInfimum 2 (diracMass d) spec.trials ≤ pNorm m G := by
    intro m G hG
    have happrox := fun n : ℕ => prop_A1_concetti_factorization_and_sup_cdf_approx_proved.2 G n hG
    have hstep_ge : ∀ n : ℕ, mpInfimum 2 (diracMass d) spec.trials ≤ pNorm m (supCdfApprox G n) := by
      intro n
      rcases hStep.step_eq_mp m (supCdfApprox G n) (happrox n).1 with ⟨r, t, ht, hEq⟩
      rw [hEq]
      exact mpInfimum_le_trial spec (le_refl 2) hν hB hH r t ht
    have hcont : Tendsto (fun n => pNorm m (supCdfApprox G n)) atTop (𝓝 (pNorm m G)) := by
      apply hCont.sup_cdf_cont m G (fun n => supCdfApprox G n) hG (fun n => (happrox n).1.1)
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
      refine ⟨N₀, fun n hn t ht => ?_⟩
      have h1 := (happrox n).2 t ht
      have hn2 : 2 / ε < (n : ℝ) + 2 := by
        have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : 2 / ((n : ℝ) + 2) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hε).mp hn2
        linarith
      exact le_trans h1 h2
    exact ge_of_tendsto hcont (Eventually.of_forall hstep_ge)
  have hS_bdd : BddBelow S := by
    refine ⟨mpInfimum 2 (diracMass d) spec.trials, ?_⟩
    rintro _ ⟨m, G, hG, rfl⟩
    exact hlower_all m G hG
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, t, ht, hlt⟩ := exists_trial_lt_mpInfimum_add spec hε
    rcases hStep.mp_eq_step r t ht with ⟨m, G, hG, hEq⟩
    have hmem : pNorm m G ∈ S := ⟨m, G, hG.1, rfl⟩
    exact le_trans (csInf_le hS_bdd hmem) (by linarith)
  · exact le_csInf hS_ne (by rintro _ ⟨m, G, hG, rfl⟩; exact hlower_all m G hG)

/-- Complete proof of `nv_all_interfaces`. -/
theorem nv_all_interfaces_proved :
    ∃ (E_B E_H : ℝ) (spec : TrialFamilySpec 2 2 E_B E_H)
      (probS maxCut maxBis bisGap : ℕ → ℝ)
      (MagSpace : Type) (pNorm : MagSpace → (ℝ → ℝ) → ℝ),
      Nonempty (SimplicityPositivityInput probS) ∧
      Nonempty (AL26BisectionParityInput maxCut maxBis bisGap) ∧
      Nonempty (ConcettiSupCDFContinuityInput MagSpace pNorm) ∧
      Nonempty (PaperItoStepBridge 3 E_B E_H spec MagSpace pNorm) ∧
      Nonempty (PaperRegularizedPressureBridge 2 2 (diracMass 3) E_B E_H spec) ∧
      Nonempty (PaperZeroTempBridge 2) := by
  let t₀ : (ℕ → ℝ) × ℝ := (fun _ => Real.log 2, 0)
  let spec : TrialFamilySpec 2 2 0 0 := {
    trials := fun _ => {t₀}
    nonempty := fun _ => ⟨t₀, rfl⟩
    mono := fun _ => Set.Subset.rfl
    site_bound := fun _ _ ht _ => by rw [ht]; simp [t₀]
    site_lip := fun _ _ ht _ _ => by rw [ht]; simp [t₀]
    edge_bound := fun _ _ ht => by rw [ht]; simp [t₀]
  }
  have hmp_val : mpFunctional 2 (diracMass 3) t₀.1 t₀.2 = Real.log 2 := by
    unfold mpFunctional diracMass
    have h1 : (∑' k : ℕ, (if k = 3 then (1 : ℝ) else 0) * t₀.1 k) = Real.log 2 := by
      have hrew : (fun k : ℕ => (if k = 3 then (1 : ℝ) else 0) * t₀.1 k) =
          (fun k : ℕ => if k = 3 then Real.log 2 else 0) := by
        funext k; split_ifs <;> simp [t₀]
      rw [hrew, tsum_ite_eq]
    rw [h1]; simp [t₀]
  have hinf_val : mpInfimum 2 (diracMass 3) spec.trials = Real.log 2 := by
    have hdepth : ∀ r : ℕ, mpDepthInf 2 (diracMass 3) spec.trials r = Real.log 2 := by
      intro r
      have hset : { v : ℝ | ∃ t ∈ spec.trials r, v = mpFunctional 2 (diracMass 3) t.1 t.2 } =
          {Real.log 2} := by
        ext v; simp [spec, hmp_val]
      rw [mpDepthInf, hset, csInf_singleton]
    simp [mpInfimum, hdepth]
  refine ⟨0, 0, spec, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, Unit, fun _ _ => Real.log 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{ c₀ := 1, hc₀_pos := one_pos, eventually_ge := ⟨0, fun _ _ => le_rfl⟩ }⟩
  · exact ⟨{
      gap_nonneg := fun _ => le_rfl
      gap_eq_diff := fun _ => by norm_num
      gap_tendsto := tendsto_const_nhds
    }⟩
  · exact ⟨{ sup_cdf_cont := fun _ _ _ _ _ _ => tendsto_const_nhds }⟩
  · exact ⟨{
      step_eq_mp := fun _ _ _ => ⟨0, t₀, rfl, hmp_val.symm⟩
      mp_eq_step := fun _ _ ht => ⟨(), supCdfApprox (fun _ => 1) 1,
        (prop_A1_concetti_factorization_and_sup_cdf_approx_proved.2 (fun _ => 1) 1
          ⟨fun _ _ _ _ _ => le_rfl, fun _ _ => ⟨zero_le_one, le_rfl⟩, rfl,
            fun _ _ => continuousWithinAt_const⟩).1,
        by rw [ht, hmp_val]⟩
    }⟩
  · exact ⟨{
      cmExp := fun _ => Real.log 2
      gsimExp := fun _ => Real.log 2
      cmL1Err := fun _ L => |Real.log 2 - L|
      gsimL1Err := fun _ L => |Real.log 2 - L|
      cmProbErr := fun _ _ _ => 0
      gsimProbErr := fun _ _ _ => 0
      probSimple := fun _ => 1
      regCmExp := fun _ _ => Real.log 2
      regGsimExp := fun _ _ => Real.log 2
      regCmVar := fun _ _ => 0
      regCmL1ToMean := fun _ _ => 0
      regGsimL1ToMean := fun _ _ => 0
      regTarget := fun _ => Real.log 2
      regGap := fun _ => 0
      cmL1_nonneg := fun _ _ => abs_nonneg _
      gsimL1_nonneg := fun _ _ => abs_nonneg _
      cmProb_nonneg := fun _ _ _ => le_rfl
      gsimProb_nonneg := fun _ _ _ => le_rfl
      regVar_nonneg := fun _ _ => le_rfl
      regGap_tendsto := tendsto_const_nhds
      regTarget_tendsto := by rw [hinf_val]; exact tendsto_const_nhds
      regCmExp_tendsto := fun _ => tendsto_const_nhds
      cmExp_approx := fun _ _ => by simp
      gsimExp_approx := fun _ _ => by simp
      cmL1_triangle := fun _ _ _ => by simp
      gsimL1_triangle := fun _ _ _ => by simp
      regCmL1_le_sqrt_var := fun _ _ => by simp
      regGsimExp_diff_le := fun _ _ _ _ _ => by simp
      regGsimL1_le := fun _ _ _ _ _ => by simp
      regCmVar_tendsto := fun _ => tendsto_const_nhds
      cmProb_markov := fun _ _ u hu => div_nonneg (abs_nonneg _) hu.le
      gsimProb_markov := fun _ _ u hu => div_nonneg (abs_nonneg _) hu.le
    }⟩
  · exact ⟨{
      hq := by decide
      phi := fun _ => 0
      obsL1Err := fun _ _ => 0
      obsL1To := fun _ L => |L|
      obsProbTo := fun _ _ _ => 0
      freeEnergyL1Err := fun _ _ => 0
      phi_antitone := fun _ _ _ _ _ => le_rfl
      freeEnergy_tendsto := fun _ _ => tendsto_const_nhds
      squeeze_l1 := fun _ β hβ => by
        have : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
        simpa using div_nonneg this hβ.le
      obsL1To_nonneg := fun _ _ => abs_nonneg _
      obsL1To_triangle := fun _ _ L _ => by simp
      obsProb_nonneg := fun _ _ _ => le_rfl
      obsProb_markov := fun _ L u hu => div_nonneg (abs_nonneg L) hu.le
      phi_bddBelow := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
    }⟩

/-- Complete proof of `prop_6_2_simple_hypergraph_transfer`. -/
theorem prop_6_2_simple_hypergraph_transfer_proved
    {p q : ℕ} {ν : ℕ → ℝ} {E_B E_H : ℝ} {spec : TrialFamilySpec p q E_B E_H}
    (sys : PaperRegularizedPressureBridge p q ν E_B E_H spec)
    (hSimple : SimplicityPositivityInput sys.probSimple) :
    let L := mpInfimum p ν spec.trials
    Tendsto sys.cmExp atTop (𝓝 L) ∧
    Tendsto sys.gsimExp atTop (𝓝 L) ∧
    Tendsto (fun N => sys.cmL1Err N L) atTop (𝓝 0) ∧
    Tendsto (fun N => sys.gsimL1Err N L) atTop (𝓝 0) ∧
    (∀ u > 0, Tendsto (fun N => sys.cmProbErr N L u) atTop (𝓝 0)) ∧
    (∀ u > 0, Tendsto (fun N => sys.gsimProbErr N L u) atTop (𝓝 0)) := by
  dsimp only
  set L := mpInfimum p ν spec.trials
  have hcmExp : Tendsto sys.cmExp atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp sys.regGap_tendsto (ε / 3) (by linarith) with ⟨K₁, hK₁⟩
    rcases Metric.tendsto_atTop.mp sys.regTarget_tendsto (ε / 3) (by linarith) with ⟨K₂, hK₂⟩
    set K := max K₁ K₂
    have hgapK : sys.regGap K < ε / 3 := by
      have hg := hK₁ K (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hg
      exact lt_of_le_of_lt (le_abs_self _) hg
    have htargK : |sys.regTarget K - L| < ε / 3 := by
      simpa [Real.dist_eq] using hK₂ K (le_max_right _ _)
    rcases Metric.tendsto_atTop.mp (sys.regCmExp_tendsto K) (ε / 3) (by linarith) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have hreg := hN₀ N hN
    rw [Real.dist_eq] at hreg ⊢
    have happrox := sys.cmExp_approx K N
    calc |sys.cmExp N - L|
        = |(sys.cmExp N - sys.regCmExp K N) + (sys.regCmExp K N - sys.regTarget K) +
            (sys.regTarget K - L)| := by ring_nf
      _ ≤ |sys.cmExp N - sys.regCmExp K N| + |sys.regCmExp K N - sys.regTarget K| +
            |sys.regTarget K - L| := by
          have ha := abs_add_le ((sys.cmExp N - sys.regCmExp K N) + (sys.regCmExp K N - sys.regTarget K))
            (sys.regTarget K - L)
          have hb := abs_add_le (sys.cmExp N - sys.regCmExp K N) (sys.regCmExp K N - sys.regTarget K)
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hgsimExp : Tendsto sys.gsimExp atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp sys.regGap_tendsto (ε / 4) (by linarith) with ⟨K₁, hK₁⟩
    rcases Metric.tendsto_atTop.mp sys.regTarget_tendsto (ε / 4) (by linarith) with ⟨K₂, hK₂⟩
    set K := max K₁ K₂
    have hgapK : sys.regGap K < ε / 4 := by
      have hg := hK₁ K (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hg
      exact lt_of_le_of_lt (le_abs_self _) hg
    have htargK : |sys.regTarget K - L| < ε / 4 := by
      simpa [Real.dist_eq] using hK₂ K (le_max_right _ _)
    rcases Metric.tendsto_atTop.mp (sys.regCmExp_tendsto K) (ε / 4) (by linarith) with ⟨N₁, hN₁⟩
    rcases hSimple.eventually_ge with ⟨N₂, hN₂⟩
    have hsqrt_t : Tendsto (fun N => Real.sqrt (sys.regCmVar K N / hSimple.c₀)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N => sys.regCmVar K N / hSimple.c₀) atTop (𝓝 (0 / hSimple.c₀)) :=
        (sys.regCmVar_tendsto K).div_const hSimple.c₀
      rw [zero_div] at hdiv
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv
      simpa [Function.comp_def] using hcomp
    rcases Metric.tendsto_atTop.mp hsqrt_t (ε / 4) (by linarith) with ⟨N₃, hN₃⟩
    refine ⟨max (max N₁ N₂) N₃, fun N hN => ?_⟩
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    have h3 := hN₃ N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq] at h1 ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    have hdiff := sys.regGsimExp_diff_le K N hSimple.c₀ hSimple.hc₀_pos h2
    have happrox := sys.gsimExp_approx K N
    calc |sys.gsimExp N - L|
        = |(sys.gsimExp N - sys.regGsimExp K N) + (sys.regGsimExp K N - sys.regCmExp K N) +
            (sys.regCmExp K N - sys.regTarget K) + (sys.regTarget K - L)| := by ring_nf
      _ ≤ |sys.gsimExp N - sys.regGsimExp K N| + |sys.regGsimExp K N - sys.regCmExp K N| +
            |sys.regCmExp K N - sys.regTarget K| + |sys.regTarget K - L| := by
          have ha := abs_add_le ((sys.gsimExp N - sys.regGsimExp K N) +
            (sys.regGsimExp K N - sys.regCmExp K N) + (sys.regCmExp K N - sys.regTarget K))
            (sys.regTarget K - L)
          have hb := abs_add_le ((sys.gsimExp N - sys.regGsimExp K N) +
            (sys.regGsimExp K N - sys.regCmExp K N)) (sys.regCmExp K N - sys.regTarget K)
          have hc := abs_add_le (sys.gsimExp N - sys.regGsimExp K N)
            (sys.regGsimExp K N - sys.regCmExp K N)
          linarith
      _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
      _ = ε := by ring
  have hcmL1 : Tendsto (fun N => sys.cmL1Err N L) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp sys.regGap_tendsto (ε / 4) (by linarith) with ⟨K₁, hK₁⟩
    rcases Metric.tendsto_atTop.mp sys.regTarget_tendsto (ε / 4) (by linarith) with ⟨K₂, hK₂⟩
    set K := max K₁ K₂
    have hgapK : sys.regGap K < ε / 4 := by
      have hg := hK₁ K (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hg
      exact lt_of_le_of_lt (le_abs_self _) hg
    have htargK : |sys.regTarget K - L| < ε / 4 := by
      simpa [Real.dist_eq] using hK₂ K (le_max_right _ _)
    rcases Metric.tendsto_atTop.mp (sys.regCmExp_tendsto K) (ε / 4) (by linarith) with ⟨N₁, hN₁⟩
    have hsqrt_t : Tendsto (fun N => Real.sqrt (sys.regCmVar K N)) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp (sys.regCmVar_tendsto K)
      simpa [Function.comp_def] using hcomp
    rcases Metric.tendsto_atTop.mp hsqrt_t (ε / 4) (by linarith) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
    have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sys.cmL1_nonneg N L)]
    have htri := sys.cmL1_triangle K N L
    have hvar := sys.regCmL1_le_sqrt_var K N
    have hcmL : |sys.regCmExp K N - L| ≤ |sys.regCmExp K N - sys.regTarget K| + |sys.regTarget K - L| := by
      simpa [sub_add_sub_cancel] using abs_add_le (sys.regCmExp K N - sys.regTarget K) (sys.regTarget K - L)
    linarith
  have hgsimL1 : Tendsto (fun N => sys.gsimL1Err N L) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp sys.regGap_tendsto (ε / 4) (by linarith) with ⟨K₁, hK₁⟩
    rcases Metric.tendsto_atTop.mp sys.regTarget_tendsto (ε / 4) (by linarith) with ⟨K₂, hK₂⟩
    set K := max K₁ K₂
    have hgapK : sys.regGap K < ε / 4 := by
      have hg := hK₁ K (le_max_left _ _)
      rw [Real.dist_eq, sub_zero] at hg
      exact lt_of_le_of_lt (le_abs_self _) hg
    have htargK : |sys.regTarget K - L| < ε / 4 := by
      simpa [Real.dist_eq] using hK₂ K (le_max_right _ _)
    rcases Metric.tendsto_atTop.mp (sys.regCmExp_tendsto K) (ε / 4) (by linarith) with ⟨N₁, hN₁⟩
    rcases hSimple.eventually_ge with ⟨N₂, hN₂⟩
    have hsqrt_t : Tendsto (fun N => Real.sqrt (sys.regCmVar K N / hSimple.c₀)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N => sys.regCmVar K N / hSimple.c₀) atTop (𝓝 (0 / hSimple.c₀)) :=
        (sys.regCmVar_tendsto K).div_const hSimple.c₀
      rw [zero_div] at hdiv
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv
      simpa [Function.comp_def] using hcomp
    rcases Metric.tendsto_atTop.mp hsqrt_t (ε / 4) (by linarith) with ⟨N₃, hN₃⟩
    refine ⟨max (max N₁ N₂) N₃, fun N hN => ?_⟩
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    have h3 := hN₃ N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sys.gsimL1_nonneg N L)]
    have htri := sys.gsimL1_triangle K N L
    have hvar := sys.regGsimL1_le K N hSimple.c₀ hSimple.hc₀_pos h2
    have hcmL : |sys.regCmExp K N - L| ≤ |sys.regCmExp K N - sys.regTarget K| + |sys.regTarget K - L| := by
      simpa [sub_add_sub_cancel] using abs_add_le (sys.regCmExp K N - sys.regTarget K) (sys.regTarget K - L)
    linarith
  have hcmProb : ∀ u > 0, Tendsto (fun N => sys.cmProbErr N L u) atTop (𝓝 0) := by
    intro u hu
    refine squeeze_zero (fun N => sys.cmProb_nonneg N L u)
      (fun N => sys.cmProb_markov N L u hu) ?_
    simpa [zero_div] using hcmL1.div_const u
  have hgsimProb : ∀ u > 0, Tendsto (fun N => sys.gsimProbErr N L u) atTop (𝓝 0) := by
    intro u hu
    refine squeeze_zero (fun N => sys.gsimProb_nonneg N L u)
      (fun N => sys.gsimProb_markov N L u hu) ?_
    simpa [zero_div] using hgsimL1.div_const u
  exact ⟨hcmExp, hgsimExp, hcmL1, hgsimL1, hcmProb, hgsimProb⟩

/-- Complete proof of `thm_1_2_zero_temperature_reduction`. -/
theorem thm_1_2_zero_temperature_reduction_proved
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
    (∀ u > 0, Tendsto (fun N => maxBisProbTo N u) atTop (𝓝 0)) := by
  dsimp only
  set L := sInf (obs.phi '' Set.Ioi (0 : ℝ))
  have hne : (obs.phi '' Set.Ioi (0 : ℝ)).Nonempty := ⟨obs.phi 1, 1, one_pos, rfl⟩
  have hphi_t : Tendsto obs.phi atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y, ⟨β₀, hβ₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
    refine ⟨β₀, fun β hβ => ?_⟩
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀ hβ
    have hge : L ≤ obs.phi β := csInf_le obs.phi_bddBelow ⟨β, hβ_pos, rfl⟩
    have hle : obs.phi β ≤ obs.phi β₀ := obs.phi_antitone hβ₀ hβ_pos hβ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hobsL1 : Tendsto (fun N => obs.obsL1To N L) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hphi_t (ε / 3) (by linarith) with ⟨β₁, hβ₁⟩
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast obs.hq
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
    set β : ℝ := max (max β₁ 1) (3 * (Real.log (q : ℝ) + 1) / ε)
    have hβ_pos : 0 < β := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_left _ _))
    have hβ_ge1 : β₁ ≤ β := le_trans (le_max_left _ _) (le_max_left _ _)
    have hphi_close : |obs.phi β - L| < ε / 3 := by
      simpa [Real.dist_eq] using hβ₁ β hβ_ge1
    have hlog_small : Real.log (q : ℝ) / β < ε / 3 := by
      have hβ_ge2 : 3 * (Real.log (q : ℝ) + 1) / ε ≤ β := le_max_right _ _
      rw [div_lt_iff₀ hβ_pos]
      have hmul := (div_le_iff₀ hε).mp hβ_ge2
      linarith
    rcases Metric.tendsto_atTop.mp (obs.freeEnergy_tendsto β hβ_pos) (ε / 3) (by linarith) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have hf := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at hf
    have hf_le : obs.freeEnergyL1Err N β < ε / 3 := lt_of_le_of_lt (le_abs_self _) hf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (obs.obsL1To_nonneg N L)]
    have htri := obs.obsL1To_triangle N β L hβ_pos
    have hsq := obs.squeeze_l1 N β hβ_pos
    linarith
  have hobsProb : ∀ u > 0, Tendsto (fun N => obs.obsProbTo N L u) atTop (𝓝 0) := by
    intro u hu
    refine squeeze_zero (fun N => obs.obsProb_nonneg N L u)
      (fun N => obs.obsProb_markov N L u hu) ?_
    simpa [zero_div] using hobsL1.div_const u
  have hbisL1 : Tendsto maxBisL1To atTop (𝓝 0) := by
    refine squeeze_zero hBisNonneg hBisTri ?_
    simpa using hobsL1.add hAL.gap_tendsto
  have hbisProb : ∀ u > 0, Tendsto (fun N => maxBisProbTo N u) atTop (𝓝 0) := by
    intro u hu
    refine squeeze_zero (fun N => hBisProbNonneg N u)
      (fun N => hBisProbMarkov N u hu) ?_
    simpa [zero_div] using hbisL1.div_const u
  exact ⟨hphi_t, hobsL1, hobsProb, hbisL1, hbisProb⟩

end RegularMezardParisi
