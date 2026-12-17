-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

open ProbabilityTheory

private theorem step_mgf (p : ℕ) (lam : ℝ) (hp : 2 ≤ p) :
    (1 / (p : ℝ)) * (1 - (p : ℝ)) + (1 - 1 / (p : ℝ)) * 1 = 0 ∧
    (1 / (p : ℝ)) * Real.exp (lam * (1 - (p : ℝ))) + (1 - 1 / (p : ℝ)) * Real.exp lam ≤
      Real.exp (lam ^ 2 * (p : ℝ) ^ 2 / 8) := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : 0 < (p:ℝ) := by linarith
  have hmean : (1/(p:ℝ)) * (1-p) + (1-1/(p:ℝ)) * 1 = 0 := by field_simp; ring
  refine ⟨hmean, ?_⟩
  let a : Set.Icc (0:ℝ) 1 := ⟨1/(p:ℝ), by
    exact ⟨by positivity, (div_le_one hp0).mpr hp'⟩⟩
  let μ := bernoulliMeasure true false a
  let X (b : Bool) : ℝ := if b then 1-p else 1
  have hX : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hbd : ∀ᵐ b ∂μ, X b ∈ Set.Icc (1-(p:ℝ)) 1 := by
    filter_upwards with b
    cases b <;> simp [X]
  have hz : ∫ b, X b ∂μ = 0 := by
    unfold μ
    rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
    exact hmean
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX hbd hz).mgf_le lam
  unfold mgf μ at h
  rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul] at h
  have hn : 1-(1-(p:ℝ)) = p := by ring
  simp only [X, a, Bool.false_eq_true, ite_true, ite_false, mul_one, hn, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ _)] at h
  rw [show lam^2 * (p:ℝ)^2 / 8 = ((p:ℝ)/2)^2 * lam^2 / 2 by ring]
  exact h

private noncomputable def stepValue (p : ℕ) (b : Bool) : ℝ := if b then 1-(p:ℝ) else 1
private noncomputable def mass (p : ℕ) (b : Bool) : ℝ :=
  if b then 1/(p:ℝ) else 1-1/(p:ℝ)

private noncomputable def pathMass {T : ℕ} (p : ℕ) (ω : Fin T → Bool) : ℝ :=
  ∏ i, mass p (ω i)

private noncomputable def pathSum {T : ℕ} (p : ℕ) (ω : Fin T → Bool) (t : ℕ) : ℝ :=
  ∑ i : Fin T, if i.val < t then stepValue p (ω i) else 0

private theorem mass_nn {p : ℕ} (hp : 2 ≤ p) (b : Bool) : 0 ≤ mass p b := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h' : 0 < (p:ℝ) := by linarith
  cases b
  · exact sub_nonneg.mpr ((div_le_one h').mpr h)
  · exact one_div_nonneg.mpr h'.le

private theorem mass_sum (p T : ℕ) : (∑ ω : Fin T → Bool, pathMass p ω) = 1 := by
  unfold pathMass
  rw [← Fintype.prod_sum (fun _ : Fin T => mass p)]
  have h : ∑ b : Bool, mass p b = 1 := by simp [mass]
  simp only [h, prod_const_one]

private theorem path_cons {T : ℕ} (p : ℕ) (b : Bool) (ω : Fin T → Bool) (t : ℕ) :
    pathSum p (Fin.cons b ω) (t+1) = stepValue p b + pathSum p ω t := by
  simp [pathSum, Fin.sum_univ_succ]

/- Condition on the first toss. A nonpositive barrier is already hit at
time zero. Otherwise the remaining path has the same law and a translated
barrier. This gives the maximal inequality by induction on the horizon. -/
private theorem walk_max (p : ℕ) (hp : 2 ≤ p) (lam z : ℝ) (T : ℕ) :
    (∑ ω : Fin T → Bool,
      if ∃ t ≤ T, z ≤ lam * pathSum p ω t then pathMass p ω else 0) ≤
      Real.exp (T * (lam^2*(p:ℝ)^2/8) - z) := by
  classical
  induction T generalizing z with
  | zero =>
    by_cases hz : z ≤ 0
    · simp [pathSum, pathMass, hz]
    · simp [pathSum, hz, (Real.exp_pos _).le]
  | succ T ih =>
    by_cases hz : z ≤ 0
    · have hit (ω : Fin (T+1) → Bool) : ∃ t ≤ T+1, z ≤ lam * pathSum p ω t :=
        ⟨0, Nat.zero_le _, by simpa [pathSum] using hz⟩
      have hgate (ω : Fin (T+1) → Bool) :
          (if ∃ t ≤ T+1, z ≤ lam * pathSum p ω t then pathMass p ω else 0) = pathMass p ω :=
        by simp [hit ω]
      simp_rw [hgate]
      rw [mass_sum, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (hz.trans (by positivity))
    have he (b : Bool) (ω : Fin T → Bool) :
        (∃ t ≤ T+1, z ≤ lam * pathSum p (Fin.cons b ω) t) ↔
        (∃ t ≤ T, z - lam * stepValue p b ≤ lam * pathSum p ω t) := by
      constructor
      · rintro ⟨_ | t, ht, h⟩
        · exact False.elim (hz (by simpa [pathSum] using h))
        · rw [path_cons, mul_add] at h
          exact ⟨t, Nat.le_of_succ_le_succ ht, by linarith⟩
      · rintro ⟨t, ht, h⟩
        refine ⟨t+1, Nat.succ_le_succ ht, ?_⟩
        rw [path_cons, mul_add]
        linarith
    let c := lam^2*(p:ℝ)^2/8
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=T) (fun _ => Bool)), Fintype.sum_prod_type]
    calc
      _ ≤ ∑ b : Bool, mass p b * Real.exp (T*c - (z - lam * stepValue p b)) := by
        apply sum_le_sum
        intro b _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (z - lam * stepValue p b)) (mass_nn hp b))
        rw [mul_sum]
        apply sum_le_sum
        intro ω _
        change (if ∃ t ≤ T+1, z ≤ lam * pathSum p (Fin.cons b ω) t
          then pathMass p (Fin.cons b ω) else 0) ≤ _
        have hm : pathMass p (Fin.cons b ω) = mass p b * pathMass p ω := by
          simp [pathMass, Fin.prod_univ_succ]
        simp only [he, hm, mul_ite, mul_zero, le_refl]
      _ = Real.exp (T*c-z) *
          (∑ b : Bool, mass p b * Real.exp (lam * stepValue p b)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        rw [show (T:ℝ)*c-(z-lam*stepValue p b) = T*c-z + lam*stepValue p b by ring,
          Real.exp_add, mul_left_comm]
      _ ≤ Real.exp (T*c-z) * Real.exp c := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa [Fintype.sum_bool, mass, stepValue, c, add_comm] using (step_mgf p lam hp).2
      _ = _ := by
        rw [← Real.exp_add, Nat.cast_succ]
        unfold c
        congr 1
        ring

theorem thm_2_4_brw_stopping_and_upper_bound_proved :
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
        2 * B * ((p : ℝ) - 1) * (D_N : ℝ) / (L : ℝ)) := by
  refine ⟨step_mgf, ?_, ?_⟩
  · intro p T L hp hT hL
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
    have hT' : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
    let a := 2 * L / ((p:ℝ)^2 * T)
    let z := a * (L/2)
    have ha : 0 < a := by unfold a; positivity
    have one := walk_max p hp a z T
    have two := walk_max p hp (-a) z T
    have ex : T * (a^2 * (p:ℝ)^2 / 8) - z = -(L^2)/(2*(p:ℝ)^2*T) := by
      unfold z a
      field_simp
      ring
    rw [ex] at one
    rw [neg_sq, ex] at two
    rw [two_mul]
    refine le_trans ?_ (add_le_add one two)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro ω _
    have hnn : 0 ≤ pathMass p ω := prod_nonneg fun _ _ => mass_nn hp _
    change (if ∃ t ≤ T, L/2 ≤ |pathSum p ω t| then pathMass p ω else 0) ≤ _
    split
    next h =>
      obtain ⟨t, ht, hw⟩ := h
      rcases le_abs.mp hw with h | h
      · have hit : ∃ i ≤ T, z ≤ a * pathSum p ω i :=
          ⟨t, ht, mul_le_mul_of_nonneg_left h ha.le⟩
        rw [ite_eq_left hit]
        exact le_add_of_nonneg_right (by split <;> first | exact hnn | exact le_rfl)
      · have hit : ∃ i ≤ T, z ≤ -a * pathSum p ω i :=
          ⟨t, ht, by rw [neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left h ha.le⟩
        rw [ite_eq_left hit]
        exact le_add_of_nonneg_left (by split <;> first | exact hnn | exact le_rfl)
    next => exact add_nonneg (by split <;> first | exact hnn | exact le_rfl) (by split <;> first | exact hnn | exact le_rfl)
  · intro p D L B Φ F G τ q hp hL hLD hB hq _ T hτ hτT hb hΦ h
    have ht : (T:ℝ) = D - (L:ℝ) := Nat.cast_sub hLD
    have hTD : (T:ℝ) ≤ D := by linarith [Nat.cast_nonneg (α:=ℝ) L]
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hp0 : 0 < (p:ℝ) := by linarith
    have hcoeff : ((p:ℝ)-1)/p * Φ ≤ B := by
      exact (mul_le_mul_of_nonneg_left (abs_le.mp hΦ).2
        (div_nonneg (by linarith) hp0.le)).trans
        (mul_le_of_le_one_left hB ((div_le_one hp0).mpr (by linarith)))
    have hgap : (D:ℝ)-τ ≤ L+D*q := by
      linarith only [ht, hb, mul_le_mul_of_nonneg_right hTD hq]
    have hrem : 2*B*((p:ℝ)-1)*T/L ≤ 2*B*((p:ℝ)-1)*D/L := by
      have hn : 0 ≤ (p:ℝ)-1 := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTD (by positivity))
        (Nat.cast_nonneg _)
    linarith only [h, hrem, mul_le_mul_of_nonneg_left hgap hB,
      mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr (hτT.trans hTD))]

end RegularMezardParisi
