-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Fin

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

private theorem harmonic_tail {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin n, ((n - i.val : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin n, if i.val ≤ j.val then w j ^ 2 else 0) ≤
    (1 + Real.log n) * ∑ j, w j ^ 2 := by
  have hr : (∑ i : Fin n, ((n - i.val : ℕ) : ℝ)⁻¹) = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    apply sum_bij (fun i _ => n - i.val)
    · intro i _
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ he
      exact Fin.ext (by omega)
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
      exact ⟨⟨n-j, by omega⟩, mem_univ _, Nat.sub_sub_self hj₂⟩
    · intro i _
      rw [Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ ∑ i : Fin n, ((n-i.val : ℕ) : ℝ)⁻¹ * ∑ j, (w j)^2 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun j _ => by split <;> simp [sq_nonneg]
    _ ≤ _ := by
      rw [← sum_mul, hr]
      exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log n) (by positivity)

private theorem tail_sq {n : ℕ} (w : Fin n → ℝ) (t : Fin n) :
    tailAvg w t ^ 2 ≤ ((n-t.val : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin n, if t.val ≤ j.val then (w j)^2 else 0 := by
  have hset : univ.filter (fun j : Fin n => t.val ≤ j.val) = Ici t := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]
  have hpos : 0 < ((n-t.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := sq_sum_le_card_mul_sum_sq (s := Ici t) (f := w)
  rw [Fin.card_Ici] at hc
  unfold tailAvg
  rw [← sum_filter, ← sum_filter, hset, inv_mul_eq_div, inv_mul_eq_div, div_pow]
  exact (div_le_div_iff₀ (pow_pos hpos 2) hpos).mpr (by
    convert mul_le_mul_of_nonneg_right hc hpos.le using 1
    ring)

private theorem weighted_log_limit (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : r < 1) :
    Tendsto (fun n : ℕ => (2 + Real.log ((d*n:ℕ):ℝ)) * (n:ℝ)^r / n)
      atTop (𝓝 0) := by
  have hs := sub_pos.mpr hr
  have h := ((tendsto_rpow_neg_atTop hs).const_mul (2 + Real.log d)).add
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  rw [mul_zero, add_zero] at h
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hd.ne') hn'.ne',
    Real.rpow_neg hn'.le, Real.rpow_sub hn', Real.rpow_one, inv_div, div_div_eq_mul_div]
  ring

private theorem decay_ratio (c : ℝ) (hc : 0 < c) (lam : ℕ → ℝ)
    (hl : ∀ N : ℕ, 1 ≤ N → (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ lam N) :
    Tendsto (fun N : ℕ =>
      Real.sqrt (N:ℝ) / ((N:ℝ)^(-(1:ℝ)/8) * c * lam N)) atTop (𝓝 0) := by
  have hlm : Tendsto (fun N : ℕ => (N:ℝ)^(-(1:ℝ)/8)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/8 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := hlm.const_mul (2/c)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hp : 0 < lam n := lt_of_lt_of_le (by positivity) (hl n hn)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hp : 0 < lam n := lt_of_lt_of_le (by positivity) (hl n hn)
    apply (div_le_iff₀ (by positivity)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hl n hn) (by positivity)) (by positivity))
    rw [Real.sqrt_eq_rpow]
    have eq : (n:ℝ)^(-(1:ℝ)/8) * (n:ℝ)^(-(1:ℝ)/8) * (n:ℝ)^((3:ℝ)/4) =
        (n:ℝ)^((1:ℝ)/2) := by
      rw [← Real.rpow_add hnn, ← Real.rpow_add hnn]
      norm_num
    rw [← eq]
    exact le_of_eq (by field_simp)

theorem lem_4_1_permutation_doob_martingale_variance_proved :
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
        atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n w Δ B _ hB hw hΔ
    have ht := harmonic_tail w
    refine ⟨ht, ?_⟩
    let L := Real.log 3
    have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
    have hs : (∑ t, tailAvg w t ^ 2) ≤ (1 + Real.log n) * ∑ t, w t ^ 2 :=
      (sum_le_sum (fun t _ => tail_sq w t)).trans ht
    calc
      _ ≤ ∑ t, (48 * B ^ 2 + 3 * L ^ 2 * ((w t)^2 + (tailAvg w t)^2)) := by
        apply sum_le_sum
        intro t _
        have ht' : 0 ≤ tailAvg w t := by
          unfold tailAvg
          exact mul_nonneg (by positivity) (sum_nonneg fun i _ => by split; exact hw i; exact le_rfl)
        have he : |Δ t| ≤ 4 * B + L * w t + L * tailAvg w t := hΔ t
        apply (sq_le_sq.mpr (he.trans (le_abs_self _))).trans
        nlinarith only [sq_nonneg (4*B - L*w t), sq_nonneg (4*B - L*tailAvg w t),
          sq_nonneg (L*w t - L*tailAvg w t)]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
          ← mul_sum, sum_add_distrib]
        change _ ≤ 48 * B ^ 2 * n + 3 * L ^ 2 * (2 + Real.log n) * ∑ t, w t ^ 2
        linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg L)]
  · intro d ε hd _
    have hd' : 0 < d := by omega
    have h := (weighted_log_limit d hd' (3/4) (by norm_num)).add
      ((weighted_log_limit d hd' (1/2) (by norm_num)).const_mul (3 * ε⁻¹))
    rw [mul_zero, add_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  · intro c len C lam hc _ _ hl
    have hρ : Tendsto (fun N : ℕ => (N:ℝ)^(-(1:ℝ)/8)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/8 by norm_num)).comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [zero_div, add_zero, mul_zero] using
      ((decay_ratio c hc lam hl).add (hρ.div_const len)).const_mul C

end RegularMezardParisi
