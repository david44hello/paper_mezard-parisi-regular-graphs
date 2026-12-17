-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Intervals

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

private theorem fill_degrees {N : ℕ} (lo hi : Fin N → ℕ) (h : ∀ i, lo i ≤ hi i)
    (m : ℕ) (hl : ∑ i, lo i ≤ m) (hh : m ≤ ∑ i, hi i) :
    ∃ d : Fin N → ℕ, (∑ i, d i) = m ∧ ∀ i, lo i ≤ d i ∧ d i ≤ hi i := by
  induction m, hl using Nat.le_induction with
  | base => exact ⟨lo, rfl, fun i => ⟨le_rfl, h i⟩⟩
  | succ m _ ih =>
    obtain ⟨d, hd, hb⟩ := ih (Nat.le_of_succ_le hh)
    obtain ⟨i, hi'⟩ : ∃ i, d i < hi i := by
      by_contra! hn
      have := sum_le_sum (s := univ) (fun j _ => hn j)
      omega
    refine ⟨fun j => d j + if j = i then 1 else 0, ?_, ?_⟩
    · rw [sum_add_distrib, hd]
      simp
    · intro j
      obtain ⟨h₁,h₂⟩ := hb j
      by_cases he : j = i
      · subst j
        simp only [ite_true]
        omega
      simp [he, h₁, h₂]

private noncomputable def remaining (ν : ℕ → ℝ) (i : ℕ) :=
  1 - ∑ j ∈ range (i+1), ν j

private noncomputable def strip (ν : ℕ → ℝ) (a : ℕ × ℕ) :=
  if a.2 < a.1 then ν a.1 else 0

private theorem strip_row (ν : ℕ → ℝ) (k : ℕ) (r : ℕ → ℝ) :
    (∑' i, strip ν (k,i) * r i) = ν k * ∑ i ∈ range k, r i := by
  rw [tsum_eq_sum (s:=range k), mul_sum]
  · apply sum_congr rfl
    intro i hi
    simp [strip, mem_range.mp hi]
  · intro i hi
    simp [strip, show ¬i < k from mt mem_range.mpr hi]

private theorem strip_nn {ν : ℕ → ℝ} (h : HasFinitePosMean ν) : 0 ≤ strip ν := by
  intro a
  change (0:ℝ) ≤ strip ν a
  unfold strip
  split
  · exact h.1.1 _
  exact le_rfl

private theorem strip_sum {ν : ℕ → ℝ} (h : HasFinitePosMean ν) : Summable (strip ν) := by
  apply (summable_prod_of_nonneg (strip_nn h)).mpr
  constructor
  · intro k
    apply summable_of_ne_finset_zero (s := range k)
    intro i hi
    simp [strip, show ¬i < k from mt mem_range.mpr hi]
  · apply h.2.1.congr
    intro k
    simpa [mul_comm] using (strip_row ν k (fun _ => 1)).symm

private theorem strip_col {ν : ℕ → ℝ} (h : HasFinitePosMean ν) (i : ℕ) :
    (∑' k, strip ν (k,i)) = remaining ν i := by
  have hcol : Summable (fun k => strip ν (k,i)) := (strip_sum h).prod_symm.prod_factor i
  have iden : (fun k => ν k - strip ν (k,i)) =
      fun k => if k ∈ range (i+1) then ν k else 0 := by
    funext k
    by_cases hki : i < k
    · simp [strip, hki, show ¬k < i+1 by omega]
    · simp [strip, hki, show k < i+1 by omega]
  have eq : ∑' k, (ν k - strip ν (k,i)) = ∑ k ∈ range (i+1), ν k := by
    rw [iden, tsum_eq_sum (s := range (i+1)) (fun k hk => by simp [hk])]
    exact sum_congr rfl fun k hk => by simp [hk]
  rw [h.1.2.summable.tsum_sub hcol, h.1.2.tsum_eq] at eq
  unfold remaining
  linarith

private theorem tail_series {ν : ℕ → ℝ} (h : HasFinitePosMean ν) :
    HasSum (remaining ν) (degMean ν) := by
  have hs := strip_sum h
  have hs' : Summable (remaining ν) := hs.prod_symm.prod.congr (fun i => strip_col h i)
  apply hs'.hasSum_iff.mpr
  calc
    _ = ∑' i, ∑' k, strip ν (k,i) := tsum_congr fun i => (strip_col h i).symm
    _ = ∑' k, ∑' i, strip ν (k,i) := Summable.tsum_comm (f := fun k i => strip ν (k,i)) hs
    _ = degMean ν := tsum_congr fun k => by simpa [mul_comm] using strip_row ν k (fun _ => 1)

private theorem w1_series (ν μ : ℕ → ℝ) :
    w1Dist ν μ = ∑' i, |remaining ν i - remaining μ i| := by
  unfold w1Dist remaining
  apply tsum_congr
  intro i
  rw [sum_sub_distrib, ← abs_neg]
  congr 1
  ring

/- Abel summation on the half-line. Absolute convergence follows from
the first moment by viewing degree k as a column of k unit intervals. -/
private theorem tail_formula {ν : ℕ → ℝ} (h : HasFinitePosMean ν)
    (F : ℕ → ℝ) {B : ℝ} (hb : ∀ i, |F (i+1) - F i| ≤ B) :
    Summable (fun i => remaining ν i * (F (i+1)-F i)) ∧
    (∑' k, ν k * F k) = F 0 + ∑' i, remaining ν i * (F (i+1) - F i) := by
  let D (i : ℕ) := F (i+1)-F i
  let f (a : ℕ × ℕ) := strip ν a * D a.2
  have hs : Summable f := by
    apply Summable.of_norm_bounded ((strip_sum h).mul_right B)
    intro a
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (strip_nn h a)]
    exact mul_le_mul_of_nonneg_left (hb _) (strip_nn h a)
  have he (i : ℕ) : (∑' k, f (k,i)) = remaining ν i * D i := by
    have hcol : Summable (fun k => strip ν (k,i)) := (strip_sum h).prod_symm.prod_factor i
    exact (hcol.tsum_mul_right _).trans (congrArg (· * D i) (strip_col h i))
  have row (k : ℕ) : ν k * F k = ν k * F 0 + ∑' i, f (k,i) := by
    change ν k * F k = ν k * F 0 + ∑' i, strip ν (k,i) * (F (i+1)-F i)
    rw [strip_row, sum_range_sub]
    ring
  refine ⟨hs.prod_symm.prod.congr he, ?_⟩
  calc
    _ = ∑' k, (ν k * F 0 + ∑' i, f (k,i)) := tsum_congr row
    _ = F 0 + ∑' k, ∑' i, f (k,i) := by
      rw [(h.1.2.summable.mul_right _).tsum_add hs.prod, h.1.2.summable.tsum_mul_right,
        h.1.2.tsum_eq, one_mul]
    _ = _ := by
      rw [← Summable.tsum_comm (f:=fun k i => f (k,i)) hs]
      exact congrArg (F 0 + ·) (tsum_congr he)

private theorem transport {ν μ : ℕ → ℝ} (h : HasFinitePosMean ν) (g : HasFinitePosMean μ)
    (F : ℕ → ℝ) {B : ℝ} (hb : ∀ i, |F (i+1) - F i| ≤ B) :
    |(∑' k, ν k * F k) - ∑' k, μ k * F k| ≤ B * w1Dist ν μ := by
  obtain ⟨ha, hν⟩ := tail_formula h F hb
  obtain ⟨hb', hμ⟩ := tail_formula g F hb
  have hs := ((tail_series h).summable.sub (tail_series g).summable).abs
  rw [hν, hμ, add_sub_add_left_eq_sub, ← ha.tsum_sub hb', w1_series, ← hs.tsum_mul_left B]
  have hnorm := (ha.sub hb').abs
  have hh := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hnorm :
    Summable fun i => ‖remaining ν i * (F (i+1)-F i) - remaining μ i * (F (i+1)-F i)‖)
  simp only [Real.norm_eq_abs] at hh
  apply hh.trans
  apply Summable.tsum_le_tsum _ hnorm (hs.mul_left B)
  intro i
  rw [← sub_mul, abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

private theorem round_mass (ν : ℕ → ℝ) (h : HasFinitePosMean ν) (D Q : ℕ) (hQ : 0 < Q) :
    ∃ a : ℕ → ℕ, (∑ k ∈ range (D+1), a k) = Q ∧
      (∀ k, 0 < k → (a k:ℝ) / Q ≤ ν k) ∧
      ∀ k, ν k ≤ (a k:ℝ) / Q + 1 / Q := by
  let b (k : ℕ) := ⌊ν k * Q⌋₊
  have floor (i : ℕ) : (b i:ℝ) ≤ ν i * Q :=
    Nat.floor_le (mul_nonneg (h.1.1 _) (Nat.cast_nonneg _))
  let S := ∑ k ∈ range (D+1), b k
  have hS : S ≤ Q := by
    have ht : (∑ k ∈ range (D+1), ν k) ≤ 1 := by
      rw [← h.1.2.tsum_eq]
      exact h.1.2.summable.sum_le_tsum _ fun i _ => h.1.1 i
    have he : (∑ k ∈ range (D+1), (b k:ℝ)) ≤ Q := by
      apply (sum_le_sum fun i _ => floor i).trans
      rw [← sum_mul]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht
    unfold S
    exact_mod_cast he
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  refine ⟨fun k => b k + if k = 0 then Q-S else 0, ?_, ?_, ?_⟩
  · rw [sum_add_distrib]
    simpa only [sum_ite_eq', mem_range, Nat.zero_lt_succ, ite_true] using
      (show S + (∑ k ∈ range (D+1), if k = 0 then Q-S else 0) = Q from by
        simp [Nat.add_sub_of_le hS])
  · intro k hk
    simp only [show k ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
    exact (div_le_iff₀ hq).mpr (floor k)
  · intro k
    rw [← add_div, le_div_iff₀ hq, Nat.cast_add]
    have he : ν k * Q < (b k:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [he, Nat.cast_nonneg (α:=ℝ) (if k = 0 then Q-S else 0)]

private theorem rational_law (ν : ℕ → ℝ) (η : ℝ) (h : HasFinitePosMean ν) (hη : 0 < η) :
    ∃ (Q D : ℕ) (a : ℕ → ℕ),
      1 ≤ Q ∧ (∑ k ∈ range (D+1), a k) = Q ∧ 0 < ∑ k ∈ range (D+1), k * a k ∧
      let μ : ℕ → ℝ := fun k => if k ≤ D then (a k:ℝ) / Q else 0
      HasFinitePosMean μ ∧ w1Dist ν μ < η := by
  let δ := min η (degMean ν) / 3
  have hδ : 0 < δ := div_pos (lt_min hη h.2.2) (by norm_num)
  have hδ₁ : 2*δ < η := by unfold δ; linarith [min_le_left η (degMean ν)]
  have hδ₂ : 2*δ < degMean ν := by
    unfold δ
    linarith [min_le_right η (degMean ν), h.2.2]
  have hlim : Tendsto (fun n => ∑ k ∈ range n, (k:ℝ)*ν k) atTop (𝓝 (degMean ν)) :=
    h.2.1.hasSum.tendsto_sum_nat
  obtain ⟨D,hD⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (sub_lt_self _ hδ)))
  have ht := hD (D+1) (Nat.le_succ D)
  let R := range (D+1)
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((∑ k ∈ R, (k:ℝ))/δ)
  have hq : 0 < (Q:ℝ) := lt_of_le_of_lt (by positivity) hQ
  have hq' : 0 < Q := Nat.cast_pos.mp hq
  obtain ⟨a,ha,ha₁,ha₂⟩ := round_mass ν h D Q hq'
  let μ (k : ℕ) := if k ≤ D then (a k:ℝ)/Q else 0
  have hμ : IsProbMass μ := by
    constructor
    · intro k
      unfold μ
      split <;> positivity
    · have he : (∑ k ∈ R, μ k) = 1 := by
        calc
          _ = ∑ k ∈ R, (a k:ℝ)/Q := sum_congr rfl fun k hk => by
            simp [μ, Nat.lt_succ_iff.mp (mem_range.mp hk)]
          _ = 1 := by
            rw [← sum_div, ← Nat.cast_sum, ha, div_self hq.ne']
      rw [← he]
      exact hasSum_sum_of_ne_finset_zero fun i hi => by
        simp [μ, show ¬i ≤ D from fun hle => hi (mem_range.mpr (Nat.lt_succ_iff.mpr hle))]
  have hs : HasSum (fun k : ℕ => (k:ℝ)*μ k) (∑ k ∈ R, (k:ℝ)*μ k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp [μ, show ¬k ≤ D from fun hle => hk (mem_range.mpr (Nat.lt_succ_iff.mpr hle))]
  have hl : degMean ν - 2*δ < degMean μ := by
    have herr : ∑ k ∈ R, (k:ℝ)*ν k ≤ (∑ k ∈ R, (k:ℝ)*μ k) + (∑ k ∈ R, (k:ℝ))/Q := by
      rw [sum_div, ← sum_add_distrib]
      apply sum_le_sum
      intro k hk
      have hsmall := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simpa [μ, hsmall, mul_add, div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (ha₂ k) (Nat.cast_nonneg (α:=ℝ) k)
    have he : (∑ k ∈ R, (k:ℝ))/Q < δ :=
      (div_lt_iff₀ hq).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hQ)
    change degMean ν - δ < ∑ k ∈ R, (k:ℝ)*ν k at ht
    have hr : degMean μ = ∑ k ∈ R, (k:ℝ)*μ k := hs.tsum_eq
    linarith only [he, hr, herr, ht]
  have g : HasFinitePosMean μ := ⟨hμ, hs.summable, by linarith⟩
  refine ⟨Q,D,a,hq',ha,?_,g,?_⟩
  · have hv : degMean μ = ((∑ k ∈ R, k*a k : ℕ):ℝ) / Q := by
      unfold degMean
      rw [hs.tsum_eq, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun k hk => ?_
      simp [μ, Nat.lt_succ_iff.mp (mem_range.mp hk), mul_div_assoc]
    have hm := g.2.2
    rw [hv] at hm
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right hq).mp hm)
  · have hrem (i : ℕ) : remaining μ i ≤ remaining ν i := by
      rw [← strip_col g, ← strip_col h]
      apply Summable.tsum_le_tsum _ ((strip_sum g).prod_symm.prod_factor i)
        ((strip_sum h).prod_symm.prod_factor i)
      intro k
      change strip μ (k,i) ≤ strip ν (k,i)
      unfold strip
      dsimp only
      split
      next hki =>
        unfold μ
        split
        · exact ha₁ k (by omega)
        exact h.1.1 k
      exact le_rfl
    change w1Dist ν μ < η
    calc
      _ = ∑' i, |remaining ν i - remaining μ i| := w1_series ν μ
      _ = ∑' i, (remaining ν i - remaining μ i) :=
        tsum_congr fun i => abs_of_nonneg (sub_nonneg.mpr (hrem i))
      _ = degMean ν - degMean μ := by
        rw [(tail_series h).summable.tsum_sub (tail_series g).summable,
          (tail_series h).tsum_eq, (tail_series g).tsum_eq]
      _ < η := by linarith only [hl, hδ₁]

theorem lem_5_1_and_thm_5_2_w1_stability_and_rational_approx_proved :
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
        mpFunctional p ν Φ_site Φ_edge - (degMean ν / (p : ℝ)) * c) := by
  refine ⟨?_, ?_, rational_law, ?_⟩
  · intro N p d e _ _ _ hle
    obtain ⟨a, ha, hb⟩ := fill_degrees (fun i => min (d i) (e i)) d
      (fun _ => min_le_left _ _) (totalDeg e) (sum_le_sum fun _ _ => min_le_right _ _) hle
    have hc (i : Fin N) : (e i < d i → e i ≤ a i ∧ a i ≤ d i) ∧
        (¬ e i < d i → a i = d i) := by
      have := hb i
      omega
    have hsum : (∑ i, ((d i:ℝ)-(a i:ℝ))) = (totalDeg d:ℝ) - (totalDeg e:ℝ) := by
      rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ha]
      rfl
    refine ⟨a, ha, hc, hsum, ?_⟩
    rw [← hsum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases he : e i < d i
    · obtain ⟨h₁, _⟩ := (hc i).1 he
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he.le))]
      ring
    simp [(hc i).2 he]
  · intro p ν μ F E B hp hB h g hF hE
    have hs := transport h g F (B := B) (fun i => by simpa using hF (i+1) i)
    have hm : |degMean ν - degMean μ| ≤ w1Dist ν μ := by
      have H := transport h g (fun i => (i:ℝ)) (B:=1) (fun i => by simp)
      simpa only [degMean, mul_comm (ν _), mul_comm (μ _), one_mul] using H
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hp0 : 0 < (p:ℝ) := by linarith
    let a := ((p:ℝ)-1)/p
    have ha : 0 ≤ a := div_nonneg (by linarith) hp0.le
    have ha' : a ≤ 1 := (div_le_one hp0).mpr (by linarith)
    have hed : |(degMean ν - degMean μ) * a * E| ≤ w1Dist ν μ * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ha').trans hm) hE
        (abs_nonneg _) ((abs_nonneg _).trans hm)
    unfold mpFunctional
    rw [sub_sub_sub_comm, ← sub_mul, ← sub_div, ← sub_mul, mul_div_assoc]
    apply (abs_sub _ _).trans
    linarith only [hs, hed]
  · intro p ν F E c hp h hs
    have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he (k : ℕ) : ν k * (F k - k*c) = ν k * F k - ((k:ℝ)*ν k)*c := by ring
    unfold mpFunctional degMean
    simp_rw [he]
    rw [hs.tsum_sub (h.2.1.mul_right c), h.2.1.tsum_mul_right]
    field_simp
    ring

end RegularMezardParisi
