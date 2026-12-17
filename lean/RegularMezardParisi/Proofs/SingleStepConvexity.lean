-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Proofs of Lemmas 2.2 and 2.3: Partial Matching Counting, Lipschitz Shift, and Replica Convexity

Proves `lem_2_2_single_step_pairing_and_lipschitz_proved` and
`lem_2_3_replica_convexity_and_tv_bound_proved` from Lean's standard foundations alone.
-/

public section

open scoped BigOperators

namespace RegularMezardParisi

private lemma descFactorial_div_pow_ge_sum (R : ℕ) :
    ∀ k : ℕ, k ≤ R →
      1 - (∑ j ∈ Finset.range k, (j : ℝ)) / (R : ℝ) ≤
        (Nat.descFactorial R k : ℝ) / (R : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hkR
    have hRpos : (0 : ℝ) < (R : ℝ) := by
      have : 0 < R := lt_of_lt_of_le (Nat.succ_pos k) hkR
      exact Nat.cast_pos.mpr this
    have ihk := ih (Nat.le_of_succ_le hkR)
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', mul_div_mul_comm]
    have h1 : (1 - (k : ℝ) / (R : ℝ)) = ((R - k : ℕ) : ℝ) / (R : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_succ_le hkR), sub_div, div_self hRpos.ne']
    rw [← h1, mul_comm]
    have hfac_nn : 0 ≤ 1 - (k : ℝ) / (R : ℝ) := by
      rw [h1]
      exact div_nonneg (Nat.cast_nonneg _) hRpos.le
    have hstep : (1 - (∑ j ∈ Finset.range k, (j : ℝ)) / (R : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) ≤
        (Nat.descFactorial R k : ℝ) / (R : ℝ) ^ k * (1 - (k : ℝ) / (R : ℝ)) :=
      mul_le_mul_of_nonneg_right ihk hfac_nn
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, (j : ℝ) :=
      Finset.sum_nonneg (fun j _ => Nat.cast_nonneg j)
    have hprod_nn : 0 ≤ ((∑ j ∈ Finset.range k, (j : ℝ)) / (R : ℝ)) * ((k : ℝ) / (R : ℝ)) :=
      mul_nonneg (div_nonneg hsum_nn hRpos.le) (div_nonneg (Nat.cast_nonneg k) hRpos.le)
    rw [Finset.sum_range_succ, add_div]
    calc 1 - ((∑ j ∈ Finset.range k, (j : ℝ)) / (R : ℝ) + (k : ℝ) / (R : ℝ))
        ≤ (1 - (∑ j ∈ Finset.range k, (j : ℝ)) / (R : ℝ)) * (1 - (k : ℝ) / (R : ℝ)) := by
          linarith
      _ ≤ (Nat.descFactorial R k : ℝ) / (R : ℝ) ^ k * (1 - (k : ℝ) / (R : ℝ)) := hstep

private lemma sum_range_nat_real (p : ℕ) :
    (∑ j ∈ Finset.range p, (j : ℝ)) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma replica_convexity_nonneg {p : ℕ} {X Y : ℝ} (hp : 2 ≤ p) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ X ^ p - (p : ℝ) * X * Y ^ (p - 1) + ((p : ℝ) - 1) * Y ^ p := by
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hid : X ^ p - (p : ℝ) * X * Y ^ (p - 1) + ((p : ℝ) - 1) * Y ^ p =
      ∑ j ∈ Finset.range p, (X - Y) * Y ^ (p - 1 - j) * (X ^ j - Y ^ j) := by
    have htele : ∑ j ∈ Finset.range p, (X - Y) * (X ^ j * Y ^ (p - 1 - j)) = X ^ p - Y ^ p := by
      have hgeom := geom_sum₂_mul X Y p
      have hrew : (∑ j ∈ Finset.range p, X ^ j * Y ^ (p - 1 - j)) * (X - Y) = X ^ p - Y ^ p := hgeom
      rw [← hrew, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hconst : ∑ j ∈ Finset.range p, (X - Y) * Y ^ (p - 1) =
        (p : ℝ) * (X - Y) * Y ^ (p - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hsplit : ∑ j ∈ Finset.range p, (X - Y) * Y ^ (p - 1 - j) * (X ^ j - Y ^ j) =
        (∑ j ∈ Finset.range p, (X - Y) * (X ^ j * Y ^ (p - 1 - j))) -
          (∑ j ∈ Finset.range p, (X - Y) * Y ^ (p - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ p - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
      have hexp : p - 1 - j + j = p - 1 := Nat.sub_add_cancel hjle
      have hy : Y ^ (p - 1 - j) * Y ^ j = Y ^ (p - 1) := by rw [← pow_add, hexp]
      calc (X - Y) * Y ^ (p - 1 - j) * (X ^ j - Y ^ j)
          = (X - Y) * (X ^ j * Y ^ (p - 1 - j)) - (X - Y) * (Y ^ (p - 1 - j) * Y ^ j) := by ring
        _ = (X - Y) * (X ^ j * Y ^ (p - 1 - j)) - (X - Y) * Y ^ (p - 1) := by rw [hy]
    rw [hsplit, htele, hconst]
    have hyp : Y * Y ^ (p - 1) = Y ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp1).symm]
      rw [pow_succ']
    linear_combination -((p : ℝ) * hyp)
  rw [hid]
  refine Finset.sum_nonneg (fun j _ => ?_)
  have hYpow : 0 ≤ Y ^ (p - 1 - j) := pow_nonneg hY _
  rcases le_total Y X with hYX | hXY
  · have h1 : 0 ≤ X - Y := sub_nonneg.mpr hYX
    have h2 : 0 ≤ X ^ j - Y ^ j := sub_nonneg.mpr (pow_le_pow_left₀ hY hYX j)
    exact mul_nonneg (mul_nonneg h1 hYpow) h2
  · have h1 : X - Y ≤ 0 := sub_nonpos.mpr hXY
    have h2 : X ^ j - Y ^ j ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hX hXY j)
    have h3 : (X - Y) * Y ^ (p - 1 - j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hYpow
    exact mul_nonneg_of_nonpos_of_nonpos h3 h2

private lemma replica_convexity_even {p : ℕ} {X Y : ℝ} (hp : 2 ≤ p) (heven : Even p) :
    0 ≤ X ^ p - (p : ℝ) * X * Y ^ (p - 1) + ((p : ℝ) - 1) * Y ^ p := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have h2k : k + k - 1 = 2 * (k - 1) + 1 := by omega
  rcases le_total 0 X with hX | hX <;> rcases le_total 0 Y with hY | hY
  · exact replica_convexity_nonneg hp hX hY
  · have hXp : 0 ≤ X ^ (k + k) := pow_nonneg hX _
    have hYp : 0 ≤ Y ^ (k + k) := by
      rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg Y) k
    have hYodd : Y ^ (k + k - 1) ≤ 0 := by
      rw [h2k, pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg Y) _) hY
    have hmid : (k + k : ℕ) * X * Y ^ (k + k - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg _) hX) hYodd
    have hp1 : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + k by omega)
      linarith
    have hlast : 0 ≤ (((k + k : ℕ) : ℝ) - 1) * Y ^ (k + k) := mul_nonneg hp1 hYp
    linarith
  · have hXp : 0 ≤ X ^ (k + k) := by
      rw [← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg X) k
    have hYp : 0 ≤ Y ^ (k + k) := pow_nonneg hY _
    have hYodd : 0 ≤ Y ^ (k + k - 1) := pow_nonneg hY _
    have hmid : ((k + k : ℕ) : ℝ) * X * Y ^ (k + k - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hX) hYodd
    have hp1 : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((k + k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + k by omega)
      linarith
    have hlast : 0 ≤ (((k + k : ℕ) : ℝ) - 1) * Y ^ (k + k) := mul_nonneg hp1 hYp
    linarith
  · have hneg := replica_convexity_nonneg hp (neg_nonneg.mpr hX) (neg_nonneg.mpr hY)
    have h1 : (-X) ^ (k + k) = X ^ (k + k) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    have h2 : (-Y) ^ (k + k) = Y ^ (k + k) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    have h3 : (-X) * (-Y) ^ (k + k - 1) = X * Y ^ (k + k - 1) := by
      rw [h2k, pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    rw [h1, h2] at hneg
    have h3' : ((k + k : ℕ) : ℝ) * (-X) * (-Y) ^ (k + k - 1) =
        ((k + k : ℕ) : ℝ) * X * Y ^ (k + k - 1) := by
      rw [mul_assoc, h3, ← mul_assoc]
    rwa [h3'] at hneg

private lemma lip_1d (g : ℕ → ℝ) (B : ℝ)
    (hstep : ∀ n, |g (n + 1) - g n| ≤ B) :
    ∀ a b : ℕ, |g a - g b| ≤ B * |(a : ℝ) - (b : ℝ)| := by
  have hle : ∀ a d : ℕ, |g (a + d) - g a| ≤ B * (d : ℝ) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      calc |g (a + (d + 1)) - g a|
          = |(g (a + d + 1) - g (a + d)) + (g (a + d) - g a)| := by
            rw [Nat.add_assoc]; ring_nf
        _ ≤ |g (a + d + 1) - g (a + d)| + |g (a + d) - g a| := abs_add_le _ _
        _ ≤ B + B * (d : ℝ) := add_le_add (hstep (a + d)) ih
        _ = B * ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  intro a b
  rcases le_total a b with hab | hba
  · rcases Nat.exists_eq_add_of_le hab with ⟨d, rfl⟩
    rw [abs_sub_comm]
    have hd : |((a : ℝ) - ((a + d : ℕ) : ℝ))| = (d : ℝ) := by
      push_cast; rw [show (a : ℝ) - (a + d) = -(d : ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [hd]
    exact hle a d
  · rcases Nat.exists_eq_add_of_le hba with ⟨d, rfl⟩
    have hd : |(((b + d : ℕ) : ℝ) - (b : ℝ))| = (d : ℝ) := by
      push_cast; rw [show (b : ℝ) + d - b = (d : ℝ) by ring, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [hd]
    exact hle b d

/-- Complete proof of Lemma 2.2 (`lem_2_2_single_step_pairing_and_lipschitz`). -/
theorem lem_2_2_single_step_pairing_and_lipschitz_proved :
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
        |F E S - F E' S'| ≤ B * (|(E : ℝ) - (E' : ℝ)| + |(S : ℝ) - (S' : ℝ)|)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N p E S d
    simp only [PartialMatching, HalfEdge, totalDeg, Fintype.card_embedding_eq, Fintype.card_sigma,
      Fintype.card_sum, Fintype.card_fin]
  · intro N p E S d π
    classical
    have hcard_H : Fintype.card (HalfEdge d) = totalDeg d := by
      simp [HalfEdge, totalDeg]
    have hcard_dom : Fintype.card (Fin (p * E) ⊕ Fin S) = p * E + S := by simp
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (HalfEdge d))) (p := fun h => h ∈ Set.range π)
    have hmem_eq : (Finset.univ.filter (fun h : HalfEdge d => h ∈ Set.range π)) =
        Finset.univ.image π := by
      ext h; simp [Set.mem_range]
    have himg_card : (Finset.univ.image π).card = p * E + S := by
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ, hcard_dom]
    have hunm : (unmatchedHalfEdges π).card =
        (Finset.univ.filter (fun h : HalfEdge d => ¬ h ∈ Set.range π)).card := by
      unfold unmatchedHalfEdges
      congr 1
      ext h; simp
    rw [hunm]
    rw [hmem_eq, himg_card, Finset.card_univ, hcard_H] at hpart
    omega
  · intro α _ _ w g B hB hw hg
    have hsum_pos : 0 < ∑ x : α, w x :=
      Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
    have hlo : Real.exp (-B) * ∑ x : α, w x ≤ ∑ x : α, w x * g x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have := mul_le_mul_of_nonneg_left (hg x).1 (hw x).le
      linarith
    have hhi : ∑ x : α, w x * g x ≤ Real.exp B * ∑ x : α, w x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have := mul_le_mul_of_nonneg_left (hg x).2 (hw x).le
      linarith
    have hwg_pos : 0 < ∑ x : α, w x * g x :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hsum_pos) hlo
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hsum_pos) hlo
      rw [Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp] at h1
      linarith
    · have h2 := Real.log_le_log hwg_pos hhi
      rw [Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp] at h2
      linarith
  · intro F B hB hE hS E S E' S'
    have h1 := lip_1d (fun e => F e S) B (fun e => hE e S) E E'
    have h2 := lip_1d (fun s => F E' s) B (fun s => hS E' s) S S'
    calc |F E S - F E' S'|
        = |(F E S - F E' S) + (F E' S - F E' S')| := by ring_nf
      _ ≤ |F E S - F E' S| + |F E' S - F E' S'| := abs_add_le _ _
      _ ≤ B * |(E : ℝ) - (E' : ℝ)| + B * |(S : ℝ) - (S' : ℝ)| := add_le_add h1 h2
      _ = B * (|(E : ℝ) - (E' : ℝ)| + |(S : ℝ) - (S' : ℝ)|) := by ring

/-- Complete proof of Lemma 2.3 (`lem_2_3_replica_convexity_and_tv_bound`). -/
theorem lem_2_3_replica_convexity_and_tv_bound_proved :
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
      - (∑' n, w n * (X n ^ p - (p : ℝ) * X n * Y n ^ (p - 1) + ((p : ℝ) - 1) * Y n ^ p)) ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p R _ hpR
    have h := descFactorial_div_pow_ge_sum R p hpR
    rw [sum_range_nat_real p, div_div] at h
    exact h
  · intro p X Y hp heven
    exact replica_convexity_even hp heven
  · intro p X Y hp hX hY
    exact replica_convexity_nonneg hp hX hY
  · intro z hz
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -z) (by simpa using hz)
    have h2 := h1.neg
    simpa [sub_neg_eq_add] using h2
  · intro p w X Y hp hw hcond hsum
    have hnn : ∀ n, 0 ≤ w n * (X n ^ p - (p : ℝ) * X n * Y n ^ (p - 1) + ((p : ℝ) - 1) * Y n ^ p) := by
      intro n
      apply mul_nonneg (hw n)
      rcases hcond with heven | hxy
      · exact replica_convexity_even hp heven
      · exact replica_convexity_nonneg hp (hxy n).1 (hxy n).2
    have htsum_nn : 0 ≤ ∑' n, w n * (X n ^ p - (p : ℝ) * X n * Y n ^ (p - 1) + ((p : ℝ) - 1) * Y n ^ p) :=
      tsum_nonneg hnn
    linarith

end RegularMezardParisi
