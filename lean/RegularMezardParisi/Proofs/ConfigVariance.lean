-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import RegularMezardParisi.Proofs.Permutation
import Mathlib.Algebra.Order.Chebyshev

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

open Equiv

private theorem log_partition_diff {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) :
    |Real.log (∑ x, Real.exp (f x)) - Real.log (∑ x, Real.exp (g x))| ≤ c := by
  have upper (u v : Ω → ℝ) (hh : ∀ x, u x - v x ≤ c) :
      Real.log (∑ x, Real.exp (u x)) - Real.log (∑ x, Real.exp (v x)) ≤ c := by
    have hn (a : Ω → ℝ) : 0 < ∑ x, Real.exp (a x) :=
      sum_pos (fun x _ => Real.exp_pos (a x)) univ_nonempty
    have he : ∑ x, Real.exp (u x) ≤ Real.exp c * ∑ x, Real.exp (v x) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (hh x))
    have hb := Real.log_le_log (hn u) he
    rw [Real.log_mul (Real.exp_pos c).ne' (hn v).ne', Real.log_exp] at hb
    exact sub_le_iff_le_add.mpr hb
  exact abs_sub_le_iff.mpr ⟨upper f g (fun x => (abs_sub_le_iff.mp (h x)).1),
    upper g f (fun x => (abs_sub_le_iff.mp (h x)).2)⟩

variable {N M p q : ℕ} {d : Fin N → ℕ}

/-- Switching two slots changes at most two edge terms. The disorder may
depend on the edge index and need not have any symmetry. -/
theorem config_switch (π : Fin (M * p) ≃ HalfEdge d)
    (θ : Fin M → (Fin p → Fin q) → ℝ) (h : Fin N → Fin q → ℝ)
    (B : ℝ) (hq : 0 < q) (hB : 0 ≤ B) (hb : ∀ j s, |θ j s| ≤ B)
    (u v : Fin (M*p)) :
    |Real.log (configPartitionFn π θ h) -
      Real.log (configPartitionFn ((swap u v).trans π) θ h)| ≤ 4*B := by
  let _ : NeZero q := ⟨hq.ne'⟩
  unfold configPartitionFn
  apply log_partition_diff
  intro σ
  let idx (i : Fin (M*p)) := (finProdFinEquiv.symm i).1
  let active : Finset (Fin M) := {idx u, idx v}
  let term (τ : Fin (M*p) ≃ HalfEdge d) (j : Fin M) :=
    θ j (fun ℓ => σ (τ (finProdFinEquiv (j,ℓ))).1)
  let τ := (swap u v).trans π
  have stable (j : Fin M) (hj : j ∉ active) : term π j = term τ j := by
    have neq (z : Fin (M*p)) (hz : idx z ∈ active) (ℓ : Fin p) :
        finProdFinEquiv (j,ℓ) ≠ z := by
      intro he
      apply hj
      rw [← he] at hz
      simpa only [idx, Equiv.symm_apply_apply] using hz
    unfold term
    apply congrArg (θ j)
    funext ℓ
    have h₁ := neq u (by simp [active]) ℓ
    have h₂ := neq v (by simp [active]) ℓ
    simp only [τ, trans_apply, swap_apply_of_ne_of_ne h₁ h₂]
  unfold configNegHam
  rw [add_sub_add_right_eq_sub]
  change |(∑ j, term π j) - ∑ j, term τ j| ≤ _
  rw [← sum_sub_distrib, ← sum_subset (subset_univ active)
    (f := fun j => term π j - term τ j) (fun j _ hj => sub_eq_zero.mpr (stable j hj))]
  calc
    _ ≤ ∑ j ∈ active, |term π j - term τ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ active, (B+B) := by
      apply sum_le_sum
      intro j _
      exact (abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))
    _ ≤ _ := by
      have hc : active.card ≤ 2 := by
        simpa using card_insert_le (idx u) ({idx v} : Finset (Fin M))
      rw [sum_const, nsmul_eq_mul]
      have hc' : (active.card : ℝ) ≤ 2 := by exact_mod_cast hc
      nlinarith

/-- Variance over the configuration bijection for any fixed, bounded
edge interactions. The external fields are fixed and arbitrary. -/
theorem config_variance (e : Fin (M * p) ≃ HalfEdge d)
    (θ : Fin M → (Fin p → Fin q) → ℝ) (h : Fin N → Fin q → ℝ)
    (B : ℝ) (hq : 0 < q) (hB : 0 ≤ B) (hb : ∀ j s, |θ j s| ≤ B) :
    (𝔼 π : Fin (M*p) ≃ HalfEdge d,
      (Real.log (configPartitionFn π θ h) - cmAvgLogZ (d:=d) θ h)^2) ≤
      4 * B^2 * (M*p:ℕ) := by
  let f (π : Fin (M*p) ≃ HalfEdge d) := Real.log (configPartitionFn π θ h)
  let g (π : Perm (Fin (M*p))) := f (π.trans e)
  let reindex : Perm (Fin (M*p)) ≃ (Fin (M*p) ≃ HalfEdge d) :=
    equivCongr (Equiv.refl _) e
  have mean : (𝔼 π, g π) = cmAvgLogZ (d:=d) θ h := by
    rw [Fintype.expect_equiv reindex g f (fun _ => rfl), Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
    rfl
  have hv := PermutationExposure.variance_le g (fun _ => 2*B) (by
    intro π i j
    rw [show 2*B+2*B = 4*B by ring]
    exact config_switch (π.trans e) θ h B hq hB hb i j)
  rw [mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  refine le_trans (le_of_eq (Fintype.expect_equiv reindex
    (fun π => (g π - cmAvgLogZ (d:=d) θ h)^2)
    (fun π => (f π - cmAvgLogZ (d:=d) θ h)^2) (fun _ => rfl)).symm) ?_
  exact hv.trans (le_of_eq (by ring))

private theorem conditional_second {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset Ω) (x : Ω → ℝ) :
    ((s.card : ℝ) / Fintype.card Ω) * (𝔼 i ∈ s, |x i|)^2 ≤ 𝔼 i, (x i)^2 := by
  by_cases h : s.Nonempty
  · have hs : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    have hb := sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun i => |x i|)
    simp only [sq_abs] at hb
    rw [expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg (x i)))
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hb hs.le using 1
    ring
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using (expect_nonneg (s:=univ) (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _))

/-- With the disorder held fixed, the simple-ensemble mean absolute
deviation from the configuration-model mean costs at most the inverse
square root of the simplicity probability in the second-moment bound. -/
theorem config_simple_deviation (e : Fin (M*p) ≃ HalfEdge d)
    (θ : Fin M → (Fin p → Fin q) → ℝ) (h : Fin N → Fin q → ℝ)
    (B : ℝ) (hq : 0 < q) (hB : 0 ≤ B) (hb : ∀ j s, |θ j s| ≤ B)
    (S : Finset (Fin (M*p) ≃ HalfEdge d)) (hS : ∀ π, π ∈ S ↔ IsSimpleConfig π) :
    simpleProb (M:=M) (p:=p) d *
      (𝔼 π ∈ S, |Real.log (configPartitionFn π θ h) - cmAvgLogZ (d:=d) θ h|)^2 ≤
      4 * B^2 * (M*p:ℕ) := by
  classical
  let _ : Nonempty (Fin (M*p) ≃ HalfEdge d) := ⟨e⟩
  have he : simpleProb (M:=M) (p:=p) d =
      (S.card:ℝ) / Fintype.card (Fin (M*p) ≃ HalfEdge d) := by
    unfold simpleProb
    have hset : (univ.filter (fun π : Fin (M*p) ≃ HalfEdge d => IsSimpleConfig π)) = S := by
      ext π
      simp [hS]
    rw [hset]
  rw [he]
  exact (conditional_second S (fun π =>
    Real.log (configPartitionFn π θ h) - cmAvgLogZ (d:=d) θ h)).trans
      (config_variance e θ h B hq hB hb)

end RegularMezardParisi
