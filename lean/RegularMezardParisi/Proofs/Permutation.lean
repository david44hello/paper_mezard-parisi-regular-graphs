-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted variance on a uniform permutation

Reveal the slot with largest remaining cost first. The means over the resulting
fibres differ by at most twice that cost, by interchanging two labels. Centering
them at the midpoint of an enclosing interval charges only the square of the cost.
-/

open Finset Equiv
open scoped BigOperators

namespace PermutationExposure

private theorem shift_center {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ) (z : ℝ) :
    (∑ x ∈ s, (f x - z)^2) =
      (∑ x ∈ s, (f x - s.expect f)^2) + (s.card : ℝ) * (s.expect f - z)^2 := by
  have center : (∑ x ∈ s, (f x - s.expect f)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_mul_expect, sub_self]
  calc
    _ = ∑ x ∈ s, ((f x - s.expect f)^2 + (s.expect f - z)^2 +
           2 * (s.expect f - z) * (f x - s.expect f)) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, center, mul_zero,
        add_zero, sum_const, nsmul_eq_mul]

variable {A : Type*} [DecidableEq A]

/-- A cell consists of all completions of a partial revelation outside `free`. -/
private def Cell (free : Finset A) (s : Finset (Perm A)) : Prop :=
  (∀ π ∈ s, ∀ σ ∈ s, ∀ i ∉ free, π i = σ i) ∧
  (∀ π ∈ s, ∀ i ∈ free, ∀ j ∈ free, π * swap i j ∈ s)

private def fibre (s : Finset (Perm A)) (i x : A) : Finset (Perm A) :=
  s.filter fun π => π i = x

private theorem subcell {free : Finset A} {s : Finset (Perm A)} (h : Cell free s)
    (i x : A) : Cell (free.erase i) (fibre s i x) := by
  constructor
  · intro π hp σ hs j hj
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    obtain ⟨hs, hy⟩ := mem_filter.mp hs
    by_cases hji : j = i
    · subst j
      exact hx.trans hy.symm
    exact h.1 π hp σ hs j (fun hm => hj (mem_erase.mpr ⟨hji, hm⟩))
  · intro π hp j hj k hk
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    obtain ⟨hki, hk⟩ := mem_erase.mp hk
    refine mem_filter.mpr ⟨h.2 π hp j hj k hk, ?_⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hji) (Ne.symm hki)]
    exact hx

private theorem exchange {free : Finset A} {s : Finset (Perm A)} (h : Cell free s)
    {i : A} (hi : i ∈ free) {x y : A} (hy : (fibre s i y).Nonempty)
    {π : Perm A} (hp : π ∈ fibre s i x) :
    swap x y * π ∈ fibre s i y ∧
      ∃ j ∈ free, swap x y * π = π * swap i j := by
  obtain ⟨σ, hs⟩ := hy
  obtain ⟨hs, hsy⟩ := mem_filter.mp hs
  obtain ⟨hp, hpx⟩ := mem_filter.mp hp
  have hj : π.symm y ∈ free := by
    by_contra hj
    have eq : π.symm y = i := σ.injective (by
      rw [← h.1 π hp σ hs _ hj, π.apply_symm_apply, hsy])
    exact hj (eq.symm ▸ hi)
  have eq : swap x y * π = π * swap i (π.symm y) := by
    rw [mul_swap_eq_swap_mul, π.apply_symm_apply, hpx]
  refine ⟨mem_filter.mpr ⟨eq.symm ▸ h.2 π hp i hi _ hj, ?_⟩, _, hj, eq⟩
  rw [Perm.mul_apply, hpx, swap_apply_left]

private theorem compare_means {free : Finset A} {s : Finset (Perm A)} (h : Cell free s)
    {i : A} (hi : i ∈ free) {x y : A} (hx : (fibre s i x).Nonempty)
    (hy : (fibre s i y).Nonempty) (f : Perm A → ℝ) (c : A → ℝ)
    (hswap : ∀ π : Perm A, ∀ j k : A, |f π - f (π * swap j k)| ≤ c j + c k)
    (hmax : ∀ j ∈ free, c j ≤ c i) :
    (fibre s i x).expect f ≤ (fibre s i y).expect f + 2 * c i := by
  have eq : (fibre s i x).expect (fun π => f (swap x y * π)) =
      (fibre s i y).expect f := by
    refine expect_nbij' (fun π => swap x y * π) (fun π => swap y x * π)
      (fun _ hp => (exchange h hi hy hp).1) (fun _ hp => (exchange h hi hx hp).1)
      ?_ ?_ (fun _ _ => rfl)
    · intro π _
      ext j
      simp [swap_comm y x]
    · intro π _
      ext j
      simp [swap_comm y x]
  rw [← eq, ← expect_const hx (2 * c i), ← expect_add_distrib]
  apply expect_le_expect
  intro π hp
  obtain ⟨j, hj, heq⟩ := (exchange h hi hy hp).2
  rw [heq]
  linarith only [hmax j hj, (abs_le.mp (hswap π i j)).2]

private theorem cell_bound (f : Perm A → ℝ) (c : A → ℝ)
    (hswap : ∀ π : Perm A, ∀ i j : A, |f π - f (π * swap i j)| ≤ c i + c j)
    (free : Finset A) (s : Finset (Perm A)) (h : Cell free s) :
    (∑ π ∈ s, (f π - s.expect f)^2) ≤ (s.card : ℝ) * ∑ j ∈ free, (c j)^2 := by
  induction free using Finset.strongInductionOn generalizing s with
  | _ free ih =>
    by_cases hs : s.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hs]
    by_cases hf : free.Nonempty
    swap
    · obtain ⟨π, hp⟩ := hs
      have eq : s = {π} := by
        ext σ
        rw [mem_singleton]
        exact ⟨fun hσ => Equiv.ext (fun j => h.1 σ hσ π hp j (fun hj => hf ⟨j, hj⟩)),
          fun he => he.symm ▸ hp⟩
      simp [eq, not_nonempty_iff_eq_empty.mp hf]
    obtain ⟨i, hi, hmax⟩ := free.exists_max_image c hf
    let values := s.image (fun π => π i)
    have value_fibre : ∀ x ∈ values, (fibre s i x).Nonempty := by
      intro x hx
      obtain ⟨π, hp, rfl⟩ := mem_image.mp hx
      exact ⟨π, mem_filter.mpr ⟨hp, rfl⟩⟩
    obtain ⟨y, hy, hmin⟩ :=
      values.exists_min_image (fun x => (fibre s i x).expect f) (hs.image _)
    let z := (fibre s i y).expect f + c i
    have hz (x : A) (hx : x ∈ values) : ((fibre s i x).expect f - z)^2 ≤ (c i)^2 := by
      have upper := compare_means h hi (value_fibre x hx) (value_fibre y hy) f c hswap hmax
      dsimp [z]
      exact sq_le_sq' (by linarith only [hmin x hx]) (by linarith only [upper])
    have hmap : ∀ π ∈ s, (fun σ : Perm A => σ i) π ∈ values :=
      fun _ hp => mem_image_of_mem _ hp
    calc
      _ ≤ ∑ π ∈ s, (f π - z)^2 := by
        rw [shift_center s f z]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = ∑ x ∈ values, ∑ π ∈ fibre s i x, (f π - z)^2 :=
        (sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ x ∈ values, ∑ _π ∈ fibre s i x, ∑ j ∈ free, (c j)^2 := by
        apply sum_le_sum
        intro x hx
        rw [shift_center, sum_const, nsmul_eq_mul,
          ← sum_erase_add free (fun j => (c j)^2) hi, mul_add]
        exact add_le_add (ih _ (erase_ssubset hi) _ (subcell h i x))
          (mul_le_mul_of_nonneg_left (hz x hx) (Nat.cast_nonneg _))
      _ = ∑ _π ∈ s, ∑ j ∈ free, (c j)^2 := sum_fiberwise_of_maps_to hmap _
      _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Weighted bounded differences for a uniform permutation. A transposition of
two slots may cost the sum of their two individual costs. No independence
of the entries of the permutation is required. -/
public theorem variance_le [Fintype A] (f : Perm A → ℝ) (c : A → ℝ)
    (hswap : ∀ π : Perm A, ∀ i j : A, |f π - f (π * swap i j)| ≤ c i + c j) :
    (𝔼 π, (f π - 𝔼 σ, f σ)^2) ≤ ∑ i, (c i)^2 := by
  have h : Cell (univ : Finset A) univ :=
    ⟨fun _ _ _ _ i hi => False.elim (hi (mem_univ i)), fun _ _ _ _ _ _ => mem_univ _⟩
  rw [Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm]
  simpa only [card_univ] using cell_bound f c hswap _ _ h

/-- The conditional permutation contribution in the reservoir. Take `L = log 3`
and let `w` vanish off the cavity slots. The exposure order eliminates the
harmonic sum that would arise for an arbitrary order of the slots. -/
public theorem reservoir_variance [Fintype A] (f : Perm A → ℝ) (w : A → ℝ) (B L : ℝ)
    (hswap : ∀ π : Perm A, ∀ i j : A,
      |f π - f (π * swap i j)| ≤ 4 * B + L * (w i + w j)) :
    (𝔼 π, (f π - 𝔼 σ, f σ)^2) ≤
      8 * B^2 * Fintype.card A + 2 * L^2 * ∑ i, (w i)^2 := by
  calc
    _ ≤ ∑ i, (2 * B + L * w i)^2 := by
      apply variance_le f (fun i => 2 * B + L * w i)
      intro π i j
      linarith only [hswap π i j]
    _ ≤ ∑ i, (8 * B^2 + 2 * L^2 * (w i)^2) := by
      apply sum_le_sum
      intro i _
      nlinarith only [sq_nonneg (2 * B - L * w i)]
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mul_comm]

end PermutationExposure

