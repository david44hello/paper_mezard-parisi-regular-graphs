-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioning a uniform matching on the placement of distinguished labels

Relabel the ordinary labels in two permutations so that the resulting
permutations agree wherever neither slot carries a distinguished label.
A common uniform relabeling then gives the two conditional completion laws.
Averaging this coupling only over the rejected placements costs precisely
the rejection probability times the pointwise comparison bound.
-/

open Finset Equiv
open scoped BigOperators

namespace PlacementCoupling

variable {A : Type*} [DecidableEq A]

private theorem align (fresh slots : Finset A) (π σ : Perm A) :
    ∃ g : Perm A, (∀ x ∈ fresh, g x = x) ∧
      ∀ i ∈ slots, π i ∉ fresh → σ i ∉ fresh → g (σ i) = π i := by
  induction slots using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, ha⟩ := ih
    by_cases h : π i ∉ fresh ∧ σ i ∉ fresh
    · refine ⟨swap (g (σ i)) (π i) * g, ?_, ?_⟩
      · intro x hx
        have h₁ : x ≠ g (σ i) := by
          intro he
          exact h.2 ((g.injective ((hg x hx).trans he)) ▸ hx)
        have h₂ : x ≠ π i := fun he => h.1 (he ▸ hx)
        rw [Perm.mul_apply, hg x hx, swap_apply_of_ne_of_ne h₁ h₂]
      · intro j hj hp hs
        rcases mem_insert.mp hj with rfl | hj
        · rw [Perm.mul_apply, swap_apply_left]
        have hji : j ≠ i := fun he => hi (he ▸ hj)
        have h₁ : g (σ j) ≠ g (σ i) := fun he => hji (σ.injective (g.injective he))
        have h₂ : g (σ j) ≠ π i := fun he => hji (π.injective ((ha j hj hp hs).symm.trans he))
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne h₁ h₂, ha j hj hp hs]
    · refine ⟨g, hg, ?_⟩
      intro j hj hp hs
      rcases mem_insert.mp hj with rfl | hj
      · exact False.elim (h ⟨hp, hs⟩)
      exact ha j hj hp hs

variable [Fintype A]

private def relabel (fresh : Finset A) : Finset (Perm A) :=
  univ.filter fun g => ∀ x ∈ fresh, g x = x

private theorem relabel_inhabited (fresh : Finset A) : (relabel fresh).Nonempty :=
  ⟨1, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩

omit [DecidableEq A] [Fintype A] in
private theorem inverse_fixes {fresh : Finset A} {g : Perm A} (hg : ∀ x ∈ fresh, g x = x) :
    ∀ x ∈ fresh, g⁻¹ x = x := by
  intro x hx
  change g.symm x = x
  exact g.symm_apply_eq.mpr (hg x hx).symm

private theorem reindex {fresh : Finset A} {s : Finset (Perm A)}
    (stable : ∀ g : Perm A, (∀ x ∈ fresh, g x = x) → ∀ π ∈ s, g * π ∈ s)
    (f : Perm A → ℝ) :
    (𝔼 π ∈ s, 𝔼 g ∈ relabel fresh, f (g * π)) = s.expect f := by
  rw [expect_comm]
  refine Eq.trans ?_ (expect_const (relabel_inhabited fresh) (s.expect f))
  apply expect_congr rfl
  intro g hg
  have h := (mem_filter.mp hg).2
  exact expect_nbij' (fun π => g * π) (fun π => g⁻¹ * π)
    (stable g h) (stable _ (inverse_fixes h)) (fun _ _ => inv_mul_cancel_left _ _)
    (fun _ _ => mul_inv_cancel_left _ _) (fun _ _ => rfl)

private theorem align_average {fresh : Finset A} {g : Perm A} (hg : ∀ x ∈ fresh, g x = x)
    (f : Perm A → ℝ) (σ : Perm A) :
    (𝔼 r ∈ relabel fresh, f (r * (g * σ))) = 𝔼 r ∈ relabel fresh, f (r * σ) := by
  have closed (a : Perm A) (ha : ∀ x ∈ fresh, a x = x) (r : Perm A) (hr : r ∈ relabel fresh) :
      r * a ∈ relabel fresh := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx
    rw [Perm.mul_apply, ha x hx, (mem_filter.mp hr).2 x hx]
  exact expect_nbij' (fun r => r * g) (fun r => r * g⁻¹)
    (closed g hg) (closed _ (inverse_fixes hg)) (fun _ _ => mul_inv_cancel_right _ _)
    (fun _ _ => inv_mul_cancel_right _ _) (fun _ _ => congrArg f (mul_assoc _ _ _).symm)

private theorem condition {Ω : Type*} [DecidableEq Ω] [Fintype Ω] [Nonempty Ω]
    (s : Finset Ω) (hs : s.Nonempty) (f : Ω → ℝ) (K : ℝ)
    (cost : ∀ π, π ∉ s → ∀ σ ∈ s, |f π - f σ| ≤ K) :
    |(𝔼 π, f π) - s.expect f| ≤ ((sᶜ.card : ℝ) / Fintype.card Ω) * K := by
  have center : (∑ π ∈ s, (f π - s.expect f)) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_mul_expect, sub_self]
  have split : (𝔼 π, f π) - s.expect f =
      (∑ π ∈ sᶜ, (f π - s.expect f)) / (Fintype.card Ω : ℝ) := by
    calc
      _ = 𝔼 π, (f π - s.expect f) := by
        rw [expect_sub_distrib, expect_const univ_nonempty]
      _ = _ := by
        rw [Fintype.expect_eq_sum_div_card, ← sum_add_sum_compl s, center, zero_add]
  rw [split, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card Ω) : (0 : ℝ) ≤ _), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro π hp
  have eq : f π - s.expect f = 𝔼 σ ∈ s, (f π - f σ) := by
    rw [expect_sub_distrib, expect_const hs]
  rw [eq]
  exact (abs_expect_le _ _).trans (expect_le hs (cost π (mem_compl.mp hp)))

private theorem changed_slots (fresh cavity : Finset A) (π σ g r : Perm A)
    (ha : ∀ i ∈ (univ : Finset A), π i ∉ fresh → σ i ∉ fresh → g (σ i) = π i)
    (hc : ∀ i ∈ cavity, σ i ∉ fresh) :
    (univ.filter fun i => (r * π) i ≠ (r * (g * σ)) i).card ≤ 2 * fresh.card ∧
    (cavity.filter fun i => (r * π) i ≠ (r * (g * σ)) i).card ≤ fresh.card := by
  have cover (i : A) (hne : (r * π) i ≠ (r * (g * σ)) i) (hp : π i ∉ fresh) :
      σ i ∈ fresh := by
    by_contra hs
    exact hne (congrArg r (ha i (mem_univ i) hp hs).symm)
  have image_mem (τ : Perm A) (i : A) (hi : τ i ∈ fresh) : i ∈ fresh.image τ.symm :=
    mem_image.mpr ⟨τ i, hi, τ.symm_apply_apply i⟩
  constructor
  · rw [two_mul]
    refine le_trans (card_le_card ?_)
      ((card_union_le (fresh.image π.symm) (fresh.image σ.symm)).trans
        (Nat.add_le_add card_image_le card_image_le))
    intro i hi
    by_cases hp : π i ∈ fresh
    · exact mem_union_left _ (image_mem π i hp)
    exact mem_union_right _ (image_mem σ i (cover i (mem_filter.mp hi).2 hp))
  · refine le_trans (card_le_card ?_) (card_image_le (s := fresh) (f := π.symm))
    intro i hi
    obtain ⟨hi, hne⟩ := mem_filter.mp hi
    apply image_mem
    by_contra hp
    exact hc i hi (cover i hne hp)

/-- Maximal-placement estimate. The conditioning event depends only on the
placement of the fresh labels and excludes them from the cavity. The cost
bound need only hold for matchings that are close in both indicated counts. -/
public theorem conditioning_bound (fresh cavity : Finset A) (good : Finset (Perm A))
    (hne : good.Nonempty)
    (stable : ∀ g : Perm A, (∀ x ∈ fresh, g x = x) → ∀ σ ∈ good, g * σ ∈ good)
    (avoid : ∀ σ ∈ good, ∀ i ∈ cavity, σ i ∉ fresh)
    (f : Perm A → ℝ) (K : ℝ)
    (cost : ∀ π σ : Perm A, π ∉ good → σ ∈ good →
      (univ.filter fun i => π i ≠ σ i).card ≤ 2 * fresh.card →
      (cavity.filter fun i => π i ≠ σ i).card ≤ fresh.card → |f π - f σ| ≤ K) :
    |(𝔼 π, f π) - good.expect f| ≤
      ((goodᶜ.card : ℝ) / Fintype.card (Perm A)) * K := by
  have all_stable : ∀ g : Perm A, (∀ x ∈ fresh, g x = x) →
      ∀ π ∈ (univ : Finset (Perm A)), g * π ∈ univ := fun _ _ _ _ => mem_univ _
  rw [← reindex all_stable f, ← reindex stable f]
  apply condition good hne
  intro π hp σ hs
  obtain ⟨g, hg, ha⟩ := align fresh univ π σ
  rw [← align_average hg f σ, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le (relabel_inhabited fresh) ?_)
  intro r hr
  have fix := (mem_filter.mp hr).2
  have hbad : r * π ∉ good := by
    intro h
    exact hp (by simpa only [inv_mul_cancel_left] using stable _ (inverse_fixes fix) _ h)
  obtain ⟨hslots, hcav⟩ := changed_slots fresh cavity π σ g r ha (avoid σ hs)
  exact cost _ _ hbad (stable _ fix _ (stable _ hg _ hs)) hslots hcav

end PlacementCoupling

