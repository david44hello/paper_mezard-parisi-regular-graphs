-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import RegularMezardParisi.Proofs.ConfigVariance
import all RegularMezardParisi.Proofs.Permutation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

open Equiv ProbabilityTheory PermutationExposure

/- Hoeffding's lemma for a function on a nonempty finite cell. -/
private theorem exp_cell {Ω : Type*} (s : Finset Ω) (hs : s.Nonempty)
    (G : Ω → ℝ) (a c t : ℝ) (hc : 0 ≤ c)
    (hr : ∀ x ∈ s, G x ∈ Set.Icc a (a+2*c)) :
    (∑ x ∈ s, Real.exp (t * (G x - s.expect G))) ≤
      s.card * Real.exp (c^2 * t^2 / 2) := by
  classical
  let _ : MeasurableSpace s := ⊤
  let _ : MeasurableSingletonClass s := ⟨fun _ => trivial⟩
  let μ := Measure.uniformOfFinset (univ : Finset s)
  have hp := card_pos.mpr hs
  let _ : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self (by positivity : (s.card : ENNReal) ≠ 0)
      (by simp)]
  have avg (F : Ω → ℝ) : (∫ x : s, F x.val ∂μ) = s.expect F := by
    rw [integral_fintype .of_finite, expect_eq_sum_div_card, div_eq_inv_mul,
      sum_subtype s (p:=fun x => x ∈ s) (fun _ => Iff.rfl), mul_sum]
    apply sum_congr rfl
    intro x _
    simp [μ, measureReal_def]
  let X (x : s) := G x.val - s.expect G
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ x ∂μ, X x ∈ Set.Icc (a-s.expect G) (a+2*c-s.expect G) := by
    filter_upwards with x
    exact ⟨sub_le_sub (hr x.val x.property).1 le_rfl, sub_le_sub (hr x.val x.property).2 le_rfl⟩
  have hz : ∫ x, X x ∂μ = 0 := by
    rw [show (∫ x, X x ∂μ) = s.expect (fun i => G i - s.expect G) from avg (fun i => G i - s.expect G),
      expect_sub_distrib, expect_const hs, sub_self]
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hz).mgf_le t
  have he : (a+2*c-s.expect G)-(a-s.expect G) = 2*c := by ring
  unfold mgf at h
  rw [avg (fun i => Real.exp (t * (G i - s.expect G))), he] at h
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2*c by positivity),
    mul_div_cancel_left₀ c (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [← card_mul_expect]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private theorem exp_exposure {A : Type*} [DecidableEq A] (f : Perm A → ℝ) (c : A → ℝ)
    (hswap : ∀ π : Perm A, ∀ i j : A, |f π - f (π * swap i j)| ≤ c i + c j)
    (t : ℝ) (free : Finset A) (s : Finset (Perm A)) (h : Cell free s) :
    (∑ π ∈ s, Real.exp (t * (f π - s.expect f))) ≤
      s.card * Real.exp ((∑ j ∈ free, (c j)^2) * t^2 / 2) := by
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
    let V := s.image (fun π => π i)
    have map : ∀ π ∈ s, (fun σ : Perm A => σ i) π ∈ V := fun _ hp => mem_image_of_mem _ hp
    have ne (x : A) (hx : x ∈ V) : (fibre s i x).Nonempty := by
      obtain ⟨π, hp, rfl⟩ := mem_image.mp hx
      exact ⟨π, mem_filter.mpr ⟨hp, rfl⟩⟩
    let G (π : Perm A) := (fibre s i (π i)).expect f
    have fixed (x : A) (π : Perm A) (hp : π ∈ fibre s i x) : G π = (fibre s i x).expect f :=
      congrArg (fun z => (fibre s i z).expect f) (mem_filter.mp hp).2
    have eq : s.expect G = s.expect f := by
      rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← sum_fiberwise_of_maps_to map G,
        ← sum_fiberwise_of_maps_to map f]
      congr 1
      apply sum_congr rfl
      intro x _
      change (∑ π ∈ fibre s i x, G π) = ∑ π ∈ fibre s i x, f π
      rw [sum_congr rfl (fixed x), sum_const, nsmul_eq_mul, card_mul_expect]
    obtain ⟨y, hy, hmin⟩ := V.exists_min_image (fun x => (fibre s i x).expect f) (hs.image _)
    have hc : 0 ≤ c i := by
      have h' := (abs_nonneg _).trans (hswap 1 i i)
      linarith
    have outer := exp_cell s hs G ((fibre s i y).expect f) (c i) t hc
      (fun π hp => ⟨hmin _ (map π hp),
       compare_means h hi (ne _ (map π hp)) (ne _ hy) f c hswap hmax⟩)
    rw [eq] at outer
    let v := (∑ j ∈ free.erase i, (c j)^2) * t^2 / 2
    calc
      _ ≤ ∑ π ∈ s, Real.exp (t*(G π - s.expect f)) * Real.exp v := by
        rw [← sum_fiberwise_of_maps_to map, ← sum_fiberwise_of_maps_to map
          (fun π => Real.exp (t*(G π - s.expect f)) * Real.exp v)]
        apply sum_le_sum
        intro x _
        let b := (fibre s i x).expect f
        calc
          _ = (∑ π ∈ fibre s i x, Real.exp (t*(f π - b))) * Real.exp (t*(b - s.expect f)) := by
            rw [sum_mul]
            apply sum_congr rfl
            intro π _
            rw [← Real.exp_add]
            congr 1
            ring
          _ ≤ (fibre s i x).card * Real.exp v * Real.exp (t*(b - s.expect f)) :=
            mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hi) _ (subcell h i x))
              (Real.exp_pos _).le
          _ = _ := by
            rw [mul_right_comm, mul_assoc, ← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun π hp => by rw [fixed x π hp]
      _ ≤ _ := by
        rw [← sum_mul]
        apply (mul_le_mul_of_nonneg_right outer (Real.exp_pos v).le).trans
        apply le_of_eq
        rw [mul_assoc, ← Real.exp_add, ← sum_erase_add free (fun j => c j ^ 2) hi]
        unfold v
        congr 2
        ring

/-- Exponential estimate for the weighted permutation exposure. -/
theorem permutation_mgf {A : Type*} [DecidableEq A] [Fintype A]
    (f : Perm A → ℝ) (c : A → ℝ)
    (hswap : ∀ π : Perm A, ∀ i j : A, |f π - f (π * swap i j)| ≤ c i + c j)
    (t : ℝ) :
    (𝔼 π, Real.exp (t * (f π - 𝔼 σ, f σ))) ≤
      Real.exp ((∑ j, (c j)^2) * t^2 / 2) := by
  have h : Cell (univ : Finset A) univ :=
    ⟨fun _ _ _ _ i hi => False.elim (hi (mem_univ i)), fun _ _ _ _ _ _ => mem_univ _⟩
  rw [Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm]
  simpa only [card_univ] using exp_exposure f c hswap t _ _ h

private theorem two_sided {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) (v u : ℝ)
    (hv : 0 < v) (hu : 0 < u)
    (h : ∀ t : ℝ, (𝔼 x, Real.exp (t * X x)) ≤ Real.exp (v*t^2/2)) :
    (((univ.filter fun x => u ≤ |X x|).card : ℝ) / Fintype.card Ω) ≤
      2 * Real.exp (-(u^2)/(2*v)) := by
  let t := u/v
  have ht : 0 < t := by unfold t; positivity
  have he (x : Ω) : (if u ≤ |X x| then (1:ℝ) else 0) * Real.exp (t*u) ≤
      Real.exp (t*X x) + Real.exp (-t*X x) := by
    split
    next hx =>
      rw [one_mul]
      rcases le_abs.mp hx with hx | hx
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · rw [neg_mul, ← mul_neg]
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    next => rw [zero_mul]; positivity
  have hmean := expect_le_expect (s:=univ) (fun x _ => he x)
  rw [← expect_mul, expect_add_distrib, Fintype.expect_eq_sum_div_card,
    sum_boole (fun x => u ≤ |X x|)] at hmean
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*u))
  refine (hmean.trans (add_le_add (h t) (h (-t)))).trans (le_of_eq ?_)
  rw [neg_sq, ← two_mul, mul_assoc, ← Real.exp_add]
  have hid : v*t^2/2 = -(u^2)/(2*v) + t*u := by
    unfold t
    field_simp
    ring
  rw [hid]

/-- Two-sided concentration over the uniform configuration matching,
for fixed bounded interactions and arbitrary fixed fields. -/
theorem config_concentration {N M p q : ℕ} {d : Fin N → ℕ}
    (e : Fin (M*p) ≃ HalfEdge d)
    (θ : Fin M → (Fin p → Fin q) → ℝ) (h : Fin N → Fin q → ℝ)
    (B u : ℝ) (hq : 0 < q) (hB : 0 < B) (hsize : 0 < M*p)
    (hb : ∀ j s, |θ j s| ≤ B) (hu : 0 < u) :
    (((univ.filter fun π : Fin (M*p) ≃ HalfEdge d =>
        u ≤ |Real.log (configPartitionFn π θ h) - cmAvgLogZ (d:=d) θ h|).card : ℝ) /
      Fintype.card (Fin (M*p) ≃ HalfEdge d)) ≤
      2 * Real.exp (-(u^2)/(8*B^2*(M*p:ℕ))) := by
  let _ : Nonempty (Fin (M*p) ≃ HalfEdge d) := ⟨e⟩
  let f (π : Fin (M*p) ≃ HalfEdge d) := Real.log (configPartitionFn π θ h)
  let g (π : Perm (Fin (M*p))) := f (π.trans e)
  let reindex : Perm (Fin (M*p)) ≃ (Fin (M*p) ≃ HalfEdge d) :=
    equivCongr (Equiv.refl _) e
  have mean : (𝔼 π, g π) = cmAvgLogZ (d:=d) θ h := by
    rw [Fintype.expect_equiv reindex g f (fun _ => rfl), Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
    rfl
  rw [show 8*B^2*((M*p:ℕ):ℝ) = 2*(4*B^2*((M*p:ℕ):ℝ)) by ring]
  refine two_sided (fun π => f π - cmAvgLogZ (d:=d) θ h) _ u
    (mul_pos (by positivity) (Nat.cast_pos.mpr hsize)) hu ?_
  intro t
  have hv := permutation_mgf g (fun _ => 2*B) (by
    intro π i j
    rw [show 2*B+2*B = 4*B by ring]
    exact config_switch (π.trans e) θ h B hq hB.le hb i j) t
  rw [mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((M*p:ℕ):ℝ) * (2*B)^2 = 4*B^2*((M*p:ℕ):ℝ) by ring] at hv
  exact le_trans (le_of_eq (Fintype.expect_equiv reindex
    (fun π => Real.exp (t * (g π - cmAvgLogZ (d:=d) θ h)))
    (fun π => Real.exp (t * (f π - cmAvgLogZ (d:=d) θ h))) (fun _ => rfl)).symm) hv

end RegularMezardParisi
