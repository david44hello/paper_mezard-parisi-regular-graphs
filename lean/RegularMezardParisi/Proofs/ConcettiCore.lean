-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proof of Proposition A.1 Core: Concetti Spin-Sum Factorizations and Supremum-CDF Approximation

Proves `prop_A1_concetti_factorization_and_sup_cdf_approx_proved` from Lean's standard
foundations alone.
-/

public section

open scoped BigOperators Topology

namespace RegularMezardParisi

private lemma spin_pair_pos (c m : ℝ) (hm1 : -1 ≤ m) (hm2 : m ≤ 1) :
    0 < ∑ σ : Bool, Real.exp (c * boolSign σ) * ((1 + m * boolSign σ) / 2) := by
  rw [Fintype.sum_bool]
  simp only [boolSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
  have h1 : 0 ≤ (1 + m) / 2 := by linarith
  have h2 : 0 ≤ (1 - m) / 2 := by linarith
  have he1 : 0 < Real.exp c := Real.exp_pos c
  have he2 : 0 < Real.exp (-c) := Real.exp_pos (-c)
  by_cases h : m = 1
  · subst h; linarith
  · have h2p : 0 < (1 - m) / 2 := by
      have : m < 1 := lt_of_le_of_ne hm2 h
      linarith
    have hprod1 : 0 ≤ Real.exp c * ((1 + m) / 2) := mul_nonneg he1.le h1
    have hprod2 : 0 < Real.exp (-c) * ((1 - m) / 2) := mul_pos he2 h2p
    linarith

private lemma spin_edge_pos (c m₁ m₂ : ℝ) (hm1l : -1 ≤ m₁) (hm1u : m₁ ≤ 1)
    (hm2l : -1 ≤ m₂) (hm2u : m₂ ≤ 1) :
    0 < ∑ σ₁ : Bool, ∑ σ₂ : Bool,
      Real.exp (c * boolSign σ₁ * boolSign σ₂) *
        ((1 + m₁ * boolSign σ₁) / 2) * ((1 + m₂ * boolSign σ₂) / 2) := by
  have hinner : ∀ σ₁ : Bool,
      0 < ∑ σ₂ : Bool, Real.exp (c * boolSign σ₁ * boolSign σ₂) * ((1 + m₂ * boolSign σ₂) / 2) :=
    fun σ₁ => spin_pair_pos (c * boolSign σ₁) m₂ hm2l hm2u
  have hrew : (∑ σ₁ : Bool, ∑ σ₂ : Bool,
        Real.exp (c * boolSign σ₁ * boolSign σ₂) *
          ((1 + m₁ * boolSign σ₁) / 2) * ((1 + m₂ * boolSign σ₂) / 2)) =
      ∑ σ₁ : Bool, ((1 + m₁ * boolSign σ₁) / 2) *
        ∑ σ₂ : Bool, Real.exp (c * boolSign σ₁ * boolSign σ₂) * ((1 + m₂ * boolSign σ₂) / 2) := by
    refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ₂ _ => by ring)
  rw [hrew, Fintype.sum_bool]
  have hp1 : 0 < ∑ σ₂ : Bool, Real.exp (c * boolSign true * boolSign σ₂) * ((1 + m₂ * boolSign σ₂) / 2) :=
    hinner true
  have hp2 : 0 < ∑ σ₂ : Bool, Real.exp (c * boolSign false * boolSign σ₂) * ((1 + m₂ * boolSign σ₂) / 2) :=
    hinner false
  have h1 : (1 + m₁ * boolSign true) / 2 = (1 + m₁) / 2 := by simp [boolSign]
  have h2 : (1 + m₁ * boolSign false) / 2 = (1 - m₁) / 2 := by simp [boolSign]; ring
  rw [h1, h2]
  have h1nn : 0 ≤ (1 + m₁) / 2 := by linarith
  by_cases h : m₁ = 1
  · subst h
    have ha : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
    have hb : (1 - (1 : ℝ)) / 2 = 0 := by norm_num
    rw [ha, hb]; linarith
  · have h2p : 0 < (1 - m₁) / 2 := by
      have : m₁ < 1 := lt_of_le_of_ne hm1u h
      linarith
    have ht1 : 0 ≤ (1 + m₁) / 2 *
        ∑ σ₂ : Bool, Real.exp (c * boolSign true * boolSign σ₂) * ((1 + m₂ * boolSign σ₂) / 2) :=
      mul_nonneg h1nn hp1.le
    have ht2 : 0 < (1 - m₁) / 2 *
        ∑ σ₂ : Bool, Real.exp (c * boolSign false * boolSign σ₂) * ((1 + m₂ * boolSign σ₂) / 2) :=
      mul_pos h2p hp2
    linarith

private def fin_add_bool_equiv (d : ℕ) :
    (Fin (d + d) → Bool) ≃ (Fin d → Bool) × (Fin d → Bool) where
  toFun σ := (fun i => σ (Fin.castAdd d i), fun i => σ (Fin.natAdd d i))
  invFun p := fun x => if hx : x.1 < d then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1 - d, by omega⟩
  left_inv σ := by
    funext x
    by_cases hx : x.1 < d
    · simp only [hx, ↓reduceDIte]
      congr 1
    · simp only [hx, ↓reduceDIte]
      congr 1; apply Fin.ext; simp only [Fin.val_natAdd]; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp only [Fin.val_castAdd, i.2, ↓reduceDIte]
    · simp only [Fin.val_natAdd, not_lt.mpr (Nat.le_add_right d i.1), ↓reduceDIte]
      congr 1; apply Fin.ext; simp

private def fin_two_bool_equiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun τ := (τ 0, τ 1)
  invFun p := fun i => if i.1 = 0 then p.1 else p.2
  left_inv τ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩; rfl

private def fin_add_pair_equiv (d : ℕ) :
    (Fin (d + d) → Bool) ≃ (Fin d → Bool × Bool) where
  toFun σ i := (σ (Fin.castAdd d i), σ (Fin.natAdd d i))
  invFun p := fun x => if hx : x.1 < d then (p ⟨x.1, hx⟩).1 else (p ⟨x.1 - d, by omega⟩).2
  left_inv σ := by
    funext x
    by_cases hx : x.1 < d
    · simp only [hx, ↓reduceDIte]
      congr 1
    · simp only [hx, ↓reduceDIte]
      congr 1; apply Fin.ext; simp only [Fin.val_natAdd]; omega
  right_inv p := by
    funext i
    ext
    · simp only [Fin.val_castAdd, i.2, ↓reduceDIte]
    · simp only [Fin.val_natAdd, not_lt.mpr (Nat.le_add_right d i.1), ↓reduceDIte]
      have hi : (⟨d + i.1 - d, by omega⟩ : Fin d) = i := by apply Fin.ext; simp
      rw [hi]

private lemma concettiPsiV_factor (d : ℕ) (β : ℝ) (J : Fin d → ℝ) (m : Fin (d + d) → ℝ)
    (hm : ∀ i, -1 ≤ m i ∧ m i ≤ 1) :
    concettiPsiV d β J m =
      2 * (d : ℝ) * Real.log 2 +
      Real.log (∑ τ₁ : Bool, ∏ i : Fin d, ∑ σ : Bool,
        Real.exp (β * J i * boolSign τ₁ * boolSign σ) *
          ((1 + m (Fin.castAdd d i) * boolSign σ) / 2)) +
      Real.log (∑ τ₂ : Bool, ∏ i : Fin d, ∑ σ : Bool,
        Real.exp (β * J i * boolSign τ₂ * boolSign σ) *
          ((1 + m (Fin.natAdd d i) * boolSign σ) / 2)) := by
  set S₁ : ℝ := ∑ τ₁ : Bool, ∏ i : Fin d, ∑ σ : Bool,
    Real.exp (β * J i * boolSign τ₁ * boolSign σ) *
      ((1 + m (Fin.castAdd d i) * boolSign σ) / 2)
  set S₂ : ℝ := ∑ τ₂ : Bool, ∏ i : Fin d, ∑ σ : Bool,
    Real.exp (β * J i * boolSign τ₂ * boolSign σ) *
      ((1 + m (Fin.natAdd d i) * boolSign σ) / 2)
  have hS₁_pos : 0 < S₁ :=
    Finset.sum_pos (fun τ₁ _ => Finset.prod_pos (fun i _ =>
      spin_pair_pos (β * J i * boolSign τ₁) (m (Fin.castAdd d i))
        (hm _).1 (hm _).2)) Finset.univ_nonempty
  have hS₂_pos : 0 < S₂ :=
    Finset.sum_pos (fun τ₂ _ => Finset.prod_pos (fun i _ =>
      spin_pair_pos (β * J i * boolSign τ₂) (m (Fin.natAdd d i))
        (hm _).1 (hm _).2)) Finset.univ_nonempty
  have hsum_eq : (∑ τ : Fin 2 → Bool, ∑ σ : Fin (d + d) → Bool,
        Real.exp (β * ∑ i : Fin d, J i *
          (boolSign (τ 0) * boolSign (σ (Fin.castAdd d i)) +
           boolSign (τ 1) * boolSign (σ (Fin.natAdd d i)))) *
        ∏ i : Fin (d + d), (1 + m i * boolSign (σ i))) =
      ((2 : ℝ) ^ (d + d)) * (S₁ * S₂) := by
    have hinner : ∀ τ : Fin 2 → Bool,
        (∑ σ : Fin (d + d) → Bool,
          Real.exp (β * ∑ i : Fin d, J i *
            (boolSign (τ 0) * boolSign (σ (Fin.castAdd d i)) +
             boolSign (τ 1) * boolSign (σ (Fin.natAdd d i)))) *
          ∏ i : Fin (d + d), (1 + m i * boolSign (σ i))) =
        ((2 : ℝ) ^ (d + d)) *
          ((∏ i : Fin d, ∑ σ : Bool,
              Real.exp (β * J i * boolSign (τ 0) * boolSign σ) *
                ((1 + m (Fin.castAdd d i) * boolSign σ) / 2)) *
           (∏ i : Fin d, ∑ σ : Bool,
              Real.exp (β * J i * boolSign (τ 1) * boolSign σ) *
                ((1 + m (Fin.natAdd d i) * boolSign σ) / 2))) := by
      intro τ
      rw [← Equiv.sum_comp (fin_add_bool_equiv d).symm]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (σ₁ σ₂ : Fin d → Bool),
          Real.exp (β * ∑ i : Fin d, J i *
            (boolSign (τ 0) * boolSign ((fin_add_bool_equiv d).symm (σ₁, σ₂) (Fin.castAdd d i)) +
             boolSign (τ 1) * boolSign ((fin_add_bool_equiv d).symm (σ₁, σ₂) (Fin.natAdd d i)))) *
          ∏ i : Fin (d + d), (1 + m i * boolSign ((fin_add_bool_equiv d).symm (σ₁, σ₂) i)) =
          ((2 : ℝ) ^ (d + d)) *
            ((∏ i : Fin d, Real.exp (β * J i * boolSign (τ 0) * boolSign (σ₁ i)) *
                ((1 + m (Fin.castAdd d i) * boolSign (σ₁ i)) / 2)) *
             (∏ i : Fin d, Real.exp (β * J i * boolSign (τ 1) * boolSign (σ₂ i)) *
                ((1 + m (Fin.natAdd d i) * boolSign (σ₂ i)) / 2))) := by
        intro σ₁ σ₂
        have hcast : ∀ i : Fin d,
            (fin_add_bool_equiv d).symm (σ₁, σ₂) (Fin.castAdd d i) = σ₁ i := by
          intro i; simp [fin_add_bool_equiv]
        have hnat : ∀ i : Fin d,
            (fin_add_bool_equiv d).symm (σ₁, σ₂) (Fin.natAdd d i) = σ₂ i := by
          intro i
          simp only [fin_add_bool_equiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd,
            not_lt.mpr (Nat.le_add_right d i.1), ↓reduceDIte]
          congr 1; apply Fin.ext; simp
        rw [Fin.prod_univ_add]
        simp_rw [hcast, hnat]
        have hexp : Real.exp (β * ∑ i : Fin d, J i *
              (boolSign (τ 0) * boolSign (σ₁ i) + boolSign (τ 1) * boolSign (σ₂ i))) =
            (∏ i : Fin d, Real.exp (β * J i * boolSign (τ 0) * boolSign (σ₁ i))) *
            (∏ i : Fin d, Real.exp (β * J i * boolSign (τ 1) * boolSign (σ₂ i))) := by
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun i _ => by ring)
        have h2a : ∏ i : Fin d, (1 + m (Fin.castAdd d i) * boolSign (σ₁ i)) =
            (2 : ℝ) ^ d * ∏ i : Fin d, ((1 + m (Fin.castAdd d i) * boolSign (σ₁ i)) / 2) := by
          have : (2 : ℝ) ^ d = ∏ _i : Fin d, (2 : ℝ) := by simp
          rw [this, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => by ring)
        have h2b : ∏ i : Fin d, (1 + m (Fin.natAdd d i) * boolSign (σ₂ i)) =
            (2 : ℝ) ^ d * ∏ i : Fin d, ((1 + m (Fin.natAdd d i) * boolSign (σ₂ i)) / 2) := by
          have : (2 : ℝ) ^ d = ∏ _i : Fin d, (2 : ℝ) := by simp
          rw [this, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => by ring)
        rw [hexp, h2a, h2b, Finset.prod_mul_distrib, Finset.prod_mul_distrib, pow_add]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul]
      let g₁ : Fin d → Bool → ℝ := fun i b =>
        Real.exp (β * J i * boolSign (τ 0) * boolSign b) *
          ((1 + m (Fin.castAdd d i) * boolSign b) / 2)
      let g₂ : Fin d → Bool → ℝ := fun i b =>
        Real.exp (β * J i * boolSign (τ 1) * boolSign b) *
          ((1 + m (Fin.natAdd d i) * boolSign b) / 2)
      change (∑ σ₁ : Fin d → Bool, ∏ i : Fin d, g₁ i (σ₁ i)) *
          (∑ σ₂ : Fin d → Bool, ∏ i : Fin d, g₂ i (σ₂ i)) =
          (∏ i : Fin d, ∑ b : Bool, g₁ i b) * (∏ i : Fin d, ∑ b : Bool, g₂ i b)
      rw [← Fintype.prod_sum g₁, ← Fintype.prod_sum g₂]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp fin_two_bool_equiv.symm, Fintype.sum_prod_type]
    have h0 : ∀ p : Bool × Bool, fin_two_bool_equiv.symm p 0 = p.1 := fun _ => rfl
    have h1 : ∀ p : Bool × Bool, fin_two_bool_equiv.symm p 1 = p.2 := fun _ => rfl
    simp_rw [h0, h1]
    rw [← Finset.sum_mul_sum]
  rw [concettiPsiV, hsum_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + d) := pow_pos (by norm_num) _
  rw [Real.log_mul h2pos.ne' (mul_pos hS₁_pos hS₂_pos).ne',
    Real.log_mul hS₁_pos.ne' hS₂_pos.ne', Real.log_pow]
  push_cast
  ring

private lemma concettiPsiE_factor (d : ℕ) (β : ℝ) (J : Fin d → ℝ) (m : Fin (d + d) → ℝ)
    (hm : ∀ i, -1 ≤ m i ∧ m i ≤ 1) :
    concettiPsiE d β J m =
      2 * (d : ℝ) * Real.log 2 +
      ∑ i : Fin d, Real.log (∑ σ₁ : Bool, ∑ σ₂ : Bool,
        Real.exp (β * J i * boolSign σ₁ * boolSign σ₂) *
          ((1 + m (Fin.castAdd d i) * boolSign σ₁) / 2) *
          ((1 + m (Fin.natAdd d i) * boolSign σ₂) / 2)) := by
  set F : Fin d → ℝ := fun i => ∑ σ₁ : Bool, ∑ σ₂ : Bool,
    Real.exp (β * J i * boolSign σ₁ * boolSign σ₂) *
      ((1 + m (Fin.castAdd d i) * boolSign σ₁) / 2) *
      ((1 + m (Fin.natAdd d i) * boolSign σ₂) / 2)
  have hF_pos : ∀ i : Fin d, 0 < F i := fun i =>
    spin_edge_pos (β * J i) (m (Fin.castAdd d i)) (m (Fin.natAdd d i))
      (hm _).1 (hm _).2 (hm _).1 (hm _).2
  have hsum_eq : (∑ σ : Fin (d + d) → Bool,
        Real.exp (β * ∑ i : Fin d, J i *
          (boolSign (σ (Fin.castAdd d i)) * boolSign (σ (Fin.natAdd d i)))) *
        ∏ i : Fin (d + d), (1 + m i * boolSign (σ i))) =
      ((2 : ℝ) ^ (d + d)) * ∏ i : Fin d, F i := by
    rw [← Equiv.sum_comp (fin_add_pair_equiv d).symm]
    have hterm : ∀ p : Fin d → Bool × Bool,
        Real.exp (β * ∑ i : Fin d, J i *
          (boolSign ((fin_add_pair_equiv d).symm p (Fin.castAdd d i)) *
           boolSign ((fin_add_pair_equiv d).symm p (Fin.natAdd d i)))) *
        ∏ i : Fin (d + d), (1 + m i * boolSign ((fin_add_pair_equiv d).symm p i)) =
        ((2 : ℝ) ^ (d + d)) * ∏ i : Fin d,
          (Real.exp (β * J i * boolSign (p i).1 * boolSign (p i).2) *
            ((1 + m (Fin.castAdd d i) * boolSign (p i).1) / 2) *
            ((1 + m (Fin.natAdd d i) * boolSign (p i).2) / 2)) := by
      intro p
      have hcast : ∀ i : Fin d,
          (fin_add_pair_equiv d).symm p (Fin.castAdd d i) = (p i).1 := by
        intro i; simp [fin_add_pair_equiv]
      have hnat : ∀ i : Fin d,
          (fin_add_pair_equiv d).symm p (Fin.natAdd d i) = (p i).2 := by
        intro i
        simp only [fin_add_pair_equiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd,
          not_lt.mpr (Nat.le_add_right d i.1), ↓reduceDIte]
        have hi : (⟨d + i.1 - d, by omega⟩ : Fin d) = i := by apply Fin.ext; simp
        rw [hi]
      rw [Fin.prod_univ_add]
      simp_rw [hcast, hnat]
      have hexp : Real.exp (β * ∑ i : Fin d, J i * (boolSign (p i).1 * boolSign (p i).2)) =
          ∏ i : Fin d, Real.exp (β * J i * boolSign (p i).1 * boolSign (p i).2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun i _ => by ring)
      have h2a : ∏ i : Fin d, (1 + m (Fin.castAdd d i) * boolSign (p i).1) =
          (2 : ℝ) ^ d * ∏ i : Fin d, ((1 + m (Fin.castAdd d i) * boolSign (p i).1) / 2) := by
        have : (2 : ℝ) ^ d = ∏ _i : Fin d, (2 : ℝ) := by simp
        rw [this, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => by ring)
      have h2b : ∏ i : Fin d, (1 + m (Fin.natAdd d i) * boolSign (p i).2) =
          (2 : ℝ) ^ d * ∏ i : Fin d, ((1 + m (Fin.natAdd d i) * boolSign (p i).2) / 2) := by
        have : (2 : ℝ) ^ d = ∏ _i : Fin d, (2 : ℝ) := by simp
        rw [this, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => by ring)
      rw [hexp, h2a, h2b, Finset.prod_mul_distrib, Finset.prod_mul_distrib, pow_add]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    let g : Fin d → Bool × Bool → ℝ := fun i q =>
      Real.exp (β * J i * boolSign q.1 * boolSign q.2) *
        ((1 + m (Fin.castAdd d i) * boolSign q.1) / 2) *
        ((1 + m (Fin.natAdd d i) * boolSign q.2) / 2)
    change ∑ p : Fin d → Bool × Bool, ∏ i : Fin d, g i (p i) = ∏ i : Fin d, F i
    rw [← Fintype.prod_sum g]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [concettiPsiE, hsum_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + d) := pow_pos (by norm_num) _
  have hPpos : 0 < ∏ i : Fin d, F i := Finset.prod_pos (fun i _ => hF_pos i)
  rw [Real.log_mul h2pos.ne' hPpos.ne', Real.log_pow,
    Real.log_prod (fun i _ => (hF_pos i).ne')]
  push_cast
  ring

private lemma supCdfApprox_props (G : ℝ → ℝ) (n : ℕ) (hG : IsCDFOnUnit G) :
    IsStrictStepCDF (supCdfApprox G n) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |supCdfApprox G n t - G t| ≤ 2 / ((n : ℝ) + 2) := by
  rcases hG with ⟨hMono, hRange, hOne, hRC⟩
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfl_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (0 : ℤ) ≤ ⌊(n : ℝ) * G t⌋ ∧ ⌊(n : ℝ) * G t⌋ ≤ (n : ℤ) := by
    intro t ht
    rcases hRange t ht with ⟨h0, h1⟩
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) h0)
    · exact Int.floor_le_iff.mpr (by
        have hle : (n : ℝ) * G t ≤ (n : ℝ) := by nlinarith
        push_cast; linarith)
  have hstrict : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < supCdfApprox G n t ∧ supCdfApprox G n t < 1 := by
    intro t ht
    have hfl := hfl_bounds t ⟨ht.1, ht.2.le⟩
    have hfl_lo : (0 : ℝ) ≤ (⌊(n : ℝ) * G t⌋ : ℝ) := by exact_mod_cast hfl.1
    have hfl_hi : (⌊(n : ℝ) * G t⌋ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfl.2
    simp only [supCdfApprox, ht.2, ↓reduceIte]
    constructor
    · exact div_pos (by linarith) hn2_pos
    · rw [div_lt_one hn2_pos]; linarith
  have hMono_n : MonotoneOn (supCdfApprox G n) (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    by_cases hy1 : y < 1
    · have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
      simp only [supCdfApprox, hx1, hy1, ↓reduceIte]
      apply div_le_div_of_nonneg_right _ hn2_pos.le
      have hGxy : (n : ℝ) * G x ≤ (n : ℝ) * G y :=
        mul_le_mul_of_nonneg_left (hMono hx hy hxy) (Nat.cast_nonneg n)
      have hfl : (⌊(n : ℝ) * G x⌋ : ℝ) ≤ (⌊(n : ℝ) * G y⌋ : ℝ) := by
        exact_mod_cast Int.floor_mono hGxy
      linarith
    · have hy_eq : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
      subst hy_eq
      simp only [supCdfApprox, lt_self_iff_false, ↓reduceIte]
      by_cases hx1 : x < 1
      · exact (hstrict x ⟨hx.1, hx1⟩).2.le
      · simp [hx1]
  have hRange_n : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ supCdfApprox G n t ∧ supCdfApprox G n t ≤ 1 := by
    intro t ht
    by_cases ht1 : t < 1
    · have hs := hstrict t ⟨ht.1, ht1⟩
      exact ⟨hs.1.le, hs.2.le⟩
    · simp [supCdfApprox, ht1]
  have hOne_n : supCdfApprox G n 1 = 1 := by simp [supCdfApprox]
  have hRC_n : ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt (supCdfApprox G n) (Set.Ici t) t := by
    intro t ht
    have hlt_fl : (n : ℝ) * G t < (⌊(n : ℝ) * G t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hcont_mul : ContinuousWithinAt (fun s => (n : ℝ) * G s) (Set.Ici t) t :=
      continuousWithinAt_const.mul (hRC t ht)
    have h_ev1 : ∀ᶠ s in 𝓝[Set.Ici t] t, (n : ℝ) * G s < (⌊(n : ℝ) * G t⌋ : ℝ) + 1 :=
      hcont_mul.eventually (Iio_mem_nhds hlt_fl)
    have h_ev2 : ∀ᶠ s in 𝓝[Set.Ici t] t, s < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds ht.2)
    have h_ev3 : ∀ᶠ s in 𝓝[Set.Ici t] t, t ≤ s := self_mem_nhdsWithin
    have h_const : ∀ᶠ s in 𝓝[Set.Ici t] t, supCdfApprox G n s = supCdfApprox G n t := by
      filter_upwards [h_ev1, h_ev2, h_ev3] with s hs1 hs2 hs3
      have hGts : G t ≤ G s := hMono ⟨ht.1, ht.2.le⟩ ⟨le_trans ht.1 hs3, hs2.le⟩ hs3
      have hge : (⌊(n : ℝ) * G t⌋ : ℤ) ≤ ⌊(n : ℝ) * G s⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left hGts (Nat.cast_nonneg n))
      have hle : ⌊(n : ℝ) * G s⌋ ≤ ⌊(n : ℝ) * G t⌋ :=
        Int.floor_le_iff.mpr (by exact_mod_cast hs1)
      have heq : ⌊(n : ℝ) * G s⌋ = ⌊(n : ℝ) * G t⌋ := le_antisymm hle hge
      simp only [supCdfApprox, hs2, ht.2, ↓reduceIte, heq]
    exact continuousWithinAt_const.congr_of_eventuallyEq h_const rfl
  have hFin : (supCdfApprox G n '' Set.Ico (0 : ℝ) 1).Finite := by
    have hsub : supCdfApprox G n '' Set.Ico (0 : ℝ) 1 ⊆
        (fun k : ℕ => (1 + (k : ℝ)) / ((n : ℝ) + 2)) '' (Finset.range (n + 1) : Set ℕ) := by
      rintro y ⟨t, ht, rfl⟩
      have hfl := hfl_bounds t ⟨ht.1, ht.2.le⟩
      refine ⟨⌊(n : ℝ) * G t⌋.toNat, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · simp only [supCdfApprox, ht.2, ↓reduceIte]
        have hcast : ((⌊(n : ℝ) * G t⌋.toNat : ℕ) : ℝ) = (⌊(n : ℝ) * G t⌋ : ℝ) := by
          have : (⌊(n : ℝ) * G t⌋.toNat : ℤ) = ⌊(n : ℝ) * G t⌋ := Int.toNat_of_nonneg hfl.1
          exact_mod_cast this
        rw [hcast]
    exact ((Finset.finite_toSet (Finset.range (n + 1))).image _).subset hsub
  refine ⟨⟨⟨hMono_n, hRange_n, hOne_n, hRC_n⟩, hstrict, hFin⟩, ?_⟩
  intro t ht
  by_cases ht1 : t < 1
  · simp only [supCdfApprox, ht1, ↓reduceIte]
    rcases hRange t ht with ⟨hG0, hG1⟩
    have hfl_le : (⌊(n : ℝ) * G t⌋ : ℝ) ≤ (n : ℝ) * G t := Int.floor_le _
    have hfl_gt : (n : ℝ) * G t - 1 < (⌊(n : ℝ) * G t⌋ : ℝ) := Int.sub_one_lt_floor _
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, show -(2 / ((n : ℝ) + 2)) + G t = (-2 + ((n : ℝ) + 2) * G t) / ((n : ℝ) + 2) by
        field_simp [hn2_pos.ne']]
      apply div_le_div_of_nonneg_right _ hn2_pos.le
      nlinarith
    · rw [sub_le_iff_le_add, show 2 / ((n : ℝ) + 2) + G t = (2 + ((n : ℝ) + 2) * G t) / ((n : ℝ) + 2) by
        field_simp [hn2_pos.ne']]
      apply div_le_div_of_nonneg_right _ hn2_pos.le
      nlinarith
  · have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
    subst ht_eq
    rw [hOne_n, hOne, sub_self, abs_zero]
    exact div_nonneg (by norm_num) hn2_pos.le

/-- Complete proof of Proposition A.1 core (`prop_A1_concetti_factorization_and_sup_cdf_approx`). -/
theorem prop_A1_concetti_factorization_and_sup_cdf_approx_proved :
    (∀ (d : ℕ) (β : ℝ) (J : Fin d → ℝ) (m : Fin (d + d) → ℝ),
      (∀ i, -1 ≤ m i ∧ m i ≤ 1) →
      concettiPsiV d β J m =
        2 * (d : ℝ) * Real.log 2 +
        Real.log (∑ τ₁ : Bool, ∏ i : Fin d, ∑ σ : Bool,
          Real.exp (β * J i * boolSign τ₁ * boolSign σ) *
            ((1 + m (Fin.castAdd d i) * boolSign σ) / 2)) +
        Real.log (∑ τ₂ : Bool, ∏ i : Fin d, ∑ σ : Bool,
          Real.exp (β * J i * boolSign τ₂ * boolSign σ) *
            ((1 + m (Fin.natAdd d i) * boolSign σ) / 2)) ∧
      concettiPsiE d β J m =
        2 * (d : ℝ) * Real.log 2 +
        ∑ i : Fin d, Real.log (∑ σ₁ : Bool, ∑ σ₂ : Bool,
          Real.exp (β * J i * boolSign σ₁ * boolSign σ₂) *
            ((1 + m (Fin.castAdd d i) * boolSign σ₁) / 2) *
            ((1 + m (Fin.natAdd d i) * boolSign σ₂) / 2)) ∧
      concettiPsiV d 0 J m - concettiPsiE d 0 J m = 2 * Real.log 2) ∧
    (∀ (G : ℝ → ℝ) (n : ℕ), IsCDFOnUnit G →
      IsStrictStepCDF (supCdfApprox G n) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |supCdfApprox G n t - G t| ≤ 2 / ((n : ℝ) + 2)) := by
  refine ⟨?_, ?_⟩
  · intro d β J m hm
    refine ⟨concettiPsiV_factor d β J m hm, concettiPsiE_factor d β J m hm, ?_⟩
    rw [concettiPsiV_factor d 0 J m hm, concettiPsiE_factor d 0 J m hm]
    have h1 : ∀ a : ℝ, (∑ σ : Bool, Real.exp 0 * ((1 + a * boolSign σ) / 2)) = 1 := by
      intro a; rw [Fintype.sum_bool]; simp [boolSign]; ring
    have h2 : ∀ a b : ℝ,
        (∑ σ₁ : Bool, ∑ σ₂ : Bool,
          Real.exp 0 * ((1 + a * boolSign σ₁) / 2) * ((1 + b * boolSign σ₂) / 2)) = 1 := by
      intro a b; rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; simp [boolSign]; ring
    have h1' : ∀ (τ : Bool) (i : Fin d),
        (∑ σ : Bool, Real.exp (0 * J i * boolSign τ * boolSign σ) *
          ((1 + m (Fin.castAdd d i) * boolSign σ) / 2)) = 1 := by
      intro τ i; simpa [zero_mul] using h1 (m (Fin.castAdd d i))
    have h1'' : ∀ (τ : Bool) (i : Fin d),
        (∑ σ : Bool, Real.exp (0 * J i * boolSign τ * boolSign σ) *
          ((1 + m (Fin.natAdd d i) * boolSign σ) / 2)) = 1 := by
      intro τ i; simpa [zero_mul] using h1 (m (Fin.natAdd d i))
    have h2' : ∀ i : Fin d,
        (∑ σ₁ : Bool, ∑ σ₂ : Bool, Real.exp (0 * J i * boolSign σ₁ * boolSign σ₂) *
          ((1 + m (Fin.castAdd d i) * boolSign σ₁) / 2) *
          ((1 + m (Fin.natAdd d i) * boolSign σ₂) / 2)) = 1 := by
      intro i; simpa [zero_mul] using h2 (m (Fin.castAdd d i)) (m (Fin.natAdd d i))
    simp_rw [h1', h1'', h2']
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Real.log_one]
    push_cast
    ring
  · exact supCdfApprox_props

end RegularMezardParisi
