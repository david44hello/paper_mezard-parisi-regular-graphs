-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

/- Sign reversal in a coordinate missed by the expansion map annihilates
its contribution. The maps missing no coordinate are exactly permutations. -/
private theorem vanished_term {k : ℕ} (X : Fin k → ℝ) (u : Fin k → Fin k)
    (j : Fin k) (hj : ∀ i, u i ≠ j) :
    (∑ s : Fin k → Bool, (∏ i, boolSign (s i)) *
      ∏ i, (boolSign (s (u i)) * X (u i))) = 0 := by
  let flip (s : Fin k → Bool) (i : Fin k) := if i = j then !(s i) else s i
  have inv : Function.Involutive flip := by
    intro s
    funext i
    by_cases h : i = j <;> simp [flip, h]
  let term (s : Fin k → Bool) := (∏ i, boolSign (s i)) *
    ∏ i, (boolSign (s (u i)) * X (u i))
  have neg (s : Fin k → Bool) : term (flip s) = -term s := by
    have pr : (∏ i, boolSign (flip s i)) = -(∏ i, boolSign (s i)) := by
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ (fun i => boolSign (s i)) (mem_univ j)]
      have hprod : (∏ i ∈ univ.erase j, boolSign (flip s i)) =
          ∏ i ∈ univ.erase j, boolSign (s i) := by
        apply prod_congr rfl
        intro i hi
        simp [flip, (mem_erase.mp hi).1]
      rw [hprod]
      have hsg : boolSign (flip s j) = -boolSign (s j) := by
        simp only [flip, ite_true]
        cases s j <;> simp [boolSign]
      rw [hsg, neg_mul]
    unfold term
    rw [pr, neg_mul]
    have he (i : Fin k) : flip s (u i) = s (u i) := by simp [flip, hj i]
    simp_rw [he]
  have h := Equiv.sum_comp (Function.Involutive.toPerm flip inv) term
  change (∑ s, term (flip s)) = ∑ s, term s at h
  simp_rw [neg, sum_neg_distrib] at h
  change (∑ s, term s) = 0
  linarith

private theorem signs_sum {k : ℕ} (X : Fin k → ℝ) :
    (∑ s : Fin k → Bool, (∏ i, boolSign (s i)) *
      (∑ i, boolSign (s i) * X i)^k) =
      k.factorial * ((2:ℝ)^k * ∏ i, X i) := by
  classical
  simp_rw [Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  let good := (univ : Finset (Fin k → Fin k)).filter Function.Bijective
  have count : good.card = k.factorial := by
    have h : good = univ.image (fun e : Equiv.Perm (Fin k) => (e : Fin k → Fin k)) := by
      ext u
      constructor
      · intro hu
        exact mem_image.mpr ⟨Equiv.ofBijective u (mem_filter.mp hu).2, mem_univ _, rfl⟩
      · intro hu
        obtain ⟨e, _, rfl⟩ := mem_image.mp hu
        exact mem_filter.mpr ⟨mem_univ _, e.bijective⟩
    rw [h, card_image_of_injective _ (fun _ _ he => Equiv.ext (congrFun he)), card_univ,
      Fintype.card_perm, Fintype.card_fin]
  rw [← count, ← nsmul_eq_mul, ← sum_const]
  apply Eq.trans (sum_subset (show good ⊆ univ from subset_univ _) ?_).symm
  · apply sum_congr rfl
    intro u hu
    let e := Equiv.ofBijective u (mem_filter.mp hu).2
    have hv (s : Fin k → Bool) : (∏ i, boolSign (s i)) *
        (∏ i, (boolSign (s (u i)) * X (u i))) = ∏ i, X i := by
      rw [show (∏ i, (boolSign (s (u i)) * X (u i))) =
          ∏ i, (boolSign (s i) * X i) from e.prod_comp (fun i => boolSign (s i) * X i),
        ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      cases s i <;> simp [boolSign]
    simp_rw [hv]
    simp [nsmul_eq_mul]
  · intro u hu hbad
    have hns : ¬ Function.Surjective u :=
      fun hs => hbad (mem_filter.mpr ⟨hu, hs.bijective_of_finite⟩)
    unfold Function.Surjective at hns
    push Not at hns
    obtain ⟨j, hj⟩ := hns
    exact vanished_term X u j hj

private theorem product_variation {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (n : ℕ) :
    (∑ x : Fin n → α, |∏ i, p (x i) - ∏ i, q (x i)|) ≤ n * ∑ a, |p a - q a| := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let P (x : Fin n → α) := ∏ i, p (x i)
    let Q (x : Fin n → α) := ∏ i, q (x i)
    have hQ : ∑ x, Q x = 1 := by
      unfold Q
      rw [← Fintype.prod_sum (fun _ : Fin n => q)]
      simp [hq1]
    have hterm (a : α) (x : Fin n → α) :
        |p a * P x - q a * Q x| ≤ p a * |P x - Q x| + |p a - q a| * Q x := by
      have hq' : 0 ≤ Q x := prod_nonneg fun _ _ => hq _
      rw [show p a * P x - q a * Q x =
        p a * (P x - Q x) + (p a - q a) * Q x by ring]
      simpa only [abs_mul, abs_of_nonneg (hp a), abs_of_nonneg hq'] using
        abs_add_le (p a * (P x - Q x)) ((p a - q a) * Q x)
    rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => α)), Fintype.sum_prod_type]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    calc
      _ ≤ ∑ a, ∑ x, (p a * |P x - Q x| + |p a - q a| * Q x) :=
        sum_le_sum fun a _ => sum_le_sum fun x _ => hterm a x
      _ = (∑ x, |P x - Q x|) + ∑ a, |p a - q a| := by
        simp_rw [sum_add_distrib, ← mul_sum, hQ, mul_one]
        rw [← sum_mul, hp1, one_mul]
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih le_rfl

theorem prop_4_2_finite_alphabet_polarization_and_comparison_proved :
    (∀ {k q : ℕ} (c : Fin k → Fin q) (ε w : Fin k → ℝ),
      1 ≤ k → (∀ ℓ, |ε ℓ| ≤ 1) → (∀ ℓ, |w ℓ| ≤ 1) →
      (∀ a, |polWeight c ε w a| ≤ 1) ∧
      (∀ τ : Fin q,
        ∑ a : Fin q, polWeight c ε w a * (if τ = a then (1 : ℝ) else 0) =
          (k : ℝ)⁻¹ * ∑ ℓ : Fin k, ε ℓ * w ℓ * (if τ = c ℓ then 1 else 0))) ∧
    (∀ {k : ℕ} (X : Fin k → ℝ), 1 ≤ k →
      ((k : ℝ) ^ k / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) *
        ∑ ε : Fin k → Bool, (∏ ℓ : Fin k, boolSign (ε ℓ)) *
          ((k : ℝ)⁻¹ * ∑ ℓ : Fin k, boolSign (ε ℓ) * X ℓ) ^ k =
        ∏ ℓ : Fin k, X ℓ) ∧
    (∀ (C A : ℝ), 0 ≤ C → Real.exp (-C) ≤ A → A ≤ Real.exp C →
      let D : ℝ := A / Real.cosh C - 1
      A = Real.cosh C * (1 + D) ∧ |D| ≤ Real.tanh C ∧ Real.tanh C < 1) ∧
    (∀ {α : Type*} [Fintype α] (p q : α → ℝ) (Δ₀ : ℕ),
      (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      (1 / 2 : ℝ) * ∑ x : Fin Δ₀ → α, |∏ i : Fin Δ₀, p (x i) - ∏ i : Fin Δ₀, q (x i)| ≤
        (Δ₀ : ℝ) * ((1 / 2 : ℝ) * ∑ a : α, |p a - q a|)) ∧
    (∀ (c : ℝ), 0 ≤ c → c < 1 →
      Summable (fun k : ℕ => c ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun K₀ : ℕ =>
        2 * ∑' k : ℕ, c ^ (K₀ + k + 1) / ((K₀ + k + 1 : ℕ) : ℝ)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k q c ε w hk he hw
    constructor
    · intro a
      have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
      unfold polWeight
      rw [abs_mul, abs_of_pos (inv_pos.mpr hk'), inv_mul_eq_div, div_le_iff₀ hk', one_mul]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i : Fin k, (1:ℝ) := by
          apply sum_le_sum
          intro i _
          split
          · rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hw i)).trans (he i)
          simp
        _ = _ := by simp
    · intro τ
      rw [sum_eq_single τ]
      · simp [polWeight, eq_comm]
      · intro a _ h
        simp [Ne.symm h]
      · simp
  · intro k X hk
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have extract (s : Fin k → Bool) :
        (∏ i, boolSign (s i)) * ((k:ℝ)⁻¹ * ∑ i, boolSign (s i) * X i)^k =
        ((k:ℝ)⁻¹)^k * ((∏ i, boolSign (s i)) * (∑ i, boolSign (s i) * X i)^k) := by
      rw [mul_pow, mul_left_comm]
    simp_rw [extract]
    rw [← mul_sum, signs_sum, inv_pow]
    field_simp
  · intro C A _ hlo hhi
    dsimp only
    have hc := Real.cosh_pos C
    refine ⟨by field_simp; ring, ?_, Real.tanh_lt_one C⟩
    rw [Real.tanh_eq_sinh_div_cosh, abs_le]
    constructor <;> field_simp <;>
      linarith only [hlo, hhi, Real.cosh_add_sinh C, Real.cosh_sub_sinh C]
  · intro α _ p q n hp hp1 hq hq1
    linarith only [product_variation p q hp hp1 hq hq1 n]
  · intro c hc hc'
    let a (k : ℕ) := c^(k+1) / ((k+1 : ℕ):ℝ)
    constructor
    · apply Summable.of_nonneg_of_le (fun k => by positivity) _ (summable_geometric_of_lt_one hc hc')
      intro k
      exact (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos k)).trans
        (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hc'.le)
    · have h := (tendsto_sum_nat_add a).const_mul 2
      rw [mul_zero] at h
      exact h.congr' (Eventually.of_forall fun n =>
        congrArg (fun z : ℝ => 2*z) (tsum_congr fun k => by unfold a; rw [Nat.add_comm k n]))

end RegularMezardParisi
