-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

private theorem dyadic_power {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hu : y ≤ (5/2)*x) :
    (1/2 : ℝ) * y ^ ((3:ℝ)/4) ≤ x ^ ((3:ℝ)/4) := by
  have hy' := hx.trans hy
  have hp (z : ℝ) (hz : 0 ≤ z) : (z ^ ((3:ℝ)/4))^4 = z^3 := by
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ (0:ℕ))).mp
  rw [mul_pow, hp x hx, hp y hy']
  nlinarith only [pow_le_pow_left₀ hy' hu 3, pow_nonneg hx 3]

private theorem find_increment (P : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (p A : ℝ) (hp : 0 < p)
    (h : P (2*k) - P k ≤ k * (A*p)) :
    ∃ i ∈ Ico k (2*k), (P (i+1)-P i)/p ≤ A := by
  by_contra! hbad
  have hs : (Ico k (2*k)).Nonempty := ⟨k, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hc : (∑ _i ∈ Ico k (2*k), A*p) < ∑ i ∈ Ico k (2*k), (P (i+1) - P i) :=
    sum_lt_sum_of_nonempty hs (fun i hi => (lt_div_iff₀ hp).mp (hbad i hi))
  rw [sum_Ico_sub P (by omega), sum_const, Nat.card_Ico, show 2*k-k=k by omega, nsmul_eq_mul] at hc
  exact (not_lt_of_ge h) hc

private theorem log_pair {x y : ℝ} (hx : 1/2 < x ∧ x < 3/2) (hy : 1/2 < y ∧ y < 3/2) :
    |Real.log x| ≤ Real.log 2 ∧ |Real.log x - Real.log y| ≤ Real.log 3 := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  constructor
  · apply abs_le.mpr
    constructor
    · rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    exact Real.log_le_log xp (by linarith)
  · apply abs_sub_le_iff.mpr
    rw [← Real.log_div xp.ne' yp.ne', ← Real.log_div yp.ne' xp.ne']
    exact ⟨Real.log_le_log (by positivity) ((div_le_iff₀ yp).mpr (by linarith)),
      Real.log_le_log (by positivity) ((div_le_iff₀ xp).mpr (by linarith))⟩

private theorem dyadic_endpoint {p r : ℕ} {C F ε : ℝ} {b : ℕ → ℝ}
    (hp : 2 ≤ p) (hc : 0 ≤ C) (he : 0 < ε)
    (hb : ∀ k, |b (k+1) - b k| ≤ C)
    (hlo : ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, F - δ ≤ b n / ((r+n*p:ℕ):ℝ))
    (hhi : ∀ δ > 0, ∀ n₀ : ℕ, ∃ n ≥ n₀, b n / ((r+n*p:ℕ):ℝ) ≤ F + δ)
    (K : ℕ) : ∃ k ≥ K, 0 < k ∧ r ≤ k ∧ 6 ≤ ε*k ∧
      b (2*k) - b k ≤ (F+ε)*((k:ℝ)*p) := by
  have hd : 0 < ε/12 := by positivity
  obtain ⟨M, hM⟩ := hlo _ hd
  obtain ⟨J, hJ⟩ := exists_nat_gt ((6 + 2*(C+|F| * p))/ε)
  obtain ⟨n, hn, hn'⟩ := hhi _ hd (2*(K+M+J+r+1))
  let k := n / 2
  have hk : K + M + J + r + 1 ≤ k := by unfold k; omega
  have hkn : n = 2*k ∨ n = 2*k+1 := by unfold k; omega
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hr : (r:ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
  have hj : 6 + 2*(C + |F| * p) < k*ε :=
    (div_lt_iff₀ he).mp (hJ.trans_le (Nat.cast_le.mpr (by omega : J ≤ k)))
  have hf := mul_nonneg (abs_nonneg F) (Nat.cast_nonneg (α:=ℝ) p)
  refine ⟨k, by omega, by omega, by omega, by linarith, ?_⟩
  have lo := hM k (by omega)
  have hpp : 0 < p := by omega
  have hkk : 0 < k := by omega
  have hnn : 0 < n := by omega
  replace lo := (le_div_iff₀ (by positivity : (0:ℝ) < ((r+k*p:ℕ):ℝ))).mp lo
  replace hn' := (div_le_iff₀ (by positivity : (0:ℝ) < ((r+n*p:ℕ):ℝ))).mp hn'
  have err : b (2*k) - b n + F*((n:ℝ)-2*k)*p ≤ C + |F| * p := by
    rcases hkn with h | h
    · rw [h]; push_cast; linarith
    · rw [h]; push_cast
      linarith only [(abs_le.mp (hb (2*k))).1, mul_le_mul_of_nonneg_right
        (le_abs_self F) (Nat.cast_nonneg (α:=ℝ) p)]
  push_cast at lo hn'
  have hnle : (n:ℝ) ≤ 3*k := by exact_mod_cast (by omega : n ≤ 3*k)
  have hsize : 2*(r:ℝ) + (n:ℝ)*p + (k:ℝ)*p ≤ 6*((k:ℝ)*p) := by
    nlinarith only [hr, hp', hk', mul_le_mul_of_nonneg_right hnle (Nat.cast_nonneg (α:=ℝ) p)]
  have hpbig : ε*k ≤ ε*((k:ℝ)*p) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hsize he.le, hpbig, lo, hn', err, hj]

theorem lem_3_2_and_3_3_increment_and_dyadic_selection_proved :
    (∀ {q : ℕ} (t u g₀ : ℝ) (g F₀ : Fin q → ℝ) (τ τ' : Fin q),
      0 ≤ t → t ≤ 1 / 4 → 0 ≤ u → u ≤ 2 / (4 : ℝ) ^ 4 →
      |g₀| ≤ 1 → (∀ c, |g c| ≤ 1) → (∀ c, |F₀ c| ≤ 1) →
      (1 / 2 : ℝ) < pertPsi t u g g₀ F₀ τ ∧
      pertPsi t u g g₀ F₀ τ < 3 / 2 ∧
      |Real.log (pertPsi t u g g₀ F₀ τ)| ≤ Real.log 2 ∧
      |Real.log (pertPsi t u g g₀ F₀ τ) - Real.log (pertPsi t u g g₀ F₀ τ')| ≤ Real.log 3) ∧
    (∀ (p d r₀ : ℕ) (B C₀ F_inf ε : ℝ) (b : ℕ → ℝ)
      (P : ℕ → ℕ → ℝ),
      2 ≤ p → 2 ≤ d → 0 ≤ B → 0 ≤ C₀ → 0 < ε → ε < 1 / (10 * (p : ℝ)) →
      (∀ k, |b (k + 1) - b k| ≤ C₀) →
      (∀ δ > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, F_inf - δ ≤ b n / ((r₀ + n * p : ℕ) : ℝ)) →
      (∀ δ > 0, ∀ N₁ : ℕ, ∃ n ≥ N₁, b n / ((r₀ + n * p : ℕ) : ℝ) ≤ F_inf + δ) →
      (∀ (k₀ k : ℕ),
        let m' : ℕ := p * ⌊ε * (k₀ : ℝ)⌋₊
        let lam : ℝ := ((k₀ * p : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
        |P k₀ k - b k| ≤ ((m' : ℝ) / (p : ℝ)) * B + Real.log 2 * lam) →
      ∀ K_min : ℕ, ∃ k₀ ≥ K_min, ∃ k ∈ Finset.Ico k₀ (2 * k₀),
        let N : ℕ := r₀ + k * p
        let m' : ℕ := p * ⌊ε * (k₀ : ℝ)⌋₊
        let Δ₀ : ℕ := p * d * (p - 1)
        let lam : ℝ := ((k₀ * p : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
        (P k₀ (k + 1) - P k₀ k) / (p : ℝ) ≤
          F_inf + (1 + 2 * B / (p : ℝ)) * ε +
            2 * Real.log 2 / ((k₀ * p : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ∧
        (ε / 3) * (N : ℝ) ≤ (m' : ℝ) ∧
        (m' : ℝ) + (Δ₀ : ℝ) ≤ ε * (N : ℝ) + (Δ₀ : ℝ) ∧
        (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ lam ∧
        lam ≤ (N : ℝ) ^ ((3 : ℝ) / 4)) := by
  constructor
  · intro q t u g₀ g F τ σ ht ht' hu hu' hg₀ hg hF
    have h (s : Fin q) : 1/2 < pertPsi t u g g₀ F s ∧ pertPsi t u g g₀ F s < 3/2 := by
      have ha : |t * g s| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_right ht (hg s)
      have hb : |u * g₀ * F s| ≤ u := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu]
        exact (mul_le_of_le_one_right (by positivity) (hF s)).trans
          (mul_le_of_le_one_right hu hg₀)
      unfold pertPsi
      constructor <;> linarith [abs_le.mp ha, abs_le.mp hb]
    exact ⟨(h τ).1, (h τ).2, log_pair (h τ) (h σ)⟩
  · intro p d r B C F ε b P hp _ hB hc he _ hb hlo hhi hP K
    obtain ⟨k, hk, hk0, hr, hlarge, hend⟩ := dyadic_endpoint hp hc he hb hlo hhi K
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hpp : 0 < (p:ℝ) := by linarith
    have hkk : 0 < (k:ℝ) := Nat.cast_pos.mpr hk0
    let x := ((k*p:ℕ):ℝ)
    have hx : 0 < x := by unfold x; push_cast; positivity
    have xeq : x = (k:ℝ)*p := by simp [x]
    let A := F + (1 + 2*B/p)*ε + 2*Real.log 2 / x ^ ((1:ℝ)/4)
    have floor := Nat.floor_le (show 0 ≤ ε*(k:ℝ) by positivity)
    have approx (i : ℕ) :
        |P k i - b i| ≤ ε*k*B + Real.log 2 * x ^ ((3:ℝ)/4) := by
      apply (hP k i).trans
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_right _ hB
      rw [Nat.cast_mul, mul_div_cancel_left₀ _ hpp.ne']
      exact floor
    have hx3 : x ^ ((3:ℝ)/4) = x / x ^ ((1:ℝ)/4) := by
      rw [show (3:ℝ)/4 = 1-1/4 by norm_num, Real.rpow_sub hx, Real.rpow_one]
    have hstep : P k (2*k) - P k k ≤ (k:ℝ)*(A*p) := by
      calc
        _ ≤ (F+ε)*x + 2*(ε*k*B + Real.log 2*x^((3:ℝ)/4)) := by
          rw [← xeq] at hend
          linarith only [hend, (abs_le.mp (approx (2*k))).2, (abs_le.mp (approx k)).1]
        _ = _ := by
          unfold A
          rw [hx3, xeq]
          field_simp
          ring
    obtain ⟨i, hi, hinc⟩ := find_increment (P k) hk0 p A hpp hstep
    refine ⟨k, hk, i, hi, hinc, ?_⟩
    let n := ((r+i*p:ℕ):ℝ)
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    have h₁ : x ≤ n := by
      unfold x n
      exact_mod_cast (le_trans (Nat.mul_le_mul_right p hl) (Nat.le_add_left _ r))
    have h₂ : n ≤ 5/2*x := by
      have hmul : (i:ℝ)*p ≤ 2*(k:ℝ)*p := by exact_mod_cast Nat.mul_le_mul_right p hu.le
      have hr' : (r:ℝ) ≤ k := by exact_mod_cast hr
      unfold n
      rw [xeq]
      push_cast
      nlinarith only [hr', hmul, hp', hkk]
    have hfold : 5/6*(ε*k) ≤ (⌊ε*(k:ℝ)⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (ε*k)]
    refine ⟨?_, ?_, dyadic_power hx.le h₁ h₂,
      Real.rpow_le_rpow hx.le h₁ (by norm_num)⟩
    · rw [Nat.cast_mul]
      change ε/3*n ≤ _
      have hs := mul_le_mul_of_nonneg_left h₂ he.le
      rw [xeq] at hs
      linarith only [hs, mul_le_mul_of_nonneg_left hfold hpp.le]
    · apply add_le_add _ le_rfl
      rw [Nat.cast_mul]
      have hs := mul_le_mul_of_nonneg_left h₁ he.le
      rw [xeq] at hs
      change _ ≤ ε*n
      linarith only [hs, mul_le_mul_of_nonneg_left floor hpp.le]

end RegularMezardParisi
