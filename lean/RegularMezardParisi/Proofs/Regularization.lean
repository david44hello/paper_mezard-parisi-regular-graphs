-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Proof of Lemma 2.1: Structure-Preserving Bounded Regularization

Proves `lem_2_1_structure_preserving_regularization_proved` from Lean's standard foundations alone.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace RegularMezardParisi

private lemma amp_nonneg {p q : ℕ} (θ : (Fin p → Fin q) → ℝ) : 0 ≤ amp θ := by
  have h : amp θ ≤ amp θ := le_rfl
  rw [amp, Finset.fold_max_le] at h
  exact h.1

private lemma abs_le_amp {p q : ℕ} (θ : (Fin p → Fin q) → ℝ) (s : Fin p → Fin q) :
    |θ s| ≤ amp θ := by
  have h : amp θ ≤ amp θ := le_rfl
  rw [amp, Finset.fold_max_le] at h
  exact h.2 s (Finset.mem_univ s)

private lemma amp_le_iff {p q : ℕ} (θ : (Fin p → Fin q) → ℝ) (C : ℝ) :
    amp θ ≤ C ↔ 0 ≤ C ∧ ∀ s, |θ s| ≤ C := by
  simp [amp, Finset.fold_max_le]

private lemma fieldNorm_nonneg {q : ℕ} (h : Fin q → ℝ) : 0 ≤ fieldNorm h := by
  have hh : fieldNorm h ≤ fieldNorm h := le_rfl
  rw [fieldNorm, Finset.fold_max_le] at hh
  exact hh.1

private lemma abs_le_fieldNorm {q : ℕ} (h : Fin q → ℝ) (a : Fin q) :
    |h a| ≤ fieldNorm h := by
  have hh : fieldNorm h ≤ fieldNorm h := le_rfl
  rw [fieldNorm, Finset.fold_max_le] at hh
  exact hh.2 a (Finset.mem_univ a)

private lemma fieldNorm_le_iff {q : ℕ} (h : Fin q → ℝ) (C : ℝ) :
    fieldNorm h ≤ C ↔ 0 ≤ C ∧ ∀ a, |h a| ≤ C := by
  simp [fieldNorm, Finset.fold_max_le]

private lemma one_add_lam_u_pos {lam u : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hu : |u| < 1) :
    0 < 1 + lam * u := by
  have h1 : |lam * u| < lam := by
    rw [abs_mul, abs_of_pos hlam0]
    exact mul_lt_of_lt_one_right hlam0 hu
  have h2 : -lam < lam * u := (abs_lt.mp h1).1
  linarith

private lemma one_add_lam_u_bounds {lam u : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam < 1) (hu : |u| < 1) :
    1 - lam < 1 + lam * u ∧ 1 + lam * u < 1 + lam := by
  have h1 : |lam * u| < lam := by
    rw [abs_mul, abs_of_pos hlam0]
    exact mul_lt_of_lt_one_right hlam0 hu
  rcases abs_lt.mp h1 with ⟨hl, hr⟩
  constructor <;> linarith

private lemma regLogMap_strictAntiOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictAntiOn (regLogMap lam) (Set.Ioo (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hxl : 0 < 1 + lam * x := one_add_lam_u_pos hlam0 hlam1 (abs_lt.mpr hx)
  have hyl : 0 < 1 + lam * y := one_add_lam_u_pos hlam0 hlam1 (abs_lt.mpr hy)
  simp only [regLogMap]
  apply Real.log_lt_log (div_pos hyl hy1)
  rw [div_lt_div_iff₀ hy1 hx1]
  nlinarith

private lemma theta_sub_eq_log_ratio {p : ℕ} {θ : (Fin p → Fin 2) → ℝ} {a b : ℝ}
    {f : Fin p → Fin 2 → ℝ} (hPT : IsIsingPTPointwise θ a b f) (s : Fin p → Fin 2) :
    θ s - θ (allPlus p) =
      Real.log ((1 + isingProd b f s) / (1 + isingProd b f (allPlus p))) := by
  rcases hPT with ⟨ha, hu, hexp⟩
  have hs1 : 0 < 1 + isingProd b f s := by linarith [(abs_lt.mp (hu s)).1]
  have hs0 : 0 < 1 + isingProd b f (allPlus p) := by linarith [(abs_lt.mp (hu (allPlus p))).1]
  have h1 : θ s = Real.log (a * (1 + isingProd b f s)) := by
    rw [← hexp s, Real.log_exp]
  have h0 : θ (allPlus p) = Real.log (a * (1 + isingProd b f (allPlus p))) := by
    rw [← hexp (allPlus p), Real.log_exp]
  rw [h1, h0, Real.log_mul ha.ne' hs1.ne', Real.log_mul ha.ne' hs0.ne',
    Real.log_div hs1.ne' hs0.ne']
  ring

private lemma regTheta_sub_theta_le {p : ℕ} {lam M : ℝ} {θ : (Fin p → Fin 2) → ℝ} {a b : ℝ}
    {f : Fin p → Fin 2 → ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hPT : IsIsingPTPointwise θ a b f) (s : Fin p → Fin 2) :
    |regTheta lam M θ (isingProd b f) s - θ s| ≤ 3 * amp θ := by
  set u := isingProd b f
  set s₀ := allPlus p
  have hu : ∀ t, |u t| < 1 := hPT.2.1
  have hs1 : 0 < 1 + u s := by linarith [(abs_lt.mp (hu s)).1]
  have hs0 : 0 < 1 + u s₀ := by linarith [(abs_lt.mp (hu s₀)).1]
  have hsl : 0 < 1 + lam * u s := one_add_lam_u_pos hlam0 hlam1 (hu s)
  have hs0l : 0 < 1 + lam * u s₀ := one_add_lam_u_pos hlam0 hlam1 (hu s₀)
  have hdiff : regTheta lam M θ u s - θ s =
      ((if |θ s₀| ≤ M then θ s₀ else 0) - θ s₀) +
        (regLogMap lam (u s) - regLogMap lam (u s₀)) := by
    have hθ := theta_sub_eq_log_ratio hPT s
    simp only [regTheta, regLogMap]
    rw [Real.log_div hsl.ne' hs1.ne', Real.log_div hs0l.ne' hs0.ne',
      Real.log_div hsl.ne' hs0l.ne']
    have hθ' : θ s - θ s₀ = Real.log (1 + u s) - Real.log (1 + u s₀) := by
      rw [hθ, Real.log_div hs1.ne' hs0.ne']
    linarith
  rw [hdiff]
  have hterm1 : |(if |θ s₀| ≤ M then θ s₀ else 0) - θ s₀| ≤ amp θ := by
    split_ifs
    · simp [amp_nonneg]
    · simp only [zero_sub, abs_neg]
      exact abs_le_amp θ s₀
  have hanti := regLogMap_strictAntiOn hlam0 hlam1
  have hterm2 : |regLogMap lam (u s) - regLogMap lam (u s₀)| ≤ 2 * amp θ := by
    have hθs : |θ s - θ s₀| ≤ 2 * amp θ := by
      calc |θ s - θ s₀| ≤ |θ s| + |θ s₀| := abs_sub _ _
        _ ≤ amp θ + amp θ := add_le_add (abs_le_amp θ s) (abs_le_amp θ s₀)
        _ = 2 * amp θ := by ring
    have hθeq : θ s - θ s₀ = Real.log (1 + u s) - Real.log (1 + u s₀) := by
      rw [theta_sub_eq_log_ratio hPT s, Real.log_div hs1.ne' hs0.ne']
    rcases le_total (u s₀) (u s) with hle | hle
    · have hgle : regLogMap lam (u s) ≤ regLogMap lam (u s₀) :=
        hanti.antitoneOn (abs_lt.mp (hu s₀)) (abs_lt.mp (hu s)) hle
      rw [abs_of_nonpos (sub_nonpos.mpr hgle), neg_sub]
      have hlog_le : Real.log (1 + lam * u s₀) - Real.log (1 + lam * u s) ≤ 0 := by
        have hmul : 1 + lam * u s₀ ≤ 1 + lam * u s := by nlinarith
        exact sub_nonpos.mpr (Real.log_le_log hs0l hmul)
      have hid : regLogMap lam (u s₀) - regLogMap lam (u s) =
          (Real.log (1 + lam * u s₀) - Real.log (1 + lam * u s)) + (θ s - θ s₀) := by
        simp only [regLogMap]
        rw [Real.log_div hs0l.ne' hs0.ne', Real.log_div hsl.ne' hs1.ne', hθeq]
        ring
      have hle2 : regLogMap lam (u s₀) - regLogMap lam (u s) ≤ θ s - θ s₀ := by linarith
      exact le_trans hle2 (le_trans (le_abs_self _) hθs)
    · have hgle : regLogMap lam (u s₀) ≤ regLogMap lam (u s) :=
        hanti.antitoneOn (abs_lt.mp (hu s)) (abs_lt.mp (hu s₀)) hle
      rw [abs_of_nonneg (sub_nonneg.mpr hgle)]
      have hlog_le : Real.log (1 + lam * u s) - Real.log (1 + lam * u s₀) ≤ 0 := by
        have hmul : 1 + lam * u s ≤ 1 + lam * u s₀ := by nlinarith
        exact sub_nonpos.mpr (Real.log_le_log hsl hmul)
      have hid : regLogMap lam (u s) - regLogMap lam (u s₀) =
          (Real.log (1 + lam * u s) - Real.log (1 + lam * u s₀)) + (θ s₀ - θ s) := by
        simp only [regLogMap]
        rw [Real.log_div hs0l.ne' hs0.ne', Real.log_div hsl.ne' hs1.ne']
        linarith
      have hle2 : regLogMap lam (u s) - regLogMap lam (u s₀) ≤ θ s₀ - θ s := by linarith
      have hθs' : |θ s₀ - θ s| ≤ 2 * amp θ := by rwa [abs_sub_comm]
      exact le_trans hle2 (le_trans (le_abs_self _) hθs')
  calc |((if |θ s₀| ≤ M then θ s₀ else 0) - θ s₀) + (regLogMap lam (u s) - regLogMap lam (u s₀))|
      ≤ |(if |θ s₀| ≤ M then θ s₀ else 0) - θ s₀| + |regLogMap lam (u s) - regLogMap lam (u s₀)| :=
        abs_add_le _ _
    _ ≤ amp θ + 2 * amp θ := add_le_add hterm1 hterm2
    _ = 3 * amp θ := by ring

private lemma tendsto_fold_max_zero {α : Type*} [Fintype α] (f : ℕ → α → ℝ)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (hnn : ∀ n x, 0 ≤ f n x) :
    Tendsto (fun n => Finset.univ.fold max (0 : ℝ) (f n)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : ∀ x : α, ∃ N : ℕ, ∀ n ≥ N, f n x < ε := by
    intro x
    rcases Metric.tendsto_atTop.mp (hf x) ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n x)] at hdist
    exact hdist
  choose N hN using hfin
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  have hfold_nn : 0 ≤ Finset.univ.fold max (0 : ℝ) (f n) := by
    have h : Finset.univ.fold max (0 : ℝ) (f n) ≤ Finset.univ.fold max (0 : ℝ) (f n) := le_rfl
    rw [Finset.fold_max_le] at h
    exact h.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfold_nn]
  have hle : ∀ s : Finset α, (∀ x ∈ s, f n x < ε) → s.fold max (0 : ℝ) (f n) < ε := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hε
    | insert a s ha ih =>
      intro hs
      rw [Finset.fold_insert ha]
      exact max_lt (hs a (Finset.mem_insert_self a s))
        (ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)))
  exact hle Finset.univ (fun x _ => hN x n (le_trans (Finset.le_sup (Finset.mem_univ x)) hn))

/-- Complete proof of Lemma 2.1 (`lem_2_1_structure_preserving_regularization`). -/
theorem lem_2_1_structure_preserving_regularization_proved :
    (∀ {p q : ℕ} (lam M : ℝ) (θ : (Fin p → Fin 2) → ℝ) (a b : ℝ)
      (f : Fin p → Fin 2 → ℝ) (h : Fin q → ℝ),
      0 < lam → lam < 1 → 0 ≤ M → IsIsingPTPointwise θ a b f →
      let u := isingProd b f
      0 < regFactor lam M θ u ∧
      (∀ s, |isingProd (lam * b) f s| < 1) ∧
      (∀ s, Real.exp (regTheta lam M θ u s) =
        regFactor lam M θ u * (1 + isingProd (lam * b) f s)) ∧
      (∀ n : ℕ, (-(lam * b)) ^ n = lam ^ n * (-b) ^ n) ∧
      amp (regTheta lam M θ u) ≤ M + Real.log ((1 + lam) / (1 - lam)) ∧
      fieldNorm (regField M h) ≤ M ∧
      StrictAntiOn (regLogMap lam) (Set.Ioo (-1 : ℝ) 1) ∧
      amp (fun s => regTheta lam M θ u s - θ s) ≤ 3 * amp θ ∧
      fieldNorm (fun c => regField M h c - h c) ≤ fieldNorm h) ∧
    (∀ {p q : ℕ} (M β : ℝ), 0 ≤ M → 0 ≤ β →
      0 ≤ min β M ∧ min β M ≤ M ∧
      amp (fun s : Fin p → Fin q => pottsTheta (min β M) s - pottsTheta β s) ≤ max 0 (β - M)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {p q : ℕ} (θ : Ω → (Fin p → Fin 2) → ℝ) (a b : Ω → ℝ)
      (f : Fin p → Ω → Fin 2 → ℝ) (h : Ω → Fin q → ℝ)
      (lamSeq MSeq : ℕ → ℝ),
      (∀ n, 0 < lamSeq n ∧ lamSeq n < 1) →
      Tendsto lamSeq atTop (𝓝 1) →
      (∀ n, 0 ≤ MSeq n) →
      Tendsto MSeq atTop atTop →
      (∀ ω, IsIsingPTPointwise (θ ω) (a ω) (b ω) (fun ℓ => f ℓ ω)) →
      (∀ n, AEStronglyMeasurable (fun ω =>
        amp (fun s => regTheta (lamSeq n) (MSeq n) (θ ω) (isingProd (b ω) (fun ℓ => f ℓ ω)) s - θ ω s)) μ) →
      (∀ n, AEStronglyMeasurable (fun ω =>
        fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c)) μ) →
      Integrable (fun ω => amp (θ ω)) μ →
      Integrable (fun ω => fieldNorm (h ω)) μ →
      Tendsto (fun n => ∫ ω, amp (fun s =>
        regTheta (lamSeq n) (MSeq n) (θ ω) (isingProd (b ω) (fun ℓ => f ℓ ω)) s - θ ω s) ∂μ)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c) ∂μ)
        atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q lam M θ a b f h hlam0 hlam1 hM hPT
    dsimp only
    set u := isingProd b f
    have hu : ∀ s, |u s| < 1 := hPT.2.1
    have hprod : ∀ s, isingProd (lam * b) f s = lam * u s := by
      intro s; simp only [u, isingProd]; ring
    have hpos_s : ∀ s, 0 < 1 + lam * u s := fun s => one_add_lam_u_pos hlam0 hlam1 (hu s)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (Real.exp_pos _) (hpos_s (allPlus p))
    · intro s
      rw [hprod s, abs_mul, abs_of_pos hlam0]
      exact lt_trans (mul_lt_of_lt_one_right hlam0 (hu s)) hlam1
    · intro s
      rw [hprod s, regTheta, Real.exp_add, Real.exp_log (div_pos (hpos_s s) (hpos_s (allPlus p))),
        regFactor]
      ring
    · intro n
      rw [show -(lam * b) = lam * (-b) by ring, mul_pow]
    · have hlog_nn : 0 ≤ Real.log ((1 + lam) / (1 - lam)) := by
        apply Real.log_nonneg
        rw [one_le_div (by linarith)]
        linarith
      rw [amp_le_iff]
      refine ⟨by linarith, fun s => ?_⟩
      have h1 : |(if |θ (allPlus p)| ≤ M then θ (allPlus p) else 0)| ≤ M := by
        split_ifs with hc
        · exact hc
        · simpa using hM
      have h2 : |Real.log ((1 + lam * u s) / (1 + lam * u (allPlus p)))| ≤
          Real.log ((1 + lam) / (1 - lam)) := by
        rcases one_add_lam_u_bounds hlam0 hlam1 (hu s) with ⟨hsl, hsu⟩
        rcases one_add_lam_u_bounds hlam0 hlam1 (hu (allPlus p)) with ⟨hs0l, hs0u⟩
        have hml : 0 < 1 - lam := by linarith
        have hpl : 0 < 1 + lam := by linarith
        have hhi : (1 + lam * u s) / (1 + lam * u (allPlus p)) ≤ (1 + lam) / (1 - lam) := by
          rw [div_le_div_iff₀ (hpos_s (allPlus p)) hml]
          nlinarith
        have hlo : (1 - lam) / (1 + lam) ≤ (1 + lam * u s) / (1 + lam * u (allPlus p)) := by
          rw [div_le_div_iff₀ hpl (hpos_s (allPlus p))]
          nlinarith
        rw [abs_le]
        constructor
        · have hinv : -Real.log ((1 + lam) / (1 - lam)) = Real.log ((1 - lam) / (1 + lam)) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv]
          exact Real.log_le_log (div_pos hml hpl) hlo
        · exact Real.log_le_log (div_pos (hpos_s s) (hpos_s (allPlus p))) hhi
      calc |regTheta lam M θ u s|
          ≤ |(if |θ (allPlus p)| ≤ M then θ (allPlus p) else 0)| +
              |Real.log ((1 + lam * u s) / (1 + lam * u (allPlus p)))| := abs_add_le _ _
        _ ≤ M + Real.log ((1 + lam) / (1 - lam)) := add_le_add h1 h2
    · rw [fieldNorm_le_iff]
      refine ⟨hM, fun c => ?_⟩
      simp only [regField]
      split_ifs with hc
      · exact le_trans (abs_le_fieldNorm h c) hc
      · simpa using hM
    · exact regLogMap_strictAntiOn hlam0 hlam1
    · rw [amp_le_iff]
      refine ⟨by linarith [amp_nonneg θ], fun s => regTheta_sub_theta_le hlam0 hlam1 hPT s⟩
    · rw [fieldNorm_le_iff]
      refine ⟨fieldNorm_nonneg h, fun c => ?_⟩
      simp only [regField]
      split_ifs
      · simp [fieldNorm_nonneg]
      · simp only [zero_sub, abs_neg]
        exact abs_le_fieldNorm h c
  · intro p q M β hM hβ
    refine ⟨le_min hβ hM, min_le_right β M, ?_⟩
    rw [amp_le_iff]
    refine ⟨le_max_left 0 (β - M), fun s => ?_⟩
    simp only [pottsTheta]
    split_ifs
    · have hle : min β M ≤ β := min_le_left β M
      rw [show -min β M - -β = β - min β M by ring, abs_of_nonneg (sub_nonneg.mpr hle)]
      rcases le_total β M with h1 | h1
      · rw [min_eq_left h1, sub_self]; exact le_max_left _ _
      · rw [min_eq_right h1]; exact le_max_right _ _
    · simp
  · intro Ω _ μ _ p q θ a b f h lamSeq MSeq hlam hlam_t hM hM_t hPT hmθ hmh hiθ hih
    constructor
    · have hbound : ∀ n, ∀ᵐ ω ∂μ,
          ‖amp (fun s => regTheta (lamSeq n) (MSeq n) (θ ω) (isingProd (b ω) (fun ℓ => f ℓ ω)) s - θ ω s)‖ ≤
            3 * amp (θ ω) := by
        intro n
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (amp_nonneg _)]
        rw [amp_le_iff]
        exact ⟨by linarith [amp_nonneg (θ ω)],
          fun s => regTheta_sub_theta_le (hlam n).1 (hlam n).2 (hPT ω) s⟩
      have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n =>
          amp (fun s => regTheta (lamSeq n) (MSeq n) (θ ω) (isingProd (b ω) (fun ℓ => f ℓ ω)) s - θ ω s))
          atTop (𝓝 0) := by
        filter_upwards with ω
        apply tendsto_fold_max_zero
        · intro s
          set u := isingProd (b ω) (fun ℓ => f ℓ ω)
          set s₀ := allPlus p
          have h1 : ∀ᶠ n in atTop, |θ ω s₀| ≤ MSeq n :=
            (tendsto_atTop.mp hM_t) |θ ω s₀|
          have hs1 : 0 < 1 + u s := by linarith [(abs_lt.mp ((hPT ω).2.1 s)).1]
          have hs0 : 0 < 1 + u s₀ := by linarith [(abs_lt.mp ((hPT ω).2.1 s₀)).1]
          have hlog_t : Tendsto (fun n => Real.log ((1 + lamSeq n * u s) / (1 + lamSeq n * u s₀)))
              atTop (𝓝 (Real.log ((1 + u s) / (1 + u s₀)))) := by
            have hnum : Tendsto (fun n => 1 + lamSeq n * u s) atTop (𝓝 (1 + u s)) := by
              simpa using (tendsto_const_nhds.add (hlam_t.mul tendsto_const_nhds))
            have hden : Tendsto (fun n => 1 + lamSeq n * u s₀) atTop (𝓝 (1 + u s₀)) := by
              simpa using (tendsto_const_nhds.add (hlam_t.mul tendsto_const_nhds))
            exact (Real.continuousAt_log (div_pos hs1 hs0).ne').tendsto.comp
              (hnum.div hden hs0.ne')
          have hsub_t : Tendsto (fun n =>
              (if |θ ω s₀| ≤ MSeq n then θ ω s₀ else 0) +
                Real.log ((1 + lamSeq n * u s) / (1 + lamSeq n * u s₀)) - θ ω s)
              atTop (𝓝 0) := by
            have hθ := theta_sub_eq_log_ratio (hPT ω) s
            have h_ev : (fun n =>
                (if |θ ω s₀| ≤ MSeq n then θ ω s₀ else 0) +
                  Real.log ((1 + lamSeq n * u s) / (1 + lamSeq n * u s₀)) - θ ω s) =ᶠ[atTop]
                (fun n => θ ω s₀ + Real.log ((1 + lamSeq n * u s) / (1 + lamSeq n * u s₀)) - θ ω s) := by
              filter_upwards [h1] with n hn
              simp [hn]
            rw [tendsto_congr' h_ev]
            have h0 : θ ω s₀ + Real.log ((1 + u s) / (1 + u s₀)) - θ ω s = 0 := by linarith
            rw [← h0]
            exact (tendsto_const_nhds.add hlog_t).sub tendsto_const_nhds
          simpa [regTheta] using hsub_t.abs
        · intro n s; exact abs_nonneg _
      have h_int := MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω => 3 * amp (θ ω))
        hmθ (hiθ.const_mul 3) hbound hlim
      simpa using h_int
    · have hbound : ∀ n, ∀ᵐ ω ∂μ,
          ‖fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c)‖ ≤ fieldNorm (h ω) := by
        intro n
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (fieldNorm_nonneg _), fieldNorm_le_iff]
        refine ⟨fieldNorm_nonneg (h ω), fun c => ?_⟩
        simp only [regField]
        split_ifs
        · simp [fieldNorm_nonneg]
        · simp only [zero_sub, abs_neg]; exact abs_le_fieldNorm (h ω) c
      have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n =>
          fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c)) atTop (𝓝 0) := by
        filter_upwards with ω
        have h_ev : ∀ᶠ n in atTop, fieldNorm (fun c => regField (MSeq n) (h ω) c - h ω c) = 0 := by
          filter_upwards [(tendsto_atTop.mp hM_t) (fieldNorm (h ω))] with n hn
          apply le_antisymm _ (fieldNorm_nonneg _)
          rw [fieldNorm_le_iff]
          exact ⟨le_rfl, fun c => by simp [regField, hn]⟩
        exact tendsto_const_nhds.congr' (h_ev.mono fun _ hn => hn.symm)
      have h_int := MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω => fieldNorm (h ω))
        hmh hih hbound hlim
      simpa using h_int

end RegularMezardParisi
