-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import RegularMezardParisi.Proofs.ZeroTempPenalizedIS

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

/- The probability spaces may change with size. Only the positive-temperature
observables need integrability and convergence hypotheses. -/
private theorem max_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℝ → Ω → ℝ) (G : Ω → ℝ) (c : ℝ)
    (hF : ∀ β > 0, Integrable (F β) μ)
    (hs : ∀ β > 0, ∀ x, G x ≤ F β x ∧ F β x ≤ G x + c/β) :
    Integrable G μ := by
  have hm : AEStronglyMeasurable G μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k : ℕ => F ((k:ℝ)+1)) (fun k => (hF _ (by positivity)).aestronglyMeasurable) ?_
    filter_upwards with x
    have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hu := (tendsto_const_nhds (x:=G x) (f:=atTop (α:=ℕ))).add
      ((tendsto_const_nhds (x:=c)).div_atTop ht)
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun k => (hs _ (by positivity) x).1) (fun k => (hs _ (by positivity) x).2)
  apply ((hF 1 one_pos).abs.add (integrable_const c)).mono' hm
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  obtain ⟨hlo,hhi⟩ := hs 1 one_pos x
  rw [div_one] at hhi
  exact abs_le.mpr (by constructor <;> linarith [le_abs_self (F 1 x), neg_le_abs (F 1 x)])

private theorem mean_from_L1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, Ω n → ℝ) (v : ℝ) (hint : ∀ n, Integrable (F n) (μ n))
    (h : Tendsto (fun n => ∫ ω, |F n ω - v| ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, F n ω ∂μ n) atTop (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [Real.dist_eq]
  have he := abs_integral_le_integral_abs (μ:=μ n) (f:=fun ω => F n ω - v)
  rwa [integral_sub (hint n) (integrable_const _), integral_const,
    probReal_univ, one_smul] at he

/-- For arbitrary random finite Hamiltonians, convergence in mean absolute
error of all the scaled log partition functions implies the ground-state
limit in mean absolute error and in probability. Sizes may follow any
admissible sequence. The infimum is over all positive inverse temperatures. -/
theorem ground_state_limit {q : ℕ} (hq : 1 ≤ q)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n)
    (H : ∀ n, Ω n → (Fin (N n) → Fin q) → ℝ) (φ : ℝ → ℝ)
    (hint : ∀ β > 0, ∀ n, Integrable (fun ω => zeroTempFreeEnergy (H n ω) β) (μ n))
    (hlim : ∀ β > 0, Tendsto (fun n =>
      ∫ ω, |zeroTempFreeEnergy (H n ω) β - φ β| ∂μ n) atTop (𝓝 0)) :
    let L := sInf (φ '' Set.Ioi 0)
    let G := fun n ω => maxEnergy (H n ω) / (N n : ℝ)
    BddBelow (φ '' Set.Ioi 0) ∧ AntitoneOn φ (Set.Ioi 0) ∧
    (∀ n, Integrable (G n) (μ n)) ∧
    Tendsto (fun n => ∫ ω, |G n ω - L| ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, G n ω ∂μ n) atTop (𝓝 L) ∧
    ∀ u > 0, Tendsto (fun n => (μ n).real {ω | u ≤ |G n ω - L|}) atTop (𝓝 0) := by
  intro L G
  let F (β : ℝ) (n : ℕ) (ω : Ω n) := zeroTempFreeEnergy (H n ω) β
  let c := Real.log (q:ℝ)
  have hs (β : ℝ) (hβ : 0 < β) (n : ℕ) (ω : Ω n) :
      G n ω ≤ F β n ω ∧ F β n ω ≤ G n ω + c/β := by
    obtain ⟨hlo, hhi, _⟩ :=
      lem_7_1_zero_temp_and_penalized_is_identity_proved.1 (H n ω) β (hN n) hq hβ
    exact ⟨hlo,hhi⟩
  have hi (n : ℕ) : Integrable (G n) (μ n) :=
    max_integrable (μ n) (fun β => F β n) (G n) c
      (fun β hβ => hint β hβ n) (fun β hβ => hs β hβ n)
  have hμ (β : ℝ) (hβ : 0 < β) :=
    mean_from_L1 μ (F β) (φ β) (hint β hβ) (hlim β hβ)
  have anti : AntitoneOn φ (Set.Ioi 0) := by
    intro β hβ γ hγ hle
    apply le_of_tendsto_of_tendsto' (hμ γ hγ) (hμ β hβ)
    intro n
    exact integral_mono (hint γ hγ n) (hint β hβ n) (fun ω =>
      lem_7_1_zero_temp_and_penalized_is_identity_proved.2.1 (H n ω) (hN n) hq hβ hγ hle)
  have lower (β : ℝ) (hβ : 0 < β) : φ β - c/β ∈ lowerBounds (φ '' Set.Ioi 0) := by
    rintro _ ⟨γ,hγ,rfl⟩
    apply sub_le_iff_le_add.mpr
    apply le_of_tendsto_of_tendsto' (hμ β hβ) ((hμ γ hγ).add_const (c/β))
    intro n
    have hm := integral_mono (hint β hβ n)
      ((hint γ hγ n).add (integrable_const (c/β)))
      (fun ω => (hs β hβ n ω).2.trans (add_le_add (hs γ hγ n ω).1 le_rfl))
    change (∫ ω, F β n ω ∂μ n) ≤ ∫ ω, F γ n ω + c/β ∂μ n at hm
    rw [integral_add (hint γ hγ n) (integrable_const (c/β)), integral_const,
      probReal_univ, one_smul] at hm
    exact hm
  have hbd : BddBelow (φ '' Set.Ioi 0) := ⟨_, lower 1 one_pos⟩
  have hnear (β : ℝ) (hβ : 0 < β) : φ β - c/β ≤ L ∧ L ≤ φ β :=
    ⟨le_csInf ⟨φ β, β, hβ, rfl⟩ (lower β hβ), csInf_le hbd ⟨β, hβ, rfl⟩⟩
  have hl : Tendsto (fun n => ∫ ω, |G n ω - L| ∂μ n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨β,hβ,hc⟩ := (eventually_gt_atTop (0:ℝ) |>.and
      (((tendsto_const_nhds (x:=c)).div_atTop tendsto_id).eventually
        (gt_mem_nhds (half_pos he)))).exists
    have hc' : c/β < ε/2 := hc
    filter_upwards [(hlim β hβ).eventually (gt_mem_nhds (half_pos he))] with n hn
    have hfi : Integrable (fun ω => |F β n ω - φ β|) (μ n) :=
      ((hint β hβ n).sub (integrable_const _)).abs
    have hgi : Integrable (fun ω => |G n ω - L|) (μ n) :=
      ((hi n).sub (integrable_const _)).abs
    have ht : (∫ ω, |G n ω - L| ∂μ n) ≤ (∫ ω, |F β n ω - φ β| ∂μ n) + c/β := by
      have hm : ∀ ω, |G n ω - L| ≤ |F β n ω - φ β| + c/β := by
        intro ω
        have ha := hs β hβ n ω
        have hb := hnear β hβ
        apply abs_le.mpr
        constructor <;> linarith [le_abs_self (F β n ω-φ β), neg_le_abs (F β n ω-φ β)]
      have hmean := integral_mono hgi (hfi.add (integrable_const (c/β))) hm
      change (∫ ω, |G n ω - L| ∂μ n) ≤ ∫ ω, |F β n ω - φ β| + c/β ∂μ n at hmean
      rw [integral_add hfi (integrable_const (c/β)), integral_const, probReal_univ, one_smul] at hmean
      exact hmean
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    exact ht.trans_lt ((add_lt_add hn hc').trans_eq (add_halves ε))
  refine ⟨hbd, anti, hi, hl, mean_from_L1 μ G L hi hl, ?_⟩
  intro u hu
  have hdiv := hl.div_const u
  rw [zero_div] at hdiv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => ENNReal.toReal_nonneg)
  intro n
  apply (le_div_iff₀ hu).mpr
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hi n).sub (integrable_const L)).abs u

end RegularMezardParisi
