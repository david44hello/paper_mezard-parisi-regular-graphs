-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Proof of Lemma 6.1: Sub-Gaussian Exponent, Contiguity Transfer, and Degree-1 Simplicity

Proves `lem_6_1_subgaussian_concentration_and_contiguity_proved` from Lean's standard
foundations alone.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace RegularMezardParisi

/-- Complete proof of Lemma 6.1 (`lem_6_1_subgaussian_concentration_and_contiguity`). -/
theorem lem_6_1_subgaussian_concentration_and_contiguity_proved :
    (∀ (p N : ℕ) (dbar B : ℝ), 2 ≤ p → 0 ≤ dbar → 0 ≤ B →
      2 * ((p : ℝ) + 1) * B ≤ 3 * (p : ℝ) * B ∧
      (N : ℝ) * (2 * B) ^ 2 + ((dbar * (N : ℝ)) / (p : ℝ)) * (3 * (p : ℝ) * B) ^ 2 +
        ((dbar * (N : ℝ)) / (p : ℝ)) * (2 * B) ^ 2 ≤
        (4 + 10 * (p : ℝ) * dbar) * B ^ 2 * (N : ℝ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (X : Ω → ℝ) (S : Set Ω) (c₀ u : ℝ),
      0 < c₀ → 0 < u →
      MeasurableSet S →
      c₀ ≤ (μ S).toReal →
      MemLp X 2 μ →
      let mX : ℝ := ∫ ω, X ω ∂μ
      let mS : ℝ := (μ S).toReal⁻¹ * ∫ ω in S, X ω ∂μ
      let varX : ℝ := ∫ ω, (X ω - mX) ^ 2 ∂μ
      |mS - mX| ≤ Real.sqrt (varX / c₀) ∧
      (μ ({ω | u ≤ |X ω - mX|} ∩ S)).toReal / (μ S).toReal ≤
        c₀⁻¹ * (μ {ω | u ≤ |X ω - mX|}).toReal) ∧
    (∀ {N M p : ℕ} (d : Fin N → ℕ),
      1 ≤ p → (∀ i, d i ≤ 1) →
      ∀ π : Fin (M * p) ≃ HalfEdge d, IsSimpleConfig π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p N dbar B hp hdbar hB
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    constructor
    · nlinarith
    · have h4p : 4 / (p : ℝ) ≤ (p : ℝ) := by
        rw [div_le_iff₀ hp_pos]
        nlinarith
      have hterm : (dbar * (N : ℝ)) / (p : ℝ) * (3 * (p : ℝ) * B) ^ 2 =
          9 * (p : ℝ) * dbar * B ^ 2 * (N : ℝ) := by
        field_simp [hp_pos.ne']
        ring
      have hterm2 : (dbar * (N : ℝ)) / (p : ℝ) * (2 * B) ^ 2 =
          (4 / (p : ℝ)) * dbar * B ^ 2 * (N : ℝ) := by
        field_simp [hp_pos.ne']
        ring
      have hbound : (4 / (p : ℝ)) * dbar * B ^ 2 * (N : ℝ) ≤
          (p : ℝ) * dbar * B ^ 2 * (N : ℝ) := by
        have hfac : 0 ≤ dbar * B ^ 2 * (N : ℝ) :=
          mul_nonneg (mul_nonneg hdbar (sq_nonneg B)) hN_nn
        nlinarith
      linarith [hterm, hterm2, hbound]
  · intro Ω _ μ _ X S c₀ u hc₀ _hu hS hμS hX2
    dsimp only
    set mX : ℝ := ∫ ω, X ω ∂μ
    set mS : ℝ := (μ S).toReal⁻¹ * ∫ ω in S, X ω ∂μ
    set varX : ℝ := ∫ ω, (X ω - mX) ^ 2 ∂μ
    have hμS_pos : 0 < (μ S).toReal := lt_of_lt_of_le hc₀ hμS
    have hμS_ne_top : μ S ≠ ⊤ := measure_ne_top μ S
    have hX1 : Integrable X μ := hX2.integrable one_le_two
    have hY2 : MemLp (fun ω => X ω - mX) 2 μ := hX2.sub (memLp_const mX)
    have hY1 : Integrable (fun ω => X ω - mX) μ := hY2.integrable one_le_two
    have hYsq : Integrable (fun ω => (X ω - mX) ^ 2) μ := by
      have h := hY2.integrable_sq
      exact h
    constructor
    · have hsub_eq : mS - mX = (μ S).toReal⁻¹ * ∫ ω in S, (X ω - mX) ∂μ := by
        have h1 : ∫ ω in S, (X ω - mX) ∂μ = (∫ ω in S, X ω ∂μ) - (∫ ω in S, mX ∂μ) :=
          integral_sub hX1.integrableOn (integrableOn_const hμS_ne_top)
        have h2 : ∫ ω in S, mX ∂μ = (μ S).toReal * mX := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        rw [h1, h2]
        simp only [mS]
        field_simp [hμS_pos.ne']
      set A : ℝ := ∫ ω in S, |X ω - mX| ∂μ
      set r : ℝ := A / (μ S).toReal
      have hYabs_int : IntegrableOn (fun ω => |X ω - mX|) S μ := hY1.abs.integrableOn
      have hsq_nonneg : 0 ≤ ∫ ω in S, (|X ω - mX| - r) ^ 2 ∂μ :=
        setIntegral_nonneg hS (fun ω _ => sq_nonneg _)
      have hexp : ∀ ω, (|X ω - mX| - r) ^ 2 =
          (X ω - mX) ^ 2 - 2 * r * |X ω - mX| + r ^ 2 := by
        intro ω; rw [sub_sq, sq_abs]; ring
      have hInt_sq : IntegrableOn (fun ω => (X ω - mX) ^ 2) S μ := hYsq.integrableOn
      have hInt_lin : IntegrableOn (fun ω => 2 * r * |X ω - mX|) S μ :=
        hYabs_int.const_mul (2 * r)
      have hInt_c : IntegrableOn (fun _ : Ω => r ^ 2) S μ := integrableOn_const hμS_ne_top
      have hInt_sub : IntegrableOn (fun ω => (X ω - mX) ^ 2 - 2 * r * |X ω - mX|) S μ :=
        hInt_sq.sub hInt_lin
      have hquad : ∫ ω in S, (|X ω - mX| - r) ^ 2 ∂μ =
          (∫ ω in S, (X ω - mX) ^ 2 ∂μ) - 2 * r * A + (μ S).toReal * r ^ 2 := by
        have hrew : ∫ ω in S, (|X ω - mX| - r) ^ 2 ∂μ =
            ∫ ω in S, (((X ω - mX) ^ 2 - 2 * r * |X ω - mX|) + r ^ 2) ∂μ := by
          congr 1; ext ω; exact hexp ω
        rw [hrew, integral_add hInt_sub hInt_c, integral_sub hInt_sq hInt_lin,
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
      have hCS_S : A ^ 2 ≤ (μ S).toReal * ∫ ω in S, (X ω - mX) ^ 2 ∂μ := by
        have hsimp : -2 * r * A + (μ S).toReal * r ^ 2 = -(A ^ 2 / (μ S).toReal) := by
          simp only [r]; field_simp [hμS_pos.ne']; ring
        have hle0 : A ^ 2 / (μ S).toReal ≤ ∫ ω in S, (X ω - mX) ^ 2 ∂μ := by
          linarith [hsq_nonneg, hquad, hsimp]
        rw [mul_comm]
        exact (div_le_iff₀ hμS_pos).mp hle0
      have hS_le_var : ∫ ω in S, (X ω - mX) ^ 2 ∂μ ≤ varX :=
        setIntegral_le_integral hYsq (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      have hCS : A ^ 2 ≤ (μ S).toReal * varX :=
        le_trans hCS_S (mul_le_mul_of_nonneg_left hS_le_var hμS_pos.le)
      have hdiff_le : |mS - mX| ≤ (μ S).toReal⁻¹ * A := by
        rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hμS_pos)]
        exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (inv_pos.mpr hμS_pos).le
      have hsq_le : |mS - mX| ^ 2 ≤ varX / c₀ := by
        have h1 : |mS - mX| ^ 2 ≤ ((μ S).toReal⁻¹ * A) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
        have h2 : ((μ S).toReal⁻¹ * A) ^ 2 ≤ varX / (μ S).toReal := by
          rw [mul_pow, div_eq_inv_mul]
          have h3 : (μ S).toReal⁻¹ ^ 2 * A ^ 2 ≤ (μ S).toReal⁻¹ ^ 2 * ((μ S).toReal * varX) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
          have h4 : (μ S).toReal⁻¹ ^ 2 * ((μ S).toReal * varX) = (μ S).toReal⁻¹ * varX := by
            field_simp [hμS_pos.ne']
          linarith
        have hvar_nn : 0 ≤ varX := integral_nonneg (fun ω => sq_nonneg _)
        have h3 : varX / (μ S).toReal ≤ varX / c₀ :=
          div_le_div_of_nonneg_left hvar_nn hc₀ hμS
        exact le_trans (le_trans h1 h2) h3
      exact Real.le_sqrt_of_sq_le hsq_le
    · have hmono : (μ ({ω | u ≤ |X ω - mX|} ∩ S)).toReal ≤ (μ {ω | u ≤ |X ω - mX|}).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_left)
      have hdiv : (μ ({ω | u ≤ |X ω - mX|} ∩ S)).toReal / (μ S).toReal ≤
          (μ {ω | u ≤ |X ω - mX|}).toReal / c₀ := by
        calc (μ ({ω | u ≤ |X ω - mX|} ∩ S)).toReal / (μ S).toReal
            ≤ (μ {ω | u ≤ |X ω - mX|}).toReal / (μ S).toReal :=
              div_le_div_of_nonneg_right hmono hμS_pos.le
          _ ≤ (μ {ω | u ≤ |X ω - mX|}).toReal / c₀ :=
              div_le_div_of_nonneg_left ENNReal.toReal_nonneg hc₀ hμS
      simpa [div_eq_inv_mul] using hdiv
  · intro N M p d hp hd π
    have hhost_inj : Function.Injective (fun e : HalfEdge d => e.1) := by
      intro e₁ e₂ h12
      rcases e₁ with ⟨i₁, a₁⟩
      rcases e₂ with ⟨i₂, a₂⟩
      dsimp only at h12
      subst h12
      congr 1
      have ha1 : a₁.1 = 0 := by have := a₁.2; have := hd i₁; omega
      have ha2 : a₂.1 = 0 := by have := a₂.2; have := hd i₁; omega
      exact Fin.ext (ha1.trans ha2.symm)
    have hpair_inj : Function.Injective (fun x : Fin M × Fin p => (π (finProdFinEquiv x)).1) :=
      hhost_inj.comp (π.injective.comp finProdFinEquiv.injective)
    constructor
    · intro j ℓ₁ ℓ₂ h
      have := hpair_inj h
      exact (Prod.mk.inj this).2
    · intro j₁ j₂ hne heq
      let ℓ₀ : Fin p := ⟨0, hp⟩
      have hmem1 : (π (finProdFinEquiv (j₁, ℓ₀))).1 ∈ configEdgeVerts π j₁ := by
        simp only [configEdgeVerts, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨ℓ₀, rfl⟩
      rw [heq] at hmem1
      simp only [configEdgeVerts, Finset.mem_image, Finset.mem_univ, true_and] at hmem1
      rcases hmem1 with ⟨ℓ₂, h2⟩
      have := hpair_inj h2
      exact hne (Prod.mk.inj this).1.symm

end RegularMezardParisi
