-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Concrete Configuration-Model `W₁`-Lipschitz Stability (`Lemma 5.1(i)`)

Directly proves the two-stage coupling bound on the concrete finite configuration-model
pressure `cmAvgLogZ`:
1. Single `p`-half-edge deletion (`d → d'` with `d' ≤ d` and `totalDeg d = totalDeg d' + p`):
   `|cmAvgLogZ (d := d) (fun _ => θ₀) h - cmAvgLogZ (d := d') (fun _ => θ₀) h| ≤ (2 * p - 1) * B`
   via the `Perm (HalfEdge d')`-equivariant double-averaging argument.
2. Equal-total-degree common-half-edge coupling (`totalDeg d₁ = totalDeg d₂ = M * p`):
   `|cmAvgLogZ (d := d₁) θ h - cmAvgLogZ (d := d₂) θ h| ≤ B * ∑ i, |(d₁ i : ℝ) - (d₂ i : ℝ)|`.
-/

public section

open scoped BigOperators

namespace RegularMezardParisi

private lemma abs_le_amp_local {p q : ℕ} (θ : (Fin p → Fin q) → ℝ) (s : Fin p → Fin q) :
    |θ s| ≤ amp θ := by
  have h : amp θ ≤ amp θ := le_rfl
  rw [amp, Finset.fold_max_le] at h
  exact h.2 s (Finset.mem_univ s)

private lemma log_sum_exp_diff_le {α : Type*} [Fintype α] [Nonempty α]
    (H₁ H₂ : α → ℝ) (C : ℝ) (_hC : 0 ≤ C) (hdiff : ∀ x, |H₁ x - H₂ x| ≤ C) :
    |Real.log (∑ x, Real.exp (H₁ x)) - Real.log (∑ x, Real.exp (H₂ x))| ≤ C := by
  have hpos1 : 0 < ∑ x : α, Real.exp (H₁ x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hpos2 : 0 < ∑ x : α, Real.exp (H₂ x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hle1 : ∑ x : α, Real.exp (H₁ x) ≤ Real.exp C * ∑ x : α, Real.exp (H₂ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff x)).2])
  have hle2 : ∑ x : α, Real.exp (H₂ x) ≤ Real.exp C * ∑ x : α, Real.exp (H₁ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff x)).1])
  rw [abs_le]
  constructor
  · have h := Real.log_le_log hpos2 hle2
    rw [Real.log_mul (Real.exp_pos _).ne' hpos1.ne', Real.log_exp] at h
    linarith
  · have h := Real.log_le_log hpos1 hle1
    rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp] at h
    linarith

/-- Stage 2 of Lemma 5.1(i): exact equal-total-degree common-half-edge coupling directly on
`cmAvgLogZ`. -/
theorem lem_5_1_concrete_cm_equal_deg_coupling
    {N M p q : ℕ} (hq : 1 ≤ q) (d₁ d₂ : Fin N → ℕ)
    (hd₁ : totalDeg d₁ = M * p) (hd₂ : totalDeg d₂ = M * p)
    (θ : Fin M → (Fin p → Fin q) → ℝ) (h : Fin N → Fin q → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hθ : ∀ j, amp (θ j) ≤ B) :
    |cmAvgLogZ (d := d₁) θ h - cmAvgLogZ (d := d₂) θ h| ≤
      B * ∑ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)| := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard1 : Fintype.card (HalfEdge d₁) = M * p := by
    simpa [HalfEdge, totalDeg] using hd₁
  have hcard2 : Fintype.card (HalfEdge d₂) = M * p := by
    simpa [HalfEdge, totalDeg] using hd₂
  -- Common half-edges: `(i, a)` with `a.1 < min (d₁ i) (d₂ i)`.
  let common₁ : Finset (HalfEdge d₁) := Finset.univ.filter (fun e => e.2.1 < min (d₁ e.1) (d₂ e.1))
  let common₂ : Finset (HalfEdge d₂) := Finset.univ.filter (fun e => e.2.1 < min (d₁ e.1) (d₂ e.1))
  let eCommon : {e : HalfEdge d₁ // e ∈ common₁} ≃ {e : HalfEdge d₂ // e ∈ common₂} := {
    toFun := fun ⟨⟨i, a⟩, ha⟩ =>
      have hlt : a.1 < min (d₁ i) (d₂ i) := (Finset.mem_filter.mp ha).2
      ⟨⟨i, ⟨a.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    invFun := fun ⟨⟨i, a⟩, ha⟩ =>
      have hlt : a.1 < min (d₁ i) (d₂ i) := (Finset.mem_filter.mp ha).2
      ⟨⟨i, ⟨a.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    left_inv := fun ⟨⟨i, a⟩, _⟩ => by ext <;> rfl
    right_inv := fun ⟨⟨i, a⟩, _⟩ => by ext <;> rfl
  }
  have hcard_common : common₁.card = common₂.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr eCommon
  have hcard_compl : (common₁ᶜ : Finset (HalfEdge d₁)).card =
      (common₂ᶜ : Finset (HalfEdge d₂)).card := by
    have h1 := Finset.card_compl_add_card common₁
    have h2 := Finset.card_compl_add_card common₂
    omega
  let eDiff : {e : HalfEdge d₁ // e ∉ common₁} ≃ {e : HalfEdge d₂ // e ∉ common₂} :=
    Fintype.equivOfCardEq (by
      have hc1 : Fintype.card {e : HalfEdge d₁ // e ∉ common₁} = (common₁ᶜ).card := by
        simpa [Finset.mem_compl] using (Fintype.card_coe (common₁ᶜ))
      have hc2 : Fintype.card {e : HalfEdge d₂ // e ∉ common₂} = (common₂ᶜ).card := by
        simpa [Finset.mem_compl] using (Fintype.card_coe (common₂ᶜ))
      rw [hc1, hc2, hcard_compl])
  let ψ : HalfEdge d₁ ≃ HalfEdge d₂ :=
    (Equiv.sumCompl (· ∈ common₁)).symm.trans
      ((Equiv.sumCongr eCommon eDiff).trans (Equiv.sumCompl (· ∈ common₂)))
  have hψ_common : ∀ e ∈ common₁, (ψ e).1 = e.1 := by
    intro e he
    simp [ψ, Equiv.sumCompl, eCommon, he]
  -- Count excess half-edges `common₁ᶜ.card = (1/2) ∑ |d₁ i - d₂ i|`.
  have hcommon₁_card : common₁.card = ∑ i : Fin N, min (d₁ i) (d₂ i) := by
    have hbij : common₁.card =
        ∑ i : Fin N, (Finset.univ.filter (fun a : Fin (d₁ i) => a.1 < min (d₁ i) (d₂ i))).card := by
      have : common₁ = Finset.univ.sigma (fun i : Fin N =>
          Finset.univ.filter (fun a : Fin (d₁ i) => a.1 < min (d₁ i) (d₂ i))) := by
        ext ⟨i, a⟩; simp [common₁]
      rw [this, Finset.card_sigma]
    rw [hbij]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hle : min (d₁ i) (d₂ i) ≤ d₁ i := min_le_left _ _
    let f : Fin (min (d₁ i) (d₂ i)) ↪ {a : Fin (d₁ i) // a.1 < min (d₁ i) (d₂ i)} :=
      ⟨fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 hle⟩, k.2⟩, fun a b hab => by
        apply Fin.ext; simpa using congrArg (fun x => x.1.1) hab⟩
    have hsurj : Function.Surjective f := fun ⟨a, ha⟩ => ⟨⟨a.1, ha⟩, by ext; rfl⟩
    have heq := Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, hsurj⟩)
    rw [Fintype.card_fin, Fintype.card_subtype] at heq
    exact heq.symm
  have hdiff_card_real : (2 : ℝ) * ((common₁ᶜ).card : ℝ) = ∑ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)| := by
    have hcompl_eq : (common₁ᶜ).card + ∑ i : Fin N, min (d₁ i) (d₂ i) = ∑ i : Fin N, d₁ i := by
      have h1 := Finset.card_compl_add_card common₁
      rw [hcommon₁_card, hcard1, ← hd₁] at h1
      exact h1
    have hsum_eq : (∑ i : Fin N, (d₁ i : ℝ)) = ∑ i : Fin N, (d₂ i : ℝ) := by
      have : totalDeg d₁ = totalDeg d₂ := hd₁.trans hd₂.symm
      exact_mod_cast this
    have hcompl_r : ((common₁ᶜ).card : ℝ) =
        (∑ i : Fin N, (d₁ i : ℝ)) - ∑ i : Fin N, min (d₁ i : ℝ) (d₂ i : ℝ) := by
      have h1 : ((common₁ᶜ).card : ℝ) + ∑ i : Fin N, min (d₁ i : ℝ) (d₂ i : ℝ) =
          ∑ i : Fin N, (d₁ i : ℝ) := by
        have hcast : ((common₁ᶜ).card : ℝ) + ∑ i : Fin N, ((min (d₁ i) (d₂ i) : ℕ) : ℝ) =
            ∑ i : Fin N, (d₁ i : ℝ) := by exact_mod_cast hcompl_eq
        simpa only [Nat.cast_min] using hcast
      linarith
    rw [hcompl_r]
    have hpw : ∀ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)| =
        (d₁ i : ℝ) + (d₂ i : ℝ) - 2 * min (d₁ i : ℝ) (d₂ i : ℝ) := by
      intro i
      rcases le_total (d₁ i) (d₂ i) with hle | hle
      · have hr : (d₁ i : ℝ) ≤ (d₂ i : ℝ) := by exact_mod_cast hle
        rw [min_eq_left hr, abs_of_nonpos (sub_nonpos.mpr hr)]; ring
      · have hr : (d₂ i : ℝ) ≤ (d₁ i : ℝ) := by exact_mod_cast hle
        rw [min_eq_right hr, abs_of_nonneg (sub_nonneg.mpr hr)]; ring
    simp_rw [hpw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  -- Pointwise shift for every bijection `π : Fin (M * p) ≃ HalfEdge d₁`.
  have hpt : ∀ π : Fin (M * p) ≃ HalfEdge d₁,
      |Real.log (configPartitionFn π θ h) - Real.log (configPartitionFn (π.trans ψ) θ h)| ≤
        B * ∑ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)| := by
    intro π
    apply log_sum_exp_diff_le _ _ _ (mul_nonneg hB (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    intro σ
    unfold configNegHam
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    set changed : Finset (Fin M) :=
      Finset.univ.filter (fun j => ∃ ℓ : Fin p, π (finProdFinEquiv (j, ℓ)) ∉ common₁)
    have hchanged_le : changed.card ≤ (common₁ᶜ).card := by
      have hex : ∀ j ∈ changed, ∃ ℓ : Fin p, π (finProdFinEquiv (j, ℓ)) ∈ common₁ᶜ := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨ℓ, hℓ⟩
        exact ⟨ℓ, Finset.mem_compl.mpr hℓ⟩
      choose fℓ hfℓ using hex
      let g : {j // j ∈ changed} → {e // e ∈ common₁ᶜ} :=
        fun ⟨j, hj⟩ => ⟨π (finProdFinEquiv (j, fℓ j hj)), hfℓ j hj⟩
      have hginj : Function.Injective g := by
        rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hEq
        have h1 : π (finProdFinEquiv (j₁, fℓ j₁ hj₁)) = π (finProdFinEquiv (j₂, fℓ j₂ hj₂)) :=
          congrArg Subtype.val hEq
        have h2 := finProdFinEquiv.injective (π.injective h1)
        exact Subtype.ext (Prod.mk.inj h2).1
      have hle := Fintype.card_le_of_injective g hginj
      rw [Fintype.card_coe, Fintype.card_coe] at hle
      exact hle
    have hsum_eq : (∑ j : Fin M,
        (θ j (fun ℓ => σ (π (finProdFinEquiv (j, ℓ))).1) -
          θ j (fun ℓ => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1))) =
        ∑ j ∈ changed,
        (θ j (fun ℓ => σ (π (finProdFinEquiv (j, ℓ))).1) -
          θ j (fun ℓ => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
      have hall : ∀ ℓ : Fin p, π (finProdFinEquiv (j, ℓ)) ∈ common₁ := by
        intro ℓ
        by_contra hnot
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ℓ, hnot⟩⟩)
      have harg : (fun ℓ : Fin p => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1) =
          (fun ℓ : Fin p => σ (π (finProdFinEquiv (j, ℓ))).1) := by
        funext ℓ; simp only [Equiv.trans_apply, hψ_common _ (hall ℓ)]
      rw [harg, sub_self]
    rw [hsum_eq]
    calc |∑ j ∈ changed,
            (θ j (fun ℓ => σ (π (finProdFinEquiv (j, ℓ))).1) -
              θ j (fun ℓ => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1))|
        ≤ ∑ j ∈ changed,
            |θ j (fun ℓ => σ (π (finProdFinEquiv (j, ℓ))).1) -
              θ j (fun ℓ => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ changed, (2 * B) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h1 := le_trans (abs_le_amp_local (θ j) (fun ℓ => σ (π (finProdFinEquiv (j, ℓ))).1)) (hθ j)
          have h2 := le_trans (abs_le_amp_local (θ j) (fun ℓ => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1)) (hθ j)
          have habs := abs_sub (θ j (fun ℓ => σ (π (finProdFinEquiv (j, ℓ))).1))
            (θ j (fun ℓ => σ ((π.trans ψ) (finProdFinEquiv (j, ℓ))).1))
          linarith
      _ = (changed.card : ℝ) * (2 * B) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((common₁ᶜ).card : ℝ) * (2 * B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hchanged_le) (by linarith)
      _ = B * ((2 : ℝ) * ((common₁ᶜ).card : ℝ)) := by ring
      _ = B * ∑ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)| := by rw [hdiff_card_real]
  -- Average over the bijection `π ↦ π.trans ψ`.
  let eBijs : (Fin (M * p) ≃ HalfEdge d₁) ≃ (Fin (M * p) ≃ HalfEdge d₂) :=
    Equiv.equivCongr (Equiv.refl _) ψ
  have hcard_bij : Fintype.card (Fin (M * p) ≃ HalfEdge d₁) =
      Fintype.card (Fin (M * p) ≃ HalfEdge d₂) := Fintype.card_congr eBijs
  have hcard_pos : 0 < Fintype.card (Fin (M * p) ≃ HalfEdge d₁) := by
    have : Nonempty (Fin (M * p) ≃ HalfEdge d₁) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard1])⟩
    exact Fintype.card_pos
  have hcard_rpos : (0 : ℝ) < (Fintype.card (Fin (M * p) ≃ HalfEdge d₁) : ℝ) := by
    exact_mod_cast hcard_pos
  unfold cmAvgLogZ
  rw [← hcard_bij, ← Equiv.sum_comp eBijs, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr hcard_rpos)]
  calc (Fintype.card (Fin (M * p) ≃ HalfEdge d₁) : ℝ)⁻¹ *
        |∑ π : Fin (M * p) ≃ HalfEdge d₁,
          (Real.log (configPartitionFn π θ h) - Real.log (configPartitionFn (eBijs π) θ h))|
      ≤ (Fintype.card (Fin (M * p) ≃ HalfEdge d₁) : ℝ)⁻¹ *
          ∑ π : Fin (M * p) ≃ HalfEdge d₁,
            |Real.log (configPartitionFn π θ h) - Real.log (configPartitionFn (eBijs π) θ h)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hcard_rpos).le
    _ ≤ (Fintype.card (Fin (M * p) ≃ HalfEdge d₁) : ℝ)⁻¹ *
          ∑ _π : Fin (M * p) ≃ HalfEdge d₁, (B * ∑ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ => ?_)) (inv_pos.mpr hcard_rpos).le
        exact hpt π
    _ = B * ∑ i : Fin N, |(d₁ i : ℝ) - (d₂ i : ℝ)| := by
        simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_rpos.ne']

/-- Stage 1 of Lemma 5.1(i): exact single `p`-half-edge deletion coupling directly on `cmAvgLogZ`
for any deterministic interaction `θ₀` with `amp θ₀ ≤ B`, via `Perm (HalfEdge d')`-equivariant
double averaging. -/
theorem lem_5_1_concrete_cm_p_deletion_step
    {N M p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (d d' : Fin N → ℕ)
    (hd' : ∀ i, d' i ≤ d i)
    (hD : totalDeg d = (M + 1) * p) (hD' : totalDeg d' = M * p)
    (θ₀ : (Fin p → Fin q) → ℝ) (h : Fin N → Fin q → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hθ : amp θ₀ ≤ B) :
    |cmAvgLogZ (d := d) (fun _ : Fin (M + 1) => θ₀) h -
      cmAvgLogZ (d := d') (fun _ : Fin M => θ₀) h| ≤
      ((2 * p - 1 : ℕ) : ℝ) * B := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcardD : Fintype.card (HalfEdge d) = (M + 1) * p := by simpa [HalfEdge, totalDeg] using hD
  have hcardD' : Fintype.card (HalfEdge d') = M * p := by simpa [HalfEdge, totalDeg] using hD'
  -- Canonical inclusion `ι : HalfEdge d' ↪ HalfEdge d`.
  let ι : HalfEdge d' ↪ HalfEdge d :=
    ⟨fun e => ⟨e.1, ⟨e.2.1, lt_of_lt_of_le e.2.2 (hd' e.1)⟩⟩,
      fun a b hab => by
        rcases a with ⟨i₁, a₁⟩; rcases b with ⟨i₂, a₂⟩
        have hi : i₁ = i₂ := congrArg Sigma.fst hab
        subst hi
        have ha : a₁.1 = a₂.1 := by
          have := congrArg (fun x : HalfEdge d => x.2.1) hab
          simpa using this
        exact Sigma.ext rfl (heq_of_eq (Fin.ext ha))⟩
  let rangeI : Finset (HalfEdge d) := Finset.univ.image ι
  have hrangeI_card : rangeI.card = M * p := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, hcardD']
  have hA_card : (rangeIᶜ : Finset (HalfEdge d)).card = p := by
    have h1 := Finset.card_compl_add_card rangeI
    rw [hrangeI_card, hcardD, add_mul, one_mul] at h1
    omega
  -- Extend any permutation `g : Equiv.Perm (HalfEdge d')` to `Equiv.Perm (HalfEdge d)` fixing `rangeIᶜ`.
  let eRange : HalfEdge d' ≃ {e : HalfEdge d // e ∈ rangeI} :=
    Equiv.ofBijective (fun e => ⟨ι e, Finset.mem_image_of_mem ι (Finset.mem_univ e)⟩)
      ⟨fun a b hab => ι.injective (congrArg Subtype.val hab),
       fun ⟨e, he⟩ => by
         rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
         exact ⟨a, rfl⟩⟩
  let extendPerm : Equiv.Perm (HalfEdge d') → Equiv.Perm (HalfEdge d) := fun g =>
    (Equiv.sumCompl (· ∈ rangeI)).symm.trans
      ((Equiv.sumCongr (eRange.symm.trans (g.trans eRange)) (Equiv.refl _)).trans
        (Equiv.sumCompl (· ∈ rangeI)))
  have hextend_apply : ∀ (g : Equiv.Perm (HalfEdge d')) (e : HalfEdge d'),
      extendPerm g (ι e) = ι (g e) := by
    intro g e
    have hmem : ι e ∈ rangeI := Finset.mem_image_of_mem ι (Finset.mem_univ e)
    have h1 : eRange.symm ⟨ι e, hmem⟩ = e := by
      apply eRange.injective
      rw [eRange.apply_symm_apply]
      rfl
    simp [extendPerm, Equiv.sumCompl, hmem, h1, eRange]
    rfl
  -- For each `π : Fin ((M + 1) * p) ≃ HalfEdge d`, construct one partner `Φ π : Fin (M * p) ≃ HalfEdge d'`
  -- copying all good hyperedges of `π` (those with all `p` slots in `rangeI`) into the first `g` hyperedges.
  have hpartner : ∀ π : Fin ((M + 1) * p) ≃ HalfEdge d,
      ∃ (π' : Fin (M * p) ≃ HalfEdge d'),
        ∀ g : Equiv.Perm (HalfEdge d'),
          |Real.log (configPartitionFn (π.trans (extendPerm g)) (fun _ : Fin (M + 1) => θ₀) h) -
            Real.log (configPartitionFn (π'.trans g) (fun _ : Fin M => θ₀) h)| ≤
            ((2 * p - 1 : ℕ) : ℝ) * B := by
    intro π
    let badE : Finset (Fin (M + 1)) :=
      Finset.univ.filter (fun j => ∃ ℓ : Fin p, π (finProdFinEquiv (j, ℓ)) ∉ rangeI)
    let goodE : Finset (Fin (M + 1)) := badEᶜ
    have hbad_pos : 1 ≤ badE.card := by
      have hAne : (rangeIᶜ : Finset (HalfEdge d)).Nonempty := Finset.card_pos.mp (by omega)
      rcases hAne with ⟨a, ha⟩
      let s := π.symm a
      let jp := finProdFinEquiv.symm s
      have hmem : jp.1 ∈ badE := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨jp.2, ?_⟩⟩
        have hEq : π (finProdFinEquiv (jp.1, jp.2)) = a := by
          have hpair : (jp.1, jp.2) = jp := Prod.mk.eta
          rw [hpair]
          simp only [jp, Equiv.apply_symm_apply, s]
        rw [hEq]
        exact Finset.mem_compl.mp ha
      exact Finset.one_le_card.mpr ⟨jp.1, hmem⟩
    have hbad_le : badE.card ≤ p := by
      have hex : ∀ j ∈ badE, ∃ ℓ : Fin p, π (finProdFinEquiv (j, ℓ)) ∈ rangeIᶜ := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨ℓ, hℓ⟩
        exact ⟨ℓ, Finset.mem_compl.mpr hℓ⟩
      choose fℓ hfℓ using hex
      let inj : {j // j ∈ badE} → {e // e ∈ rangeIᶜ} :=
        fun ⟨j, hj⟩ => ⟨π (finProdFinEquiv (j, fℓ j hj)), hfℓ j hj⟩
      have hinj : Function.Injective inj := by
        rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hEq
        have h1 := finProdFinEquiv.injective (π.injective (congrArg Subtype.val hEq))
        exact Subtype.ext (Prod.mk.inj h1).1
      have hle := Fintype.card_le_of_injective inj hinj
      rw [Fintype.card_coe, Fintype.card_coe, hA_card] at hle
      exact hle
    have hgood_le : goodE.card ≤ M := by
      have h1 := Finset.card_compl_add_card badE
      simp only [Fintype.card_fin] at h1
      change goodE.card + badE.card = M + 1 at h1
      omega
    -- Embed `goodE` into `Fin M`.
    let eGood : {j : Fin (M + 1) // j ∈ goodE} ≃ Fin goodE.card :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])
    let goodEmb : {j : Fin (M + 1) // j ∈ goodE} ↪ Fin M :=
      ⟨fun j => ⟨(eGood j).1, lt_of_lt_of_le (eGood j).2 hgood_le⟩,
        fun a b hab => eGood.injective (Fin.ext (congrArg (fun x : Fin M => x.1) hab))⟩
    -- Good slots in `Fin (M * p)` and their target half-edges in `HalfEdge d'`.
    let goodSlots : Finset (Fin (M * p)) :=
      Finset.univ.filter (fun s => (finProdFinEquiv.symm s).1 ∈ Set.range goodEmb)
    let toHalf : {s : Fin (M * p) // s ∈ goodSlots} → HalfEdge d' := fun ⟨s, hs⟩ =>
      let jp := finProdFinEquiv.symm s
      let j₀ : {j : Fin (M + 1) // j ∈ goodE} := Classical.choose ((Finset.mem_filter.mp hs).2)
      have hmem : π (finProdFinEquiv (j₀.1, jp.2)) ∈ rangeI := by
        by_contra hnot
        have hbad : j₀.1 ∈ badE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨jp.2, hnot⟩⟩
        exact (Finset.mem_compl.mp j₀.2) hbad
      eRange.symm ⟨π (finProdFinEquiv (j₀.1, jp.2)), hmem⟩
    have htoHalf_inj : Function.Injective toHalf := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hEq
      have h1 := congrArg (fun x => (eRange x).1) hEq
      dsimp only [toHalf] at h1
      rw [eRange.apply_symm_apply, eRange.apply_symm_apply] at h1
      have h2 := finProdFinEquiv.injective (π.injective h1)
      have hj : (Classical.choose ((Finset.mem_filter.mp hs₁).2)).1 =
          (Classical.choose ((Finset.mem_filter.mp hs₂).2)).1 := (Prod.mk.inj h2).1
      have hℓ : (finProdFinEquiv.symm s₁).2 = (finProdFinEquiv.symm s₂).2 := (Prod.mk.inj h2).2
      have hsub : Classical.choose ((Finset.mem_filter.mp hs₁).2) =
          Classical.choose ((Finset.mem_filter.mp hs₂).2) := Subtype.ext hj
      have hj1 := Classical.choose_spec ((Finset.mem_filter.mp hs₁).2)
      have hj2 := Classical.choose_spec ((Finset.mem_filter.mp hs₂).2)
      have hfst : (finProdFinEquiv.symm s₁).1 = (finProdFinEquiv.symm s₂).1 := by
        rw [← hj1, ← hj2, hsub]
      apply Subtype.ext
      apply finProdFinEquiv.symm.injective
      exact Prod.ext hfst hℓ
    let imgGood : Finset (HalfEdge d') := Finset.univ.image toHalf
    have himg_card : imgGood.card = goodSlots.card := by
      rw [Finset.card_image_of_injective _ htoHalf_inj, Finset.card_univ, Fintype.card_coe]
    have hcompl_card : (goodSlotsᶜ : Finset (Fin (M * p))).card =
        (imgGoodᶜ : Finset (HalfEdge d')).card := by
      have h1 := Finset.card_compl_add_card goodSlots
      have h2 := Finset.card_compl_add_card imgGood
      rw [Fintype.card_fin] at h1
      rw [hcardD', himg_card] at h2
      omega
    let eGoodSlot : {s : Fin (M * p) // s ∈ goodSlots} ≃ {e : HalfEdge d' // e ∈ imgGood} :=
      Equiv.ofBijective (fun s => ⟨toHalf s, Finset.mem_image_of_mem toHalf (Finset.mem_univ s)⟩)
        ⟨fun a b hab => htoHalf_inj (congrArg Subtype.val hab),
         fun ⟨e, he⟩ => by
           rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
           exact ⟨a, rfl⟩⟩
    let eRest : {s : Fin (M * p) // s ∉ goodSlots} ≃ {e : HalfEdge d' // e ∉ imgGood} :=
      Fintype.equivOfCardEq (by
        have hc1 : Fintype.card {s : Fin (M * p) // s ∉ goodSlots} = (goodSlotsᶜ).card := by
          simpa [Finset.mem_compl] using (Fintype.card_coe (goodSlotsᶜ))
        have hc2 : Fintype.card {e : HalfEdge d' // e ∉ imgGood} = (imgGoodᶜ).card := by
          simpa [Finset.mem_compl] using (Fintype.card_coe (imgGoodᶜ))
        rw [hc1, hc2, hcompl_card])
    let π' : Fin (M * p) ≃ HalfEdge d' :=
      (Equiv.sumCompl (· ∈ goodSlots)).symm.trans
        ((Equiv.sumCongr eGoodSlot eRest).trans (Equiv.sumCompl (· ∈ imgGood)))
    have hπ'_good : ∀ (j : {j : Fin (M + 1) // j ∈ goodE}) (ℓ : Fin p),
        ι (π' (finProdFinEquiv (goodEmb j, ℓ))) = π (finProdFinEquiv (j.1, ℓ)) := by
      intro j ℓ
      set s := finProdFinEquiv (goodEmb j, ℓ)
      have hs : s ∈ goodSlots := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [s, Equiv.symm_apply_apply]
        exact ⟨j, rfl⟩
      have hπ's : π' s = toHalf ⟨s, hs⟩ := by
        simp [π', Equiv.sumCompl, hs, eGoodSlot]
        rfl
      rw [hπ's]
      dsimp only [toHalf]
      have hj_eq : Classical.choose ((Finset.mem_filter.mp hs).2) = j := by
        apply goodEmb.injective
        have hspec := Classical.choose_spec ((Finset.mem_filter.mp hs).2)
        have hfst : (finProdFinEquiv.symm s).1 = goodEmb j := by
          simp [s]
        exact hspec.trans hfst
      have h2 : ∀ x : HalfEdge d', ι x = (eRange x).1 := fun _ => rfl
      rw [h2, eRange.apply_symm_apply]
      have hℓ_eq : (finProdFinEquiv.symm s).2 = ℓ := by simp [s]
      rw [hℓ_eq, hj_eq]
    refine ⟨π', fun g => ?_⟩
    apply log_sum_exp_diff_le _ _ _ (mul_nonneg (Nat.cast_nonneg _) hB)
    intro σ
    unfold configNegHam
    rw [add_sub_add_right_eq_sub]
    -- Split sums into good edges vs bad/extra edges.
    let imgGoodE : Finset (Fin M) := Finset.univ.image goodEmb
    have hsum_good : (∑ j ∈ goodE, θ₀ (fun ℓ => σ ((π.trans (extendPerm g)) (finProdFinEquiv (j, ℓ))).1)) =
        ∑ j' ∈ imgGoodE, θ₀ (fun ℓ => σ ((π'.trans g) (finProdFinEquiv (j', ℓ))).1) := by
      rw [Finset.sum_image (fun a _ b _ hab => goodEmb.injective hab)]
      rw [← Finset.sum_coe_sort goodE]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1; funext ℓ
      simp only [Equiv.trans_apply, ← hπ'_good j ℓ, hextend_apply]
      rfl
    have hsplit1 : (∑ j : Fin (M + 1), θ₀ (fun ℓ => σ ((π.trans (extendPerm g)) (finProdFinEquiv (j, ℓ))).1)) =
        (∑ j ∈ goodE, θ₀ (fun ℓ => σ ((π.trans (extendPerm g)) (finProdFinEquiv (j, ℓ))).1)) +
        (∑ j ∈ badE, θ₀ (fun ℓ => σ ((π.trans (extendPerm g)) (finProdFinEquiv (j, ℓ))).1)) := by
      have hs := Finset.sum_add_sum_compl badE
        (fun j : Fin (M + 1) => θ₀ (fun ℓ => σ ((π.trans (extendPerm g)) (finProdFinEquiv (j, ℓ))).1))
      linarith
    have hsplit2 : (∑ j' : Fin M, θ₀ (fun ℓ => σ ((π'.trans g) (finProdFinEquiv (j', ℓ))).1)) =
        (∑ j' ∈ imgGoodE, θ₀ (fun ℓ => σ ((π'.trans g) (finProdFinEquiv (j', ℓ))).1)) +
        (∑ j' ∈ imgGoodEᶜ, θ₀ (fun ℓ => σ ((π'.trans g) (finProdFinEquiv (j', ℓ))).1)) := by
      exact (Finset.sum_add_sum_compl imgGoodE _).symm
    rw [hsplit1, hsplit2, hsum_good, add_sub_add_left_eq_sub]
    have himgGoodE_card : imgGoodE.card = goodE.card := by
      rw [Finset.card_image_of_injective _ goodEmb.injective, Finset.card_univ, Fintype.card_coe]
    have hrest_card : (imgGoodEᶜ).card = badE.card - 1 := by
      have h1 := Finset.card_compl_add_card imgGoodE
      have h2 := Finset.card_compl_add_card badE
      simp only [Fintype.card_fin] at h1 h2
      rw [himgGoodE_card] at h1
      change (imgGoodEᶜ).card + goodE.card = M at h1
      change goodE.card + badE.card = M + 1 at h2
      omega
    have hbound1 : |∑ j ∈ badE, θ₀ (fun ℓ => σ ((π.trans (extendPerm g)) (finProdFinEquiv (j, ℓ))).1)| ≤
        (badE.card : ℝ) * B := by
      calc |∑ j ∈ badE, _| ≤ ∑ j ∈ badE, |θ₀ _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ badE, B := Finset.sum_le_sum (fun j _ => le_trans (abs_le_amp_local θ₀ _) hθ)
        _ = (badE.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbound2 : |∑ j' ∈ imgGoodEᶜ, θ₀ (fun ℓ => σ ((π'.trans g) (finProdFinEquiv (j', ℓ))).1)| ≤
        ((badE.card - 1 : ℕ) : ℝ) * B := by
      calc |∑ j' ∈ imgGoodEᶜ, _| ≤ ∑ j' ∈ imgGoodEᶜ, |θ₀ _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j' ∈ imgGoodEᶜ, B := Finset.sum_le_sum (fun j' _ => le_trans (abs_le_amp_local θ₀ _) hθ)
        _ = ((imgGoodEᶜ).card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((badE.card - 1 : ℕ) : ℝ) * B := by rw [hrest_card]
    have htot_nat : badE.card + (badE.card - 1) ≤ 2 * p - 1 := by omega
    have htot_r : (badE.card : ℝ) + ((badE.card - 1 : ℕ) : ℝ) ≤ ((2 * p - 1 : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    calc |(∑ j ∈ badE, _) - (∑ j' ∈ imgGoodEᶜ, _)|
        ≤ |∑ j ∈ badE, _| + |∑ j' ∈ imgGoodEᶜ, _| := abs_sub _ _
      _ ≤ (badE.card : ℝ) * B + ((badE.card - 1 : ℕ) : ℝ) * B := add_le_add hbound1 hbound2
      _ = ((badE.card : ℝ) + ((badE.card - 1 : ℕ) : ℝ)) * B := by ring
      _ ≤ ((2 * p - 1 : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right htot_r hB
  choose Φ hΦ using hpartner
  -- Double-average over `(π, g) ∈ (Fin ((M + 1) * p) ≃ HalfEdge d) × Perm (HalfEdge d')`.
  have : Nonempty (Fin ((M + 1) * p) ≃ HalfEdge d) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardD])⟩
  have : Nonempty (Fin (M * p) ≃ HalfEdge d') :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardD'])⟩
  set C₁ : ℝ := (Fintype.card (Fin ((M + 1) * p) ≃ HalfEdge d) : ℝ)
  set C₂ : ℝ := (Fintype.card (Equiv.Perm (HalfEdge d')) : ℝ)
  have hC₁ : 0 < C₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hC₂ : 0 < C₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hC₂_eq : Fintype.card (Equiv.Perm (HalfEdge d')) = Fintype.card (Fin (M * p) ≃ HalfEdge d') := by
    let e0 : Fin (M * p) ≃ HalfEdge d' := Classical.arbitrary _
    exact Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (HalfEdge d'))).symm
  have havg1 : (C₁ * C₂)⁻¹ *
      ∑ π : Fin ((M + 1) * p) ≃ HalfEdge d, ∑ g : Equiv.Perm (HalfEdge d'),
        Real.log (configPartitionFn (π.trans (extendPerm g)) (fun _ : Fin (M + 1) => θ₀) h) =
      cmAvgLogZ (d := d) (fun _ : Fin (M + 1) => θ₀) h := by
    rw [Finset.sum_comm]
    have hinner : ∀ g : Equiv.Perm (HalfEdge d'),
        (∑ π : Fin ((M + 1) * p) ≃ HalfEdge d,
          Real.log (configPartitionFn (π.trans (extendPerm g)) (fun _ : Fin (M + 1) => θ₀) h)) =
        ∑ π : Fin ((M + 1) * p) ≃ HalfEdge d,
          Real.log (configPartitionFn π (fun _ : Fin (M + 1) => θ₀) h) := by
      intro g
      let eG : (Fin ((M + 1) * p) ≃ HalfEdge d) ≃ (Fin ((M + 1) * p) ≃ HalfEdge d) :=
        { toFun := fun π => π.trans (extendPerm g)
          invFun := fun π => π.trans (extendPerm g).symm
          left_inv := fun π => Equiv.ext (fun x => by simp)
          right_inv := fun π => Equiv.ext (fun x => by simp) }
      exact Equiv.sum_comp eG (fun π => Real.log (configPartitionFn π (fun _ : Fin (M + 1) => θ₀) h))
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold cmAvgLogZ
    dsimp only [C₁, C₂] at hC₁ hC₂ ⊢
    field_simp [hC₁.ne', hC₂.ne']
  have havg2 : (C₁ * C₂)⁻¹ *
      ∑ π : Fin ((M + 1) * p) ≃ HalfEdge d, ∑ g : Equiv.Perm (HalfEdge d'),
        Real.log (configPartitionFn ((Φ π).trans g) (fun _ : Fin M => θ₀) h) =
      cmAvgLogZ (d := d') (fun _ : Fin M => θ₀) h := by
    have hinner : ∀ π : Fin ((M + 1) * p) ≃ HalfEdge d,
        (∑ g : Equiv.Perm (HalfEdge d'),
          Real.log (configPartitionFn ((Φ π).trans g) (fun _ : Fin M => θ₀) h)) =
        ∑ π' : Fin (M * p) ≃ HalfEdge d',
          Real.log (configPartitionFn π' (fun _ : Fin M => θ₀) h) := by
      intro π
      let eTrans : Equiv.Perm (HalfEdge d') ≃ (Fin (M * p) ≃ HalfEdge d') :=
        { toFun := fun g => (Φ π).trans g
          invFun := fun π' => (Φ π).symm.trans π'
          left_inv := fun g => Equiv.ext (fun x => by simp)
          right_inv := fun π' => Equiv.ext (fun x => by simp) }
      exact Equiv.sum_comp eTrans (fun π' => Real.log (configPartitionFn π' (fun _ : Fin M => θ₀) h))
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold cmAvgLogZ
    have hC₂_r : (Fintype.card (Fin (M * p) ≃ HalfEdge d') : ℝ) = C₂ := by
      dsimp only [C₂]; exact_mod_cast hC₂_eq.symm
    rw [hC₂_r]
    dsimp only [C₁, C₂] at hC₁ hC₂ ⊢
    field_simp [hC₁.ne', hC₂.ne']
  rw [← havg1, ← havg2, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hC₁ hC₂))]
  calc (C₁ * C₂)⁻¹ * |∑ π, ((∑ g, Real.log (configPartitionFn (π.trans (extendPerm g)) (fun _ => θ₀) h)) -
          (∑ g, Real.log (configPartitionFn ((Φ π).trans g) (fun _ => θ₀) h)))|
      ≤ (C₁ * C₂)⁻¹ * ∑ π, |(∑ g, Real.log (configPartitionFn (π.trans (extendPerm g)) (fun _ => θ₀) h)) -
          (∑ g, Real.log (configPartitionFn ((Φ π).trans g) (fun _ => θ₀) h))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr (mul_pos hC₁ hC₂)).le
    _ ≤ (C₁ * C₂)⁻¹ * ∑ π, ∑ g,
          |Real.log (configPartitionFn (π.trans (extendPerm g)) (fun _ => θ₀) h) -
            Real.log (configPartitionFn ((Φ π).trans g) (fun _ => θ₀) h)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ => ?_)) (inv_pos.mpr (mul_pos hC₁ hC₂)).le
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (C₁ * C₂)⁻¹ * ∑ _π : Fin ((M + 1) * p) ≃ HalfEdge d,
          ∑ _g : Equiv.Perm (HalfEdge d'), (((2 * p - 1 : ℕ) : ℝ) * B) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ =>
          Finset.sum_le_sum (fun g _ => hΦ π g))) (inv_pos.mpr (mul_pos hC₁ hC₂)).le
    _ = ((2 * p - 1 : ℕ) : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [C₁, C₂] at hC₁ hC₂ ⊢
        field_simp [hC₁.ne', hC₂.ne']

end RegularMezardParisi
