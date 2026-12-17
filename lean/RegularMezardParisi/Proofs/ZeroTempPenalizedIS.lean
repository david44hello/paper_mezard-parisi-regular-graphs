-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Proof of Lemma 7.1 and Theorem 1.2 Core: Zero-Temperature Squeeze, Shannon-Entropy
Monotonicity, and Penalized Independent-Set Identity

Proves `lem_7_1_zero_temp_and_penalized_is_identity_proved` from Lean's standard foundations alone.
-/

public section

open scoped BigOperators

namespace RegularMezardParisi

private lemma gibbsWeight_pos {α : Type*} [Fintype α] [Nonempty α]
    (H : α → ℝ) (β : ℝ) (σ : α) :
    0 < gibbsWeight H β σ := by
  unfold gibbsWeight
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

private lemma gibbsWeight_sum_one {α : Type*} [Fintype α] [Nonempty α]
    (H : α → ℝ) (β : ℝ) :
    ∑ σ : α, gibbsWeight H β σ = 1 := by
  have hZ : 0 < ∑ τ : α, Real.exp (β * H τ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [gibbsWeight, ← Finset.sum_div]
  exact div_self hZ.ne'

private lemma gibbsWeight_le_one {α : Type*} [Fintype α] [Nonempty α]
    (H : α → ℝ) (β : ℝ) (σ : α) :
    gibbsWeight H β σ ≤ 1 := by
  have hZ : 0 < ∑ τ : α, Real.exp (β * H τ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold gibbsWeight
  rw [div_le_one hZ]
  exact Finset.single_le_sum (f := fun τ => Real.exp (β * H τ))
    (fun τ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)

private lemma shannonEntropy_gibbs_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (H : α → ℝ) (β : ℝ) :
    0 ≤ shannonEntropy (gibbsWeight H β) := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos (fun σ _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (gibbsWeight_pos H β σ).le
    (Real.log_nonpos (gibbsWeight_pos H β σ).le (gibbsWeight_le_one H β σ))

private lemma hasDerivAt_zeroTempFreeEnergy {N q : ℕ} (H : (Fin N → Fin q) → ℝ)
    (hN : 1 ≤ N) (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (zeroTempFreeEnergy H)
      (- shannonEntropy (gibbsWeight H β) / (β ^ 2 * (N : ℝ))) β := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set Z : ℝ → ℝ := fun b => ∑ σ : Fin N → Fin q, Real.exp (b * H σ)
  have hZ_pos : 0 < Z β :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ_deriv : HasDerivAt Z (∑ σ : Fin N → Fin q, Real.exp (β * H σ) * H σ) β := by
    have h1 : ∀ σ ∈ (Finset.univ : Finset (Fin N → Fin q)),
        HasDerivAt (fun b => Real.exp (b * H σ)) (Real.exp (β * H σ) * (1 * H σ)) β := by
      intro σ _
      exact ((hasDerivAt_id β).mul_const (H σ)).exp
    simpa [one_mul] using HasDerivAt.fun_sum h1
  have hlogZ : HasDerivAt (fun b => Real.log (Z b))
      ((∑ σ : Fin N → Fin q, Real.exp (β * H σ) * H σ) / Z β) β :=
    hZ_deriv.log hZ_pos.ne'
  have hinv : HasDerivAt (fun b : ℝ => (b * (N : ℝ))⁻¹)
      (-((N : ℝ)) / (β * (N : ℝ)) ^ 2) β := by
    have hmul : HasDerivAt (fun b : ℝ => b * (N : ℝ)) (1 * (N : ℝ)) β :=
      (hasDerivAt_id β).mul_const (N : ℝ)
    simpa [one_mul] using hmul.fun_inv (mul_pos hβ hNpos).ne'
  have hprod := hinv.fun_mul hlogZ
  have hEq : (fun b => (b * (N : ℝ))⁻¹ * Real.log (Z b)) = zeroTempFreeEnergy H := rfl
  rw [hEq] at hprod
  convert hprod using 1
  have hsum_mu : ∑ σ : Fin N → Fin q, gibbsWeight H β σ = 1 := gibbsWeight_sum_one H β
  have hlog_mu : ∀ σ : Fin N → Fin q,
      Real.log (gibbsWeight H β σ) = β * H σ - Real.log (Z β) := by
    intro σ
    simp only [gibbsWeight, Z]
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have hent : -shannonEntropy (gibbsWeight H β) =
      β * ((∑ σ : Fin N → Fin q, Real.exp (β * H σ) * H σ) / Z β) - Real.log (Z β) := by
    simp only [shannonEntropy, neg_neg]
    calc ∑ σ : Fin N → Fin q, gibbsWeight H β σ * Real.log (gibbsWeight H β σ)
        = ∑ σ : Fin N → Fin q, (gibbsWeight H β σ * (β * H σ) - gibbsWeight H β σ * Real.log (Z β)) := by
          refine Finset.sum_congr rfl (fun σ _ => by rw [hlog_mu σ]; ring)
      _ = (∑ σ : Fin N → Fin q, gibbsWeight H β σ * (β * H σ)) -
          (∑ σ : Fin N → Fin q, gibbsWeight H β σ * Real.log (Z β)) := Finset.sum_sub_distrib _ _
      _ = β * ((∑ σ : Fin N → Fin q, Real.exp (β * H σ) * H σ) / Z β) - Real.log (Z β) := by
          have h1 : (∑ σ : Fin N → Fin q, gibbsWeight H β σ * Real.log (Z β)) = Real.log (Z β) := by
            rw [← Finset.sum_mul, hsum_mu, one_mul]
          have h2 : (∑ σ : Fin N → Fin q, gibbsWeight H β σ * (β * H σ)) =
              β * ((∑ σ : Fin N → Fin q, Real.exp (β * H σ) * H σ) / Z β) := by
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            simp only [gibbsWeight, Z]
            ring
          rw [h1, h2]
  rw [hent]
  field_simp [hβ.ne', hNpos.ne']
  ring

private lemma penalizedISHamiltonian_le_indep {N p : ℕ} (G : SimpleHypergraph N p) (hp : 1 ≤ p) :
    ∀ k : ℕ, ∀ σ : Fin N → Bool,
      (Finset.univ.filter (fun i : Fin N => σ i = true)).card = k →
      penalizedISHamiltonian G σ ≤ (indepNumber G : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro σ hk
    set S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => σ i = true)
    by_cases hInd : ∀ e ∈ G.edges, ¬ e ⊆ S
    · have hS_mem : S ∈ Finset.univ.filter (fun T : Finset (Fin N) => ∀ e ∈ G.edges, ¬ e ⊆ T) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hInd
      have hcard_le : S.card ≤ indepNumber G := by
        have h : indepNumber G ≤ indepNumber G := le_rfl
        rw [indepNumber, Finset.fold_max_le] at h
        exact h.2 S hS_mem
      have hsum_eq : (∑ i : Fin N, if σ i then (1 : ℝ) else 0) = (S.card : ℝ) := by
        simp [S]
      have hpen_nn : 0 ≤ ∑ e ∈ G.edges, if ∀ i ∈ e, σ i = true then (1 : ℝ) else 0 :=
        Finset.sum_nonneg (fun e _ => by split_ifs <;> norm_num)
      have hcard_r : (S.card : ℝ) ≤ (indepNumber G : ℝ) := by exact_mod_cast hcard_le
      unfold penalizedISHamiltonian
      linarith
    · push Not at hInd
      rcases hInd with ⟨e₀, he₀_mem, he₀_sub⟩
      have he₀_card : e₀.card = p := G.card_eq e₀ he₀_mem
      have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by omega)
      rcases he₀_ne with ⟨v, hv_e₀⟩
      have hv_S : v ∈ S := he₀_sub hv_e₀
      have hv_true : σ v = true := (Finset.mem_filter.mp hv_S).2
      let σ' : Fin N → Bool := Function.update σ v false
      set S' : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => σ' i = true)
      have hS'_eq : S' = S.erase v := by
        ext i
        simp only [S', S, σ', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hi : i = v
        · subst hi; simp
        · simp [hi]
      have hS'_card : S'.card < k := by
        rw [hS'_eq, Finset.card_erase_of_mem hv_S, hk]
        have : 0 < S.card := Finset.card_pos.mpr ⟨v, hv_S⟩
        omega
      have hIH := ih S'.card hS'_card σ' rfl
      have h1 : (∑ i : Fin N, if σ' i then (1 : ℝ) else 0) =
          (∑ i : Fin N, if σ i then (1 : ℝ) else 0) - 1 := by
        have hS_sum : (∑ i : Fin N, if σ i then (1 : ℝ) else 0) = (S.card : ℝ) := by simp [S]
        have hS'_sum : (∑ i : Fin N, if σ' i then (1 : ℝ) else 0) = (S'.card : ℝ) := by simp [S']
        rw [hS_sum, hS'_sum, hS'_eq, Finset.card_erase_of_mem hv_S]
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv_S⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have h2 : (∑ e ∈ G.edges, if ∀ i ∈ e, σ' i = true then (1 : ℝ) else 0) + 1 ≤
          ∑ e ∈ G.edges, if ∀ i ∈ e, σ i = true then (1 : ℝ) else 0 := by
        have hsplit := Finset.add_sum_erase G.edges
          (fun e => if ∀ i ∈ e, σ i = true then (1 : ℝ) else 0) he₀_mem
        have hsplit' := Finset.add_sum_erase G.edges
          (fun e => if ∀ i ∈ e, σ' i = true then (1 : ℝ) else 0) he₀_mem
        have he₀_full : ∀ i ∈ e₀, σ i = true := fun i hi => (Finset.mem_filter.mp (he₀_sub hi)).2
        have he₀_not_full : ¬ ∀ i ∈ e₀, σ' i = true := by
          intro h; have h1 := h v hv_e₀
          have h2 : σ' v = false := by simp [σ']
          rw [h2] at h1
          exact Bool.false_ne_true h1
        have hle_rest : (∑ e ∈ G.edges.erase e₀, if ∀ i ∈ e, σ' i = true then (1 : ℝ) else 0) ≤
            ∑ e ∈ G.edges.erase e₀, if ∀ i ∈ e, σ i = true then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          split_ifs with h' h
          · exact le_rfl
          · exfalso; apply h; intro i hi
            have h'i := h' i hi
            by_cases hiv : i = v
            · subst hiv; simp [σ'] at h'i
            · simpa [σ', hiv] using h'i
          · norm_num
          · exact le_rfl
        rw [ite_eq_left he₀_full] at hsplit
        rw [ite_eq_right he₀_not_full, zero_add] at hsplit'
        linarith
      have hH_le : penalizedISHamiltonian G σ ≤ penalizedISHamiltonian G σ' := by
        unfold penalizedISHamiltonian
        linarith
      exact le_trans hH_le hIH

/-- Complete proof of Lemma 7.1 and Theorem 1.2 core (`lem_7_1_zero_temp_and_penalized_is_identity`). -/
theorem lem_7_1_zero_temp_and_penalized_is_identity_proved :
    (∀ {N q : ℕ} (H : (Fin N → Fin q) → ℝ) (β : ℝ),
      1 ≤ N → 1 ≤ q → 0 < β →
      maxEnergy H / (N : ℝ) ≤ zeroTempFreeEnergy H β ∧
      zeroTempFreeEnergy H β ≤ maxEnergy H / (N : ℝ) + Real.log (q : ℝ) / β ∧
      0 ≤ shannonEntropy (gibbsWeight H β) ∧
      HasDerivAt (zeroTempFreeEnergy H)
        (- shannonEntropy (gibbsWeight H β) / (β ^ 2 * (N : ℝ))) β) ∧
    (∀ {N q : ℕ} (H : (Fin N → Fin q) → ℝ),
      1 ≤ N → 1 ≤ q → AntitoneOn (zeroTempFreeEnergy H) (Set.Ioi (0 : ℝ))) ∧
    (∀ {N p : ℕ} (G : SimpleHypergraph N p),
      1 ≤ p → sSup (Set.range (penalizedISHamiltonian G)) = (indepNumber G : ℝ)) ∧
    (∀ {p : ℕ} (β : ℝ), 0 < β →
      IsIsingPTPointwise (penalizedISTheta (p := p) β) 1 (-(1 - Real.exp (-2 * β)))
        (fun (_ : Fin p) (s : Fin 2) => (1 + isingSign s) / 2) ∧
      (∀ s : Fin 2, 0 ≤ (1 + isingSign s) / 2) ∧
      (∀ n : ℕ, 0 < (-( -(1 - Real.exp (-2 * β)))) ^ n)) ∧
    (∀ {p : ℕ} (β J : ℝ) (s : Fin p → Fin 2),
      Real.exp (β * J * ∏ ℓ : Fin p, isingSign (s ℓ)) =
        Real.cosh (β * J) * (1 + Real.tanh (β * J) * ∏ ℓ : Fin p, isingSign (s ℓ)) ∧
      |Real.tanh (β * J)| < 1) ∧
    (∀ {p q : ℕ} (β : ℝ) (s : Fin p → Fin q),
      1 ≤ p → 0 ≤ β →
      Real.exp (pottsTheta β s) =
        1 - (1 - Real.exp (-β)) * ∑ c : Fin q, ∏ ℓ : Fin p, (if s ℓ = c then (1 : ℝ) else 0)) ∧
    (∀ (A x₁ x₂ : ℝ), 0 < A → 0 < x₁ → x₁ < 1 → 0 < x₂ → x₂ < 1 →
      let r : ℝ := Real.sqrt (1 - Real.exp (-A))
      1 - (1 - Real.exp (-A)) * x₁ * x₂ = 1 - (r * x₁) * (r * x₂) ∧ r * x₁ ≤ x₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N q H β hN hq hβ
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hβN : 0 < β * (N : ℝ) := mul_pos hβ hNpos
    have hne : (Set.range H).Nonempty := Set.range_nonempty H
    have hfin : (Set.range H).Finite := Set.finite_range H
    obtain ⟨σ_max, _, hσ_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N → Fin q)) H Finset.univ_nonempty
    have hE_eq : maxEnergy H = H σ_max := by
      unfold maxEnergy
      apply le_antisymm
      · refine csSup_le hne ?_
        rintro _ ⟨σ, rfl⟩
        exact hσ_max σ (Finset.mem_univ σ)
      · exact le_csSup hfin.bddAbove ⟨σ_max, rfl⟩
    have hle_max : ∀ σ, H σ ≤ maxEnergy H := by
      intro σ; rw [hE_eq]; exact hσ_max σ (Finset.mem_univ σ)
    have hZ_lo : Real.exp (β * maxEnergy H) ≤ ∑ σ : Fin N → Fin q, Real.exp (β * H σ) := by
      rw [hE_eq]
      exact Finset.single_le_sum (f := fun σ => Real.exp (β * H σ))
        (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ σ_max)
    have hZ_hi : ∑ σ : Fin N → Fin q, Real.exp (β * H σ) ≤
        ((q : ℝ) ^ N) * Real.exp (β * maxEnergy H) := by
      calc ∑ σ : Fin N → Fin q, Real.exp (β * H σ)
          ≤ ∑ _σ : Fin N → Fin q, Real.exp (β * maxEnergy H) :=
            Finset.sum_le_sum (fun σ _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle_max σ) hβ.le))
        _ = (Fintype.card (Fin N → Fin q) : ℝ) * Real.exp (β * maxEnergy H) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((q : ℝ) ^ N) * Real.exp (β * maxEnergy H) := by
            simp [Fintype.card_fin]
    have hZ_pos : 0 < ∑ σ : Fin N → Fin q, Real.exp (β * H σ) :=
      lt_of_lt_of_le (Real.exp_pos _) hZ_lo
    refine ⟨?_, ?_, shannonEntropy_gibbs_nonneg H β, hasDerivAt_zeroTempFreeEnergy H hN hq hβ⟩
    · have hlog := Real.log_le_log (Real.exp_pos _) hZ_lo
      rw [Real.log_exp] at hlog
      unfold zeroTempFreeEnergy
      rw [← div_eq_inv_mul, div_le_div_iff₀ hNpos hβN]
      nlinarith
    · have hlog := Real.log_le_log hZ_pos hZ_hi
      rw [Real.log_mul (pow_pos hqpos N).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
      unfold zeroTempFreeEnergy
      rw [← div_eq_inv_mul, div_le_iff₀ hβN]
      have hrew : (maxEnergy H / (N : ℝ) + Real.log (q : ℝ) / β) * (β * (N : ℝ)) =
          β * maxEnergy H + (N : ℝ) * Real.log (q : ℝ) := by
        field_simp [hNpos.ne', hβ.ne']
      linarith
  · intro N q H hN hq
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    apply antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
    · intro β hβ
      exact (hasDerivAt_zeroTempFreeEnergy H hN hq hβ).continuousAt.continuousWithinAt
    · intro β hβ
      exact (hasDerivAt_zeroTempFreeEnergy H hN hq (interior_subset hβ)).differentiableAt.differentiableWithinAt
    · intro β hβ
      have hβpos : 0 < β := interior_subset hβ
      rw [(hasDerivAt_zeroTempFreeEnergy H hN hq hβpos).deriv]
      have hent := shannonEntropy_gibbs_nonneg H β
      have hden : 0 < β ^ 2 * (N : ℝ) := mul_pos (sq_pos_of_pos hβpos) hNpos
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hent) hden.le
  · intro N p G hp
    have hfin : (Set.range (penalizedISHamiltonian G)).Finite := Set.finite_range _
    have hne : (Set.range (penalizedISHamiltonian G)).Nonempty := Set.range_nonempty _
    apply le_antisymm
    · refine csSup_le hne ?_
      rintro y ⟨σ, rfl⟩
      exact penalizedISHamiltonian_le_indep G hp _ σ rfl
    · set F : Finset (Finset (Fin N)) :=
        Finset.univ.filter (fun S : Finset (Fin N) => ∀ e ∈ G.edges, ¬ e ⊆ S)
      have hEmpty_mem : (∅ : Finset (Fin N)) ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        intro e he hsub
        have := G.card_eq e he
        have hempty : e = ∅ := Finset.subset_empty.mp hsub
        rw [hempty, Finset.card_empty] at this
        omega
      have hF_ne : F.Nonempty := ⟨∅, hEmpty_mem⟩
      obtain ⟨S_max, hS_mem, hS_ge⟩ := Finset.exists_max_image F Finset.card hF_ne
      have hcard_eq : indepNumber G = S_max.card := by
        apply le_antisymm
        · rw [indepNumber, Finset.fold_max_le]
          exact ⟨Nat.zero_le _, fun S hS => hS_ge S hS⟩
        · have h : indepNumber G ≤ indepNumber G := le_rfl
          rw [indepNumber, Finset.fold_max_le] at h
          exact h.2 S_max hS_mem
      have hS_ind : ∀ e ∈ G.edges, ¬ e ⊆ S_max := (Finset.mem_filter.mp hS_mem).2
      let σ_max : Fin N → Bool := fun i => decide (i ∈ S_max)
      have hval : penalizedISHamiltonian G σ_max = (S_max.card : ℝ) := by
        unfold penalizedISHamiltonian
        have h1 : (∑ i : Fin N, if σ_max i then (1 : ℝ) else 0) = (S_max.card : ℝ) := by
          simp [σ_max]
        have h2 : (∑ e ∈ G.edges, if ∀ i ∈ e, σ_max i = true then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun e he => ?_)
          have hnf : ¬ ∀ i ∈ e, σ_max i = true := by
            intro hfull
            apply hS_ind e he
            intro i hi
            simpa [σ_max] using hfull i hi
          simp [hnf]
        rw [h1, h2]; ring
      rw [hcard_eq, ← hval]
      exact le_csSup hfin.bddAbove ⟨σ_max, rfl⟩
  · intro p β hβ
    have hexp_lt : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-2 * β) := Real.exp_pos _
    have hc_pos : 0 < 1 - Real.exp (-2 * β) := by linarith
    have hc_lt1 : 1 - Real.exp (-2 * β) < 1 := by linarith
    have hf_01 : ∀ s : Fin 2, (1 + isingSign s) / 2 = 0 ∨ (1 + isingSign s) / 2 = 1 := by
      intro s; fin_cases s <;> simp [isingSign]
    have hprod_01 : ∀ s : Fin p → Fin 2,
        (∏ ℓ : Fin p, (1 + isingSign (s ℓ)) / 2) = 0 ∨
        (∏ ℓ : Fin p, (1 + isingSign (s ℓ)) / 2) = 1 := by
      intro s
      by_cases hall : ∀ ℓ : Fin p, (1 + isingSign (s ℓ)) / 2 = 1
      · right; exact Finset.prod_eq_one (fun ℓ _ => hall ℓ)
      · push Not at hall
        rcases hall with ⟨ℓ, hℓ⟩
        have h0 : (1 + isingSign (s ℓ)) / 2 = 0 := (hf_01 (s ℓ)).resolve_right hℓ
        left; exact Finset.prod_eq_zero (Finset.mem_univ ℓ) h0
    refine ⟨⟨one_pos, ?_, ?_⟩, ?_, ?_⟩
    · intro s
      unfold isingProd
      rcases hprod_01 s with h0 | h1
      · rw [h0, mul_zero, abs_zero]; exact one_pos
      · rw [h1, mul_one, abs_neg, abs_of_pos hc_pos]; exact hc_lt1
    · intro s
      have hpos_arg : 0 < 1 - (1 - Real.exp (-2 * β)) * ∏ ℓ : Fin p, (1 + isingSign (s ℓ)) / 2 := by
        rcases hprod_01 s with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; linarith
      rw [penalizedISTheta, Real.exp_log hpos_arg, isingProd]
      ring
    · intro s; rcases hf_01 s with h0 | h1 <;> linarith
    · intro n; rw [neg_neg]; exact pow_pos hc_pos n
  · intro p β J s
    have hsign : ∀ a : Fin 2, isingSign a = -1 ∨ isingSign a = 1 := by
      intro a; fin_cases a <;> simp [isingSign]
    have hprod : (∏ ℓ : Fin p, isingSign (s ℓ)) = -1 ∨ (∏ ℓ : Fin p, isingSign (s ℓ)) = 1 := by
      have hsq : (∏ ℓ : Fin p, isingSign (s ℓ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one (fun ℓ _ => ?_)
        rcases hsign (s ℓ) with h | h <;> rw [h] <;> norm_num
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hcosh_pos : 0 < Real.cosh (β * J) := Real.cosh_pos _
    constructor
    · rcases hprod with hm | hp
      · rw [hm, mul_neg_one, mul_neg_one, Real.tanh_eq_sinh_div_cosh]
        have : Real.cosh (β * J) * (1 + -(Real.sinh (β * J) / Real.cosh (β * J))) =
            Real.cosh (β * J) - Real.sinh (β * J) := by
          field_simp [hcosh_pos.ne']
          ring
        rw [this, Real.cosh_sub_sinh]
      · rw [hp, mul_one, mul_one, Real.tanh_eq_sinh_div_cosh]
        have : Real.cosh (β * J) * (1 + Real.sinh (β * J) / Real.cosh (β * J)) =
            Real.cosh (β * J) + Real.sinh (β * J) := by
          field_simp [hcosh_pos.ne']
        rw [this, Real.cosh_add_sinh]
    · rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh_pos, div_lt_one hcosh_pos]
      rw [abs_lt]
      have h1 : 0 < Real.cosh (β * J) - Real.sinh (β * J) := by
        rw [Real.cosh_sub_sinh]; exact Real.exp_pos _
      have h2 : 0 < Real.cosh (β * J) + Real.sinh (β * J) := by
        rw [Real.cosh_add_sinh]; exact Real.exp_pos _
      constructor <;> linarith
  · intro p q β s hp _hβ
    let ℓ₀ : Fin p := ⟨0, hp⟩
    by_cases hconst : ∀ i j : Fin p, s i = s j
    · unfold pottsTheta
      rw [ite_eq_left hconst]
      have hsum : (∑ c : Fin q, ∏ ℓ : Fin p, (if s ℓ = c then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single (s ℓ₀)]
        · exact Finset.prod_eq_one (fun ℓ _ => by simp [hconst ℓ ℓ₀])
        · intro c _ hc
          exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [Ne.symm hc])
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]; ring
    · unfold pottsTheta
      rw [ite_eq_right hconst, Real.exp_zero]
      push Not at hconst
      rcases hconst with ⟨i, j, hij⟩
      have hsum : (∑ c : Fin q, ∏ ℓ : Fin p, (if s ℓ = c then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun c _ => ?_)
        by_cases hic : s i = c
        · have hjc : s j ≠ c := by rw [← hic]; exact Ne.symm hij
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjc])
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hic])
      rw [hsum]; ring
  · intro A x₁ x₂ hA hx1 _ _ _
    dsimp only
    have h1 : 0 ≤ 1 - Real.exp (-A) := by
      have : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h2 : 1 - Real.exp (-A) ≤ 1 := by linarith [Real.exp_pos (-A)]
    constructor
    · have hsq : Real.sqrt (1 - Real.exp (-A)) * Real.sqrt (1 - Real.exp (-A)) =
          1 - Real.exp (-A) := Real.mul_self_sqrt h1
      calc 1 - (1 - Real.exp (-A)) * x₁ * x₂
          = 1 - (Real.sqrt (1 - Real.exp (-A)) * Real.sqrt (1 - Real.exp (-A))) * x₁ * x₂ := by rw [hsq]
        _ = 1 - (Real.sqrt (1 - Real.exp (-A)) * x₁) * (Real.sqrt (1 - Real.exp (-A)) * x₂) := by ring
    · have hr_le : Real.sqrt (1 - Real.exp (-A)) ≤ 1 :=
        Real.sqrt_le_one.mpr h2
      nlinarith

end RegularMezardParisi
