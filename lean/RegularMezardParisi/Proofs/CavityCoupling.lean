-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace RegularMezardParisi

open Equiv

/- A uniform bijection places any fixed list of distinct labels uniformly
among the slot injections. The fibre over each injection has the same size. -/
private def positions {I S H : Type*} (l : I ↪ H) (π : S ≃ H) : I ↪ S :=
  l.trans π.symm.toEmbedding

private theorem uniform_count {I S H : Type*}
    [Fintype I] [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq I] [DecidableEq H]
    (l : I ↪ H) (e : S ≃ H) (V : Finset (I ↪ S)) :
    (univ.filter (fun π : S ≃ H => positions l π ∈ V)).card =
      V.card * (Fintype.card S - Fintype.card I).factorial := by
  let fibre (u : I ↪ S) := univ.filter fun π : S ≃ H => positions l π = u
  let u := positions l e
  have same (v : I ↪ S) : (fibre v).card = (fibre u).card := by
    obtain ⟨g, hg⟩ := Perm.exists_extending_pair v u v.injective u.injective
    refine card_nbij' (fun π => g.symm.trans π) (fun π => g.trans π) ?_ ?_ ?_ ?_
    · intro π hp
      have h := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, Function.Embedding.ext fun i => ?_⟩
      change g (positions l π i) = u i
      rw [h, hg]
    · intro π hp
      have h := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_univ _, Function.Embedding.ext fun i => ?_⟩
      change g.symm (positions l π i) = v i
      rw [h, ← hg, g.symm_apply_apply]
    · intro π _
      ext i
      simp
    · intro π _
      ext i
      simp
  have mult (W : Finset (I ↪ S)) :
      (univ.filter (fun π : S ≃ H => positions l π ∈ W)).card = W.card * (fibre u).card := by
    rw [← sum_card_fiberwise_eq_card_filter univ W (positions l)]
    change (∑ v ∈ W, (fibre v).card) = _
    rw [sum_congr rfl (fun v (_ : v ∈ W) => same v)]
    rw [sum_const, smul_eq_mul]
  have hsize := mult univ
  simp only [mem_univ, filter_true, card_univ, Fintype.card_equiv e,
    Fintype.card_embedding_eq] at hsize
  have hle := Fintype.card_le_of_injective u u.injective
  have hc : (fibre u).card = (Fintype.card S - Fintype.card I).factorial := by
    apply Nat.mul_left_cancel (Nat.descFactorial_pos.mpr hle)
    rw [← hsize, Nat.mul_comm, Nat.factorial_mul_descFactorial hle]
  rw [mult, hc]

variable {N p d E m : ℕ}

private def newLabels (N p d : ℕ) : (Fin p × Fin d) ↪ (Fin (N+p) × Fin d) :=
  ⟨fun a => (Fin.natAdd N a.1, a.2), fun _ _ h =>
    Prod.ext ((Fin.natAdd_inj N).mp (congrArg Prod.fst h))
      (congrArg (@Prod.snd (Fin (N+p)) (Fin d)) h)⟩

private def encodeSlot (m : ℕ) (a : Fin E) (b : Fin p) : Fin (E * p + m) :=
  ⟨b.val + a.val * p, by
    have h := Nat.mul_le_mul_right p a.isLt
    rw [Nat.succ_mul] at h
    omega⟩

private theorem slot_div (hp : 0 < p) (a : Fin E) (b : Fin p) :
    (encodeSlot m a b).val / p = a.val := by
  change (b.val + a.val * p) / p = _
  rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add]

private def place {I : Type} (m : ℕ) (hp : 0 < p)
    (v : (I ↪ Fin E) × (I → Fin p)) : I ↪ Fin (E * p + m) :=
  ⟨fun i => encodeSlot m (v.1 i) (v.2 i), by
    intro i j h
    change encodeSlot m (v.1 i) (v.2 i) = encodeSlot m (v.1 j) (v.2 j) at h
    apply v.1.injective
    apply Fin.ext
    rw [← slot_div (m := m) hp _ (v.2 i), ← slot_div (m := m) hp (v.1 j) (v.2 j), h]⟩

private theorem place_injective {I : Type} (hp : 0 < p) :
    Function.Injective (place (E := E) (I := I) m hp) := by
  intro v u h
  have eq (i : I) : encodeSlot m (v.1 i) (v.2 i) = encodeSlot m (u.1 i) (u.2 i) :=
    DFunLike.congr_fun h i
  have he : v.1 = u.1 := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    rw [← slot_div (m := m) hp _ (v.2 i), eq, slot_div hp]
  refine Prod.ext he (funext fun i => Fin.ext ?_)
  have hx := congrArg Fin.val (eq i)
  simp only [encodeSlot, he] at hx
  exact Nat.add_right_cancel hx

private theorem good_iff (hp : 0 < p) (π : Fin (E*p+m) ≃ Fin (N+p) × Fin d) :
    IsCavityGoodEvent π ↔ positions (newLabels N p d) π ∈
      univ.image (place (I := Fin p × Fin d) (E := E) m hp) := by
  let Q := positions (newLabels N p d) π
  unfold IsCavityGoodEvent
  constructor
  · rintro ⟨ha, hd⟩
    let edge (i : Fin p × Fin d) : Fin E :=
      ⟨(Q i).val / p, (Nat.div_lt_iff_lt_mul hp).mpr (ha i.1 i.2)⟩
    have hi : Function.Injective edge := by
      rintro ⟨a,b⟩ ⟨c,d'⟩ he
      by_contra hne
      exact hd a c b d' hne (congrArg Fin.val he)
    let slot (i : Fin p × Fin d) : Fin p := ⟨(Q i).val % p, Nat.mod_lt _ hp⟩
    refine mem_image.mpr ⟨(⟨edge, hi⟩, slot), mem_univ _, Function.Embedding.ext fun i => ?_⟩
    apply Fin.ext
    change (Q i).val % p + (Q i).val / p * p = (Q i).val
    rw [Nat.mul_comm ((Q i).val / p) p, Nat.mod_add_div]
  · intro h
    obtain ⟨v, _, hv⟩ := mem_image.mp h
    have he (i : Fin p × Fin d) : (Q i).val / p = (v.1 i).val := by
      change (positions (newLabels N p d) π i).val / p = _
      rw [← hv]
      exact slot_div hp _ _
    constructor
    · intro a b
      apply (Nat.div_lt_iff_lt_mul hp).mp
      exact (he (a,b)).trans_lt (v.1 (a,b)).isLt
    · intro a c b d' hne heq
      exact hne (v.1.injective (Fin.ext ((he (a,b)).symm.trans (heq.trans (he (c,d'))))))

private theorem cavity_count (hp : 0 < p) (hn : E*p+m = d*(N+p))
    [DecidablePred (IsCavityGoodEvent (N:=N) (p:=p) (d:=d) (E_ret:=E) (m':=m))] :
    (univ.filter (fun π : Fin (E*p+m) ≃ Fin (N+p) × Fin d => IsCavityGoodEvent π)).card =
      E.descFactorial (p*d) * p^(p*d) * (d*N).factorial := by
  let e : Fin (E*p+m) ≃ Fin (N+p) × Fin d :=
    Fintype.equivOfCardEq (by simp [hn, Nat.mul_comm d (N+p)])
  rw [filter_congr (fun π _ => good_iff hp π), uniform_count _ e,
    card_image_of_injective _ (place_injective hp)]
  have ht : E*p+m - p*d = d*N := by
    rw [hn, Nat.mul_add, Nat.mul_comm d p, Nat.add_sub_cancel]
  simp only [card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_fin, ht]

/- At exposure j, a further placement can fail in m cavity slots or
j*(p-1) slots of edges occupied earlier. The two auxiliary inequalities
account for sampling without replacement. -/
private theorem rejection_step {T m p : ℝ} (hT : 1 < T) (hp : 2 ≤ p) (hm : 0 ≤ m) (hm' : m = 0 ∨ 1 ≤ m)
    (F : ℕ → ℝ) (hzero : F 0 = 1) (k : ℕ)
    (rec : ∀ j : ℕ, j < k → 0 < T - j ∧ 0 ≤ T - m - j*p ∧
      F (j+1) * (T-j) = F j * (T-m-j*p)) :
    0 ≤ F k ∧ F k ≤ 1 ∧ F k * m * T ≤ m * (T-k) ∧ F k * (T-1) ≤ T-k ∧
      1 - F k ≤ k*m/T + k*((k:ℝ)-1)*(p-1)/(2*(T-1)) := by
  induction k with
  | zero => simp [hzero]
  | succ j ih =>
    obtain ⟨hx, hy, heq⟩ := rec j (Nat.lt_succ_self _)
    obtain ⟨hn, ho, ha, hb, hc⟩ := ih fun i hi => rec i (Nat.lt_succ_of_lt hi)
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    have h₁ : 0 < T - 1 := by linarith
    have ht : 0 < T := by linarith
    have hjp := mul_nonneg hj (show 0 ≤ p-1 by linarith)
    have fn : 0 ≤ F (j+1) := by
      apply nonneg_of_mul_nonneg_left _ hx
      rw [heq]
      exact mul_nonneg hn hy
    have dec : F (j+1) ≤ F j := by
      apply le_of_mul_le_mul_right _ hx
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) hn
    have fo := dec.trans ho
    refine ⟨fn, fo, ?_, ?_, ?_⟩
    · rw [Nat.cast_succ]
      rcases hm' with hz | hz
      · simp [hz]
      apply le_of_mul_le_mul_right _ hx
      calc
        _ = F j * m * T * (T-m-j*p) := by
          linear_combination m*T*heq
        _ ≤ m * (T-j) * (T-m-j*p) := mul_le_mul_of_nonneg_right ha hy
        _ ≤ _ := by
          rw [mul_right_comm m (T-j)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm) hx.le
    · rw [Nat.cast_succ]
      by_cases hz : j = 0
      · rw [hz, Nat.cast_zero, zero_add]
        simpa [hz] using mul_le_mul_of_nonneg_right fo h₁.le
      have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have hdrop : T - m - j*p ≤ T - (j + 1) := by
        nlinarith only [hm, hj1, hp]
      apply le_of_mul_le_mul_right _ hx
      calc
        _ = F j * (T-1) * (T-m-j*p) := by linear_combination (T-1)*heq
        _ ≤ (T-j) * (T-m-j*p) := mul_le_mul_of_nonneg_right hb hy
        _ ≤ _ := by rw [mul_comm (T - ((j:ℝ)+1))]; exact mul_le_mul_of_nonneg_left hdrop hx.le
    · have loss : F j - F (j+1) ≤ m / T + j*(p-1)/(T-1) := by
        apply le_of_mul_le_mul_right _ hx
        rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
        have hma := (le_div_iff₀ ht).mpr ha
        have hjb : F j * (j*(p-1)) ≤ j*(p-1)*(T-j)/(T-1) := by
          apply (le_div_iff₀ h₁).mpr
          rw [mul_right_comm, mul_comm (F j * (T-1))]
          exact mul_le_mul_of_nonneg_left hb hjp
        linarith only [heq, hma, hjb]
      rw [Nat.cast_succ]
      calc
        _ = (1 - F j) + (F j - F (j+1)) := by ring
        _ ≤ _ := add_le_add hc loss
        _ = _ := by field_simp; ring

private theorem rejection {T : ℕ} (hp : 2 ≤ p) (hT : 1 < T) (ht : T = E*p + m)
    (k : ℕ) (hk : k ≤ E) :
    1 - ((E.descFactorial k : ℝ) * (p:ℝ)^k) / T.descFactorial k ≤
      (k:ℝ)*m/T + k*((k:ℝ)-1)*(p-1:ℝ)/(2*((T:ℝ)-1)) := by
  have hle : E ≤ T := by
    rw [ht]
    exact (Nat.le_mul_of_pos_right E (by omega : 0 < p)).trans (Nat.le_add_right _ _)
  let F (j : ℕ) := ((E.descFactorial j : ℝ) * (p:ℝ)^j) / T.descFactorial j
  have step (j : ℕ) (hj : j < k) :
      0 < (T:ℝ) - j ∧ 0 ≤ (T:ℝ) - m - j*p ∧
      F (j+1) * ((T:ℝ)-j) = F j * ((T:ℝ)-m-j*p) := by
    have hje := hj.trans_le hk
    have hjt := hje.trans_le hle
    have hjt' : (j:ℝ) < T := by exact_mod_cast hjt
    have hden : (T:ℝ)-j ≠ 0 := (sub_pos.mpr hjt').ne'
    have hr : (T:ℝ)-m-j*p = ((E:ℝ)-j)*p := by rw [ht]; push_cast; ring
    rw [hr]
    refine ⟨sub_pos.mpr hjt', mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hje.le))
      (Nat.cast_nonneg _), ?_⟩
    unfold F
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hje.le, Nat.cast_sub hjt.le, pow_succ]
    have hden' : (T.descFactorial j : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hjt.le)).ne'
    field_simp
  have h := rejection_step (T := T) (p := p) (m := m) (by exact_mod_cast hT)
    (by exact_mod_cast hp) (Nat.cast_nonneg _) (by
      rcases Nat.eq_zero_or_pos m with hz | hz
      · exact Or.inl (by simp [hz])
      · exact Or.inr (by exact_mod_cast hz)) F (by simp [F]) k step
  exact h.2.2.2.2

theorem lem_3_1_cavity_operation2_and_maximal_coupling_proved :
    (∀ (N p d E_ret m' : ℕ),
      2 ≤ p → 2 ≤ d →
      E_ret * p + m' = d * (N + p) →
      m' + p * d * (p - 1) ≤ d * N →
      letI := Classical.decPred (fun πExt : Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d =>
        IsCavityGoodEvent πExt)
      let total : ℕ := Fintype.card (Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d)
      let good : ℕ := (Finset.univ.filter (fun πExt : Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d =>
        IsCavityGoodEvent πExt)).card
      good = Nat.descFactorial E_ret (p * d) * p ^ (p * d) * Nat.factorial (d * N) ∧
      0 < good ∧
      ((total - good : ℕ) : ℝ) / (total : ℝ) ≤
        (p : ℝ) * (m' : ℝ) / ((N : ℝ) + (p : ℝ)) +
        ((p * d : ℝ) * ((p * d : ℝ) - 1) * ((p : ℝ) - 1)) /
          (2 * ((d * (N + p) : ℝ) - 1))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (p d m' : ℕ) (B Λ : ℝ) (X X₀ : Ω → ℝ) (E_diff : Set Ω)
      (M : Fin m' → Ω → ℝ) (K_diff : Ω → Finset (Fin m')),
      1 ≤ m' → 0 ≤ B → 0 ≤ Λ →
      MeasurableSet E_diff →
      (∀ k, MeasurableSet {ω | k ∈ K_diff ω}) →
      Integrable X μ → Integrable X₀ μ →
      (∀ k, Integrable (fun ω => if k ∈ K_diff ω then M k ω else 0) μ) →
      (∀ ω, ω ∉ E_diff → X ω = X₀ ω) →
      (∀ ω, ω ∈ E_diff →
        |X ω - X₀ ω| ≤ 4 * (p : ℝ) * (d : ℝ) * B +
          Real.log 3 * ∑ k ∈ K_diff ω, M k ω) →
      (∀ ω, (K_diff ω).card ≤ p * d) →
      (∀ k, ∫ ω in E_diff, (if k ∈ K_diff ω then M k ω else 0) ∂μ =
        (μ (E_diff ∩ {ω | k ∈ K_diff ω})).toReal * (Λ / (m' : ℝ))) →
      |∫ ω, X ω ∂μ - ∫ ω, X₀ ω ∂μ| ≤
        (4 * (p : ℝ) * (d : ℝ) * B + Real.log 3 * ((p : ℝ) * (d : ℝ) * Λ / (m' : ℝ))) *
          (μ E_diff).toReal) := by
  constructor
  · intro N p d E m hp hd hn hroom
    classical
    dsimp only
    have hp' : 0 < p := by omega
    have he : p*d ≤ E := by
      apply Nat.le_of_mul_le_mul_right _ hp'
      have hs : p*d*(p-1) + p*d = p*d*p := by
        rw [← Nat.mul_succ, show (p-1).succ = p by omega]
      rw [Nat.mul_add, Nat.mul_comm d p] at hn
      omega
    have hcard : Fintype.card (Fin (E*p+m) ≃ Fin (N+p) × Fin d) =
        (E*p+m).factorial := by
      let e : Fin (E*p+m) ≃ Fin (N+p) × Fin d :=
        Fintype.equivOfCardEq (by simp [hn, Nat.mul_comm d (N+p)])
      rw [Fintype.card_equiv e, Fintype.card_fin]
    have count := cavity_count hp' hn
    refine ⟨count, ?_, ?_⟩
    · rw [count]
      exact Nat.mul_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr he) (pow_pos hp' _))
        (Nat.factorial_pos _)
    have hs := card_filter_le (univ : Finset (Fin (E*p+m) ≃ Fin (N+p) × Fin d))
      IsCavityGoodEvent
    rw [card_univ] at hs
    rw [Nat.cast_sub hs, count, hcard]
    have hT : 1 < E*p+m := by rw [hn]; nlinarith
    have hle : p*d ≤ E*p+m := he.trans
      ((Nat.le_mul_of_pos_right E hp').trans (Nat.le_add_right _ _))
    have hfac : (d*N).factorial * (E*p+m).descFactorial (p*d) = (E*p+m).factorial := by
      have hh : E*p+m - p*d = d*N := by rw [hn, Nat.mul_add, Nat.mul_comm d p, Nat.add_sub_cancel]
      exact hh ▸ Nat.factorial_mul_descFactorial hle
    calc
      _ = 1 - ((E.descFactorial (p*d) : ℝ) * (p:ℝ)^(p*d)) /
          (E*p+m).descFactorial (p*d) := by
        rw [← hfac]
        push_cast
        have hf : 0 < ((d*N).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hg : 0 < ((E*p+m).descFactorial (p*d) : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hle)
        field_simp
      _ ≤ _ := by
        have hb := rejection hp hT (E := E) (m := m) rfl (p*d) he
        rw [hn] at hb
        rw [hn]
        push_cast at hb
        have hc : (p:ℝ)*d*m / (d*(N+p)) = p*m/((N:ℝ)+p) := by
          have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hp'' : 0 < (p:ℝ) := by exact_mod_cast hp'
          field_simp
        rw [hc] at hb
        exact hb
  · intro Ω _ μ _ p d m B Λ X Y D M K hm hB hΛ hD hK hX hY hM heq hcost hcard hmean
    let S (k : Fin m) := {ω | k ∈ K ω}
    let I (k : Fin m) := (S k).indicator (fun _ : Ω => (1:ℝ))
    have hi (k : Fin m) : Integrable (I k) μ := (integrable_const _).indicator (hK k)
    have hc (ω : Ω) : (∑ k, I k ω) = ((K ω).card : ℝ) := by
      calc
        _ = ∑ k : Fin m, if k ∈ K ω then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro k _
          by_cases h : k ∈ K ω <;> simp [I, S, h]
        _ = _ := by
          rw [sum_boole (fun k => k ∈ K ω)]
          simp
    have hcount : (∑ k, (μ (D ∩ S k)).toReal) ≤ μ.real D * ((p:ℝ)*d) := by
      calc
        _ = ∫ ω in D, ∑ k, I k ω ∂μ := by
          rw [integral_finsetSum _ (fun k _ => (hi k).integrableOn)]
          apply sum_congr rfl
          intro k _
          unfold I
          rw [setIntegral_indicator (hK k), setIntegral_const, smul_eq_mul, mul_one]
          rfl
        _ ≤ ∫ _ in D, ((p:ℝ)*d) ∂μ := by
          apply setIntegral_mono_on (integrable_finsetSum _ (fun k _ => hi k)).integrableOn
            (integrable_const _).integrableOn hD
          intro ω _
          rw [hc]
          exact_mod_cast hcard ω
        _ = _ := by rw [setIntegral_const, smul_eq_mul]
    let Yk (k : Fin m) (ω : Ω) := if k ∈ K ω then M k ω else 0
    have hk : Integrable (fun ω => ∑ k, Yk k ω) μ :=
      integrable_finsetSum _ (fun k _ => hM k)
    let b := 4 * (p:ℝ) * d * B
    rw [← integral_sub hX hY,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun ω hw => sub_eq_zero.mpr (heq ω hw))]
    calc
      _ ≤ ∫ ω in D, |X ω - Y ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω in D, b + Real.log 3 * (∑ k, Yk k ω) ∂μ := by
        apply setIntegral_mono_on (hX.sub hY).abs.integrableOn
          ((integrable_const _).add (hk.const_mul _)).integrableOn hD
        intro ω hw
        simpa [b, Yk, ← sum_filter] using hcost ω hw
      _ = μ.real D * b + Real.log 3 * ((∑ k, (μ (D ∩ S k)).toReal) * (Λ / (m:ℝ))) := by
        rw [integral_add (integrable_const _) (hk.const_mul _).integrableOn,
          setIntegral_const, smul_eq_mul, integral_const_mul,
          integral_finsetSum _ (fun k _ => (hM k).integrableOn), sum_mul]
        simp only [S, hmean]
      _ ≤ μ.real D * b + Real.log 3 * (μ.real D * ((p:ℝ)*d) * (Λ / (m:ℝ))) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcount (by positivity)) (Real.log_nonneg (by norm_num)))
      _ = _ := by unfold b Measure.real; ring

end RegularMezardParisi
