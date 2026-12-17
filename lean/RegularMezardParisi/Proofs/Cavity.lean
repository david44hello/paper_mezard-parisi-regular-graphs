-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegularMezardParisi.Defs.Core
public import RegularMezardParisi.Proofs.Placement
import Mathlib.Logic.Equiv.Fintype

/-! # Conditioning on distinct retained hyperedges for the new half-edges -/

open Equiv Finset
open scoped BigOperators

namespace RegularMezardParisi

variable {N p d E m : ℕ}

private def label (e : Fin (E * p + m) ≃ Fin (N + p) × Fin d)
    (a : Fin p × Fin d) : Fin (E * p + m) := e.symm (Fin.natAdd N a.1, a.2)

private theorem label_injective (e : Fin (E * p + m) ≃ Fin (N + p) × Fin d) :
    Function.Injective (label e) := by
  intro a b h
  have he := e.symm.injective h
  exact Prod.ext ((Fin.natAdd_inj N).mp (congrArg Prod.fst he)) (congrArg (@Prod.snd (Fin (N + p)) (Fin d)) he)

/-- Occupy slot zero of a separate retained edge for each new half-edge.
Any enumeration of all half-edges can be permuted to realize this placement. -/
public theorem cavity_possible (hp : 0 < p) (hE : p * d ≤ E)
    (e : Fin (E * p + m) ≃ Fin (N + p) × Fin d) :
    ∃ π : Perm (Fin (E * p + m)), IsCavityGoodEvent (π.trans e) := by
  have hlt (a : Fin p × Fin d) : (finProdFinEquiv a).val * p < E * p :=
    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (finProdFinEquiv a).isLt hE) hp
  let slot : Fin p × Fin d → Fin (E * p + m) :=
    fun a => ⟨(finProdFinEquiv a).val * p, lt_of_lt_of_le (hlt a) (Nat.le_add_right _ _)⟩
  have div (a : Fin p × Fin d) : (slot a).val / p = (finProdFinEquiv a).val :=
    Nat.mul_div_cancel _ hp
  have hinj : Function.Injective slot := by
    intro a b h
    apply finProdFinEquiv.injective
    apply Fin.ext
    rw [← div a, ← div b, h]
  obtain ⟨π, hπ⟩ := Perm.exists_extending_pair slot (label e) hinj (label_injective e)
  have place (a : Fin p) (b : Fin d) :
      (π.trans e).symm (Fin.natAdd N a, b) = slot (a, b) :=
    π.symm_apply_eq.mpr (hπ (a, b)).symm
  refine ⟨π, ?_⟩
  unfold IsCavityGoodEvent
  constructor
  · intro a b
    rw [place]
    exact hlt (a, b)
  · intro a a' b b' hne
    rw [place, place, div, div]
    exact fun he => hne (finProdFinEquiv.injective (Fin.ext he))

/-- The finite maximal-placement estimate for the exact cavity event.
`e` enumerates the half-edges and `π` permutes their slots uniformly.
`K` bounds the change for at most `2pd` slot edits including at most `pd`
cavity edits. The estimate pays this cost only on the rejected mass. -/
public theorem cavity_conditioning (hp : 0 < p) (hE : p * d ≤ E)
    (e : Fin (E * p + m) ≃ Fin (N + p) × Fin d)
    (good : Finset (Perm (Fin (E * p + m))))
    (event : ∀ π, π ∈ good ↔ IsCavityGoodEvent (π.trans e))
    (f : Perm (Fin (E * p + m)) → ℝ) (K : ℝ)
    (cost : ∀ π σ : Perm (Fin (E * p + m)), π ∉ good → σ ∈ good →
      (univ.filter fun i => π i ≠ σ i).card ≤ 2 * (p * d) →
      ((univ.filter fun i : Fin (E * p + m) => E * p ≤ i.val).filter
        fun i => π i ≠ σ i).card ≤ p * d → |f π - f σ| ≤ K) :
    |(𝔼 π, f π) - good.expect f| ≤
      ((goodᶜ.card : ℝ) / Fintype.card (Perm (Fin (E * p + m)))) * K := by
  let fresh := univ.image (label e)
  let cavity := univ.filter fun i : Fin (E * p + m) => E * p ≤ i.val
  have size : fresh.card ≤ p * d := by
    simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using
      (card_image_le (s := univ) (f := label e))
  have mem (a : Fin p) (b : Fin d) : e.symm (Fin.natAdd N a, b) ∈ fresh :=
    mem_image.mpr ⟨(a, b), mem_univ _, rfl⟩
  obtain ⟨τ, hτ⟩ := cavity_possible hp hE e
  refine PlacementCoupling.conditioning_bound fresh cavity good
    ⟨τ, (event τ).mpr hτ⟩ ?_ ?_ f K ?_
  · intro g hg σ hs
    have hs' := (event σ).mp hs
    unfold IsCavityGoodEvent at hs'
    obtain ⟨avoid, distinct⟩ := hs'
    have unchanged (a : Fin p) (b : Fin d) :
        ((g * σ).trans e).symm (Fin.natAdd N a, b) =
          (σ.trans e).symm (Fin.natAdd N a, b) := by
      change σ.symm (g.symm (e.symm _)) = σ.symm (e.symm _)
      rw [g.symm_apply_eq.mpr (hg _ (mem a b)).symm]
    apply (event _).mpr
    unfold IsCavityGoodEvent
    constructor
    · intro a b
      rw [unchanged]
      exact avoid a b
    · intro a a' b b' hne
      rw [unchanged, unchanged]
      exact distinct a a' b b' hne
  · intro σ hs i hi hmem
    obtain ⟨a, _, ha⟩ := mem_image.mp hmem
    have hs' := (event σ).mp hs
    unfold IsCavityGoodEvent at hs'
    have lt := hs'.1 a.1 a.2
    change (σ.symm (label e a)).val < E * p at lt
    rw [ha, σ.symm_apply_apply] at lt
    exact (Nat.not_lt_of_ge (mem_filter.mp hi).2) lt
  · intro π σ hp' hs h₁ h₂
    exact cost π σ hp' hs (h₁.trans (Nat.mul_le_mul_left 2 size)) (h₂.trans size)

end RegularMezardParisi

