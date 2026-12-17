-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Core Definitions for the Mézard--Parisi Formula on Random Regular Graphs and Hypergraphs

Concrete definitions of spin alphabets, probability simplices, Panchenko--Talagrand Ising and
antiferromagnetic `q`-Potts interactions, structure-preserving regularization, finite configuration
models and partial matchings, cavity reservoirs, Wasserstein-1 degree distance, finite-depth
Mézard--Parisi functionals, zero-temperature extremal observables (Max-Cut, Max-Bisection,
Max-`q`-Cut, maximum independent set, penalized independent-set Hamiltonian), and Concetti's
two-vertex / `d`-edge spin sums and supremum-CDF step approximants.
-/

@[expose] public section

open scoped BigOperators Topology

namespace RegularMezardParisi

/-! ### 1. Spin Alphabet, Probability Simplex, and Interaction Amplitudes -/

/-- The probability simplex `Δ_q` on the finite spin alphabet `Fin q`. -/
def Simplex (q : ℕ) : Set (Fin q → ℝ) :=
  { x | (∀ a : Fin q, 0 ≤ x a) ∧ ∑ a : Fin q, x a = 1 }

/-- Uniform amplitude `B(θ) = max_s |θ(s)|` of an interaction `θ : (Fin p → Fin q) → ℝ`. -/
noncomputable def amp {p q : ℕ} (θ : (Fin p → Fin q) → ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun s => |θ s|)

/-- Uniform norm `|h|_∞ = max_a |h(a)|` of a single-site external field `h : Fin q → ℝ`. -/
noncomputable def fieldNorm {q : ℕ} (h : Fin q → ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun a => |h a|)

/-- Append a final spin value `a` to a `(p - 1)`-tuple of spins without proof obligations. -/
def snocSpin {p q : ℕ} (s : Fin (p - 1) → Fin q) (a : Fin q) : Fin p → Fin q :=
  fun i => if hi : i.1 < p - 1 then s ⟨i.1, hi⟩ else a

/-- Edge Boltzmann average `C_θ(x₁, ..., x_p)`. -/
noncomputable def edgeBoltzmann {p q : ℕ}
    (θ : (Fin p → Fin q) → ℝ) (x : Fin p → Fin q → ℝ) : ℝ :=
  ∑ s : Fin p → Fin q, Real.exp (θ s) * ∏ ℓ : Fin p, x ℓ (s ℓ)

/-- Cavity log-factor `U_θ(x₁, ..., x_{p-1}; a)`. -/
noncomputable def cavityLogFactor {p q : ℕ}
    (θ : (Fin p → Fin q) → ℝ) (x : Fin (p - 1) → Fin q → ℝ) (a : Fin q) : ℝ :=
  Real.log (∑ s : Fin (p - 1) → Fin q,
    Real.exp (θ (snocSpin s a)) * ∏ ℓ : Fin (p - 1), x ℓ (s ℓ))

/-! ### 2. Interaction Classes and Structure-Preserving Regularization -/

/-- The `+1` spin element of `Fin 2`. -/
def spinPlus : Fin 2 := ⟨1, Nat.one_lt_two⟩

/-- The all-`+1` spin tuple `s₀ = (1, ..., 1)` in `Fin p → Fin 2`. -/
def allPlus (p : ℕ) : Fin p → Fin 2 := fun _ => spinPlus

/-- Real sign `±1` of a binary spin in `Fin 2` (`0 ↦ -1`, `1 ↦ +1`). -/
def isingSign (s : Fin 2) : ℝ := if s.1 = 0 then -1 else 1

/-- Real sign `±1` of a `Bool` spin (`false ↦ -1`, `true ↦ +1`). -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Product term `u(s) = b ∏_{ℓ=1}^p f_ℓ(s_ℓ)` in the Panchenko--Talagrand factorization. -/
def isingProd {p : ℕ} (b : ℝ) (f : Fin p → Fin 2 → ℝ) (s : Fin p → Fin 2) : ℝ :=
  b * ∏ ℓ : Fin p, f ℓ (s ℓ)

/-- Pointwise Panchenko--Talagrand Ising factorization. -/
def IsIsingPTPointwise {p : ℕ}
    (θ : (Fin p → Fin 2) → ℝ) (a b : ℝ) (f : Fin p → Fin 2 → ℝ) : Prop :=
  0 < a ∧ (∀ s, |isingProd b f s| < 1) ∧ ∀ s, Real.exp (θ s) = a * (1 + isingProd b f s)

/-- Antiferromagnetic `q`-Potts interaction `θ(s) = -β · 1_{s₁ = ... = s_p}`. -/
def pottsTheta {p q : ℕ} (β : ℝ) (s : Fin p → Fin q) : ℝ :=
  if ∀ i j : Fin p, s i = s j then -β else 0

/-- Penalized independent-set interaction `θ_β(s)` on `Fin 2` spins. -/
noncomputable def penalizedISTheta {p : ℕ} (β : ℝ) (s : Fin p → Fin 2) : ℝ :=
  Real.log (1 - (1 - Real.exp (-2 * β)) * ∏ ℓ : Fin p, (1 + isingSign (s ℓ)) / 2)

/-- Penalized independent-set external field `h_β(s) = β (1 + s)/2`. -/
noncomputable def penalizedISField (β : ℝ) (s : Fin 2) : ℝ :=
  β * ((1 + isingSign s) / 2)

/-- Structure-preserving regularized prefactor `a_{λ, M}` (Lemma 2.1). -/
noncomputable def regFactor {p : ℕ} (lam M : ℝ)
    (θ u : (Fin p → Fin 2) → ℝ) : ℝ :=
  Real.exp (if |θ (allPlus p)| ≤ M then θ (allPlus p) else 0) / (1 + lam * u (allPlus p))

/-- Structure-preserving regularized interaction `θ_{λ, M}` (Lemma 2.1). -/
noncomputable def regTheta {p : ℕ} (lam M : ℝ)
    (θ u : (Fin p → Fin 2) → ℝ) (s : Fin p → Fin 2) : ℝ :=
  (if |θ (allPlus p)| ≤ M then θ (allPlus p) else 0) +
    Real.log ((1 + lam * u s) / (1 + lam * u (allPlus p)))

/-- Truncated external field `h_M(a) = h(a) · 1_{|h|_∞ ≤ M}` (Lemma 2.1). -/
noncomputable def regField {q : ℕ} (M : ℝ) (h : Fin q → ℝ) (a : Fin q) : ℝ :=
  if fieldNorm h ≤ M then h a else 0

/-- Clamping of a real number to `[-K, K]`. -/
def clampReal (K x : ℝ) : ℝ := max (-K) (min K x)

/-- Auxiliary logarithmic comparison map `g_λ(t) = log((1 + λ t) / (1 + t))`. -/
noncomputable def regLogMap (lam t : ℝ) : ℝ := Real.log ((1 + lam * t) / (1 + t))

/-! ### 3. Concrete Configuration Model, Partial Matchings, and Simplicity -/

/-- Labeled half-edges `H_d = ⊔_{i ∈ Fin N} Fin (d i)` for a degree sequence `d`. -/
abbrev HalfEdge {N : ℕ} (d : Fin N → ℕ) : Type := Σ i : Fin N, Fin (d i)

/-- Total degree `D_N = ∑_i d_i`. -/
def totalDeg {N : ℕ} (d : Fin N → ℕ) : ℕ := ∑ i : Fin N, d i

/-- Average degree `d̄_N = D_N / N`. -/
noncomputable def avgDeg {N : ℕ} (d : Fin N → ℕ) : ℝ := (totalDeg d : ℝ) / (N : ℝ)

/-- Admissibility condition `p ∣ D_N`. -/
def AdmissibleDeg {N : ℕ} (p : ℕ) (d : Fin N → ℕ) : Prop := p ∣ totalDeg d

/-- Partial hyperedge-and-site matching `π ∈ M(d, E, S)`. -/
abbrev PartialMatching {N : ℕ} (p : ℕ) (d : Fin N → ℕ) (E S : ℕ) : Type :=
  (Fin (p * E) ⊕ Fin S) ↪ HalfEdge d

/-- Unmatched half-edges `U(π)` of a partial matching `π`. -/
noncomputable def unmatchedHalfEdges {N p E S : ℕ} {d : Fin N → ℕ}
    (π : PartialMatching p d E S) : Finset (HalfEdge d) :=
  letI := Classical.decPred (fun h : HalfEdge d => h ∈ Set.range π)
  Finset.univ.filter (fun h => h ∉ Set.range π)

/-- Negated Hamiltonian `-H_N(σ)` for a configuration bijection `π : Fin (M * p) ≃ HalfEdge d`. -/
def configNegHam {N M p q : ℕ} {d : Fin N → ℕ}
    (π : Fin (M * p) ≃ HalfEdge d)
    (θ : Fin M → (Fin p → Fin q) → ℝ)
    (h : Fin N → Fin q → ℝ) (σ : Fin N → Fin q) : ℝ :=
  (∑ j : Fin M, θ j (fun ℓ : Fin p => σ (π (finProdFinEquiv (j, ℓ))).1)) +
    ∑ i : Fin N, h i (σ i)

/-- Partition function `Z_N(π)` of a configuration `π`. -/
noncomputable def configPartitionFn {N M p q : ℕ} {d : Fin N → ℕ}
    (π : Fin (M * p) ≃ HalfEdge d)
    (θ : Fin M → (Fin p → Fin q) → ℝ)
    (h : Fin N → Fin q → ℝ) : ℝ :=
  ∑ σ : Fin N → Fin q, Real.exp (configNegHam π θ h σ)

/-- Host-vertex set of hyperedge `j` in configuration `π`. -/
def configEdgeVerts {N M p : ℕ} {d : Fin N → ℕ}
    (π : Fin (M * p) ≃ HalfEdge d) (j : Fin M) : Finset (Fin N) :=
  Finset.univ.image (fun ℓ : Fin p => (π (finProdFinEquiv (j, ℓ))).1)

/-- Simplicity event `S_N` for a configuration bijection `π`. -/
def IsSimpleConfig {N M p : ℕ} {d : Fin N → ℕ}
    (π : Fin (M * p) ≃ HalfEdge d) : Prop :=
  (∀ j : Fin M, Function.Injective (fun ℓ : Fin p => (π (finProdFinEquiv (j, ℓ))).1)) ∧
  (∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → configEdgeVerts π j₁ ≠ configEdgeVerts π j₂)

/-- Uniform average of `log Z_N(π)` over all configuration bijections `π : Fin (M * p) ≃ HalfEdge d`. -/
noncomputable def cmAvgLogZ {N M p q : ℕ} {d : Fin N → ℕ}
    (θ : Fin M → (Fin p → Fin q) → ℝ)
    (h : Fin N → Fin q → ℝ) : ℝ :=
  ((Fintype.card (Fin (M * p) ≃ HalfEdge d) : ℝ))⁻¹ *
    ∑ π : Fin (M * p) ≃ HalfEdge d, Real.log (configPartitionFn π θ h)

/-- Simplicity probability `ℙ(S_N)` in `CM(N, d; p)`. -/
noncomputable def simpleProb {N M p : ℕ} (d : Fin N → ℕ) : ℝ :=
  letI := Classical.decPred (fun π : Fin (M * p) ≃ HalfEdge d => IsSimpleConfig π)
  ((Finset.univ.filter (fun π : Fin (M * p) ≃ HalfEdge d => IsSimpleConfig π)).card : ℝ) /
    (Fintype.card (Fin (M * p) ≃ HalfEdge d) : ℝ)

/-! ### 4. Macroscopic Cavity Reservoir, Perturbations, and Polarization -/

/-- Cavity event `E₀` on `Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d`: none of the `p * d`
new half-edges of vertices `N, ..., N + p - 1` lands in the `m'` cavity slots and no two
land in the same retained `p`-hyperedge. -/
def IsCavityGoodEvent {N p d E_ret m' : ℕ}
    (πExt : Fin (E_ret * p + m') ≃ Fin (N + p) × Fin d) : Prop :=
  (∀ a : Fin p, ∀ ℓ' : Fin d, (πExt.symm (Fin.natAdd N a, ℓ')).1 < E_ret * p) ∧
  (∀ a₁ a₂ : Fin p, ∀ ℓ₁ ℓ₂ : Fin d, (a₁, ℓ₁) ≠ (a₂, ℓ₂) →
    (πExt.symm (Fin.natAdd N a₁, ℓ₁)).1 / p ≠ (πExt.symm (Fin.natAdd N a₂, ℓ₂)).1 / p)

/-- Cavity perturbation weight `ψ(τ) = 1 + t g(τ) + u g₀ F₀(τ)`. -/
def pertPsi {q : ℕ} (t u : ℝ) (g : Fin q → ℝ) (g₀ : ℝ) (F₀ : Fin q → ℝ) (τ : Fin q) : ℝ :=
  1 + t * g τ + u * g₀ * F₀ τ

/-- Finite-alphabet rational polarization weight `g_c^{(ε)} = k⁻¹ ∑_{ℓ : c_ℓ = c} ε_ℓ w_ℓ`. -/
noncomputable def polWeight {k q : ℕ} (c : Fin k → Fin q) (ε w : Fin k → ℝ) (a : Fin q) : ℝ :=
  (k : ℝ)⁻¹ * ∑ ℓ : Fin k, if c ℓ = a then ε ℓ * w ℓ else 0

/-- Tail average `(n - t)⁻¹ ∑_{t' ≥ t} w(t')` in the permutation Doob-martingale bound. -/
noncomputable def tailAvg {n : ℕ} (w : Fin n → ℝ) (t : Fin n) : ℝ :=
  ((n - t.1 : ℕ) : ℝ)⁻¹ * ∑ t' : Fin n, if t.1 ≤ t'.1 then w t' else 0

/-! ### 5. Degree Distributions, Wasserstein-1 Distance, and Mézard--Parisi Functional -/

/-- A probability mass function `ν : ℕ → ℝ` on `ℤ_{≥ 0}`. -/
def IsProbMass (ν : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ ν k) ∧ HasSum ν 1

/-- Mean degree `d̄ = ∑_{k=0}^∞ k ν(k)`. -/
noncomputable def degMean (ν : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * ν k

/-- Probability distribution on `ℤ_{≥ 0}` with finite positive mean. -/
def HasFinitePosMean (ν : ℕ → ℝ) : Prop :=
  IsProbMass ν ∧ Summable (fun k : ℕ => (k : ℝ) * ν k) ∧ 0 < degMean ν

/-- Dirac point mass `δ_d` at degree `d`. -/
def diracMass (d k : ℕ) : ℝ := if k = d then 1 else 0

/-- Empirical degree distribution `ν̂_N` of a degree vector `d : Fin N → ℕ`. -/
noncomputable def empDegLaw {N : ℕ} (d : Fin N → ℕ) (k : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin N => d i = k)).card : ℝ)

/-- Wasserstein-1 distance on probability measures on `ℤ_{≥ 0}` via the CDF `L¹` identity
`W₁(ν₁, ν₂) = ∑_{k=0}^∞ |F_{ν₁}(k) - F_{ν₂}(k)|`. -/
noncomputable def w1Dist (ν₁ ν₂ : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, |∑ j ∈ Finset.range (k + 1), (ν₁ j - ν₂ j)|

/-- Mézard--Parisi trial functional `B_r^{(ν)}(Φ_site, Φ_edge)`. -/
noncomputable def mpFunctional (p : ℕ) (ν : ℕ → ℝ) (Φ_site : ℕ → ℝ) (Φ_edge : ℝ) : ℝ :=
  (∑' k : ℕ, ν k * Φ_site k) - (degMean ν * ((p : ℝ) - 1) / (p : ℝ)) * Φ_edge

/-- Depth-`r` Mézard--Parisi infimum `Φ_r^{(ν)}` over a family of depth-`r` trial pairs
`(Φ_site, Φ_edge)`. -/
noncomputable def mpDepthInf (p : ℕ) (ν : ℕ → ℝ)
    (trials : ℕ → Set ((ℕ → ℝ) × ℝ)) (r : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ t ∈ trials r, v = mpFunctional p ν t.1 t.2 }

/-- Finite-depth Mézard--Parisi infimum `inf_{r ≥ 0} Φ_r^{(ν)}`. -/
noncomputable def mpInfimum (p : ℕ) (ν : ℕ → ℝ)
    (trials : ℕ → Set ((ℕ → ℝ) × ℝ)) : ℝ :=
  ⨅ r : ℕ, mpDepthInf p ν trials r

/-! ### 6. Zero-Temperature Extremal Combinatorics -/

/-- A simple `p`-uniform hypergraph on `Fin N`. -/
structure SimpleHypergraph (N p : ℕ) where
  edges : Finset (Finset (Fin N))
  card_eq : ∀ e ∈ edges, e.card = p

/-- Number of non-monochromatic hyperedges for a `q`-coloring `σ : Fin N → Fin q`. -/
def cutCount {N p q : ℕ} (G : SimpleHypergraph N p) (σ : Fin N → Fin q) : ℝ :=
  ∑ e ∈ G.edges, if ∀ i ∈ e, ∀ j ∈ e, σ i = σ j then (0 : ℝ) else 1

/-- `Max q-Cut(G) = max_{σ ∈ [q]^N} cutCount G σ`. -/
noncomputable def maxQCutVal {N p q : ℕ} (G : SimpleHypergraph N p) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun σ : Fin N → Fin q => cutCount G σ)

/-- `MaxCut(G)` for a simple 2-uniform graph `G`. -/
noncomputable def maxCutVal {N : ℕ} (G : SimpleHypergraph N 2) : ℝ :=
  maxQCutVal (q := 2) G

/-- `MaxBis(G)` for a simple 2-uniform graph `G` (balanced 2-colorings). -/
noncomputable def maxBisectionVal {N : ℕ} (G : SimpleHypergraph N 2) : ℝ :=
  (Finset.univ.filter (fun σ : Fin N → Fin 2 =>
    (Finset.univ.filter (fun i : Fin N => σ i = 0)).card = N / 2)).fold
    max (0 : ℝ) (fun σ => cutCount G σ)

/-- Independent set predicate in a hypergraph `G` (contains no full hyperedge). -/
def IsIndepSet {N p : ℕ} (G : SimpleHypergraph N p) (S : Finset (Fin N)) : Prop :=
  ∀ e ∈ G.edges, ¬ e ⊆ S

/-- Independence number `α(G)` of a simple `p`-uniform hypergraph `G`. -/
def indepNumber {N p : ℕ} (G : SimpleHypergraph N p) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin N) => ∀ e ∈ G.edges, ¬ e ⊆ S)).fold
    max 0 Finset.card

/-- Penalized independent-set Hamiltonian `H_IS(σ) = ∑_i σ_i - 2 ∑_{e ∈ E} ∏_{i ∈ e} σ_i`. -/
def penalizedISHamiltonian {N p : ℕ} (G : SimpleHypergraph N p) (σ : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, if σ i then (1 : ℝ) else 0) -
    2 * ∑ e ∈ G.edges, if ∀ i ∈ e, σ i = true then (1 : ℝ) else 0

/-- Maximum energy `E*(H) = sup_σ H(σ)` of a finite-configuration Hamiltonian. -/
noncomputable def maxEnergy {N q : ℕ} (H : (Fin N → Fin q) → ℝ) : ℝ :=
  sSup (Set.range H)

/-- Scaled zero-temperature free energy `f_G(β) = (β N)⁻¹ log ∑_σ exp(β H(σ))`. -/
noncomputable def zeroTempFreeEnergy {N q : ℕ} (H : (Fin N → Fin q) → ℝ) (β : ℝ) : ℝ :=
  (β * (N : ℝ))⁻¹ * Real.log (∑ σ : Fin N → Fin q, Real.exp (β * H σ))

/-- Finite Gibbs probability weight `μ_β(σ) = exp(β H(σ)) / ∑_τ exp(β H(τ))`. -/
noncomputable def gibbsWeight {α : Type*} [Fintype α] (H : α → ℝ) (β : ℝ) (σ : α) : ℝ :=
  Real.exp (β * H σ) / ∑ τ : α, Real.exp (β * H τ)

/-- Discrete Shannon entropy `H(μ) = - ∑_σ μ(σ) log μ(σ)`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  - ∑ σ : α, μ σ * Real.log (μ σ)

/-! ### 7. Concetti Spin Sums and Supremum-CDF Step Approximants (Appendix A) -/

/-- Concetti two-vertex spin-sum function `ψ_J^{(v)}(m₁, ..., m_{2d})`. -/
noncomputable def concettiPsiV (d : ℕ) (β : ℝ) (J : Fin d → ℝ) (m : Fin (d + d) → ℝ) : ℝ :=
  Real.log (∑ τ : Fin 2 → Bool, ∑ σ : Fin (d + d) → Bool,
    Real.exp (β * ∑ i : Fin d, J i *
      (boolSign (τ 0) * boolSign (σ (Fin.castAdd d i)) +
       boolSign (τ 1) * boolSign (σ (Fin.natAdd d i)))) *
    ∏ i : Fin (d + d), (1 + m i * boolSign (σ i)))

/-- Concetti `d`-edge spin-sum function `ψ_J^{(e)}(m₁, ..., m_{2d})`. -/
noncomputable def concettiPsiE (d : ℕ) (β : ℝ) (J : Fin d → ℝ) (m : Fin (d + d) → ℝ) : ℝ :=
  Real.log (∑ σ : Fin (d + d) → Bool,
    Real.exp (β * ∑ i : Fin d, J i *
      (boolSign (σ (Fin.castAdd d i)) * boolSign (σ (Fin.natAdd d i)))) *
    ∏ i : Fin (d + d), (1 + m i * boolSign (σ i)))

/-- Explicit supremum-CDF step-function approximant
`G_n(t) = (1 + ⌊n G(t)⌋) / (n + 2)` on `[0, 1)`, `G_n(1) = 1`. -/
noncomputable def supCdfApprox (G : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t < 1 then (1 + (⌊(n : ℝ) * G t⌋ : ℝ)) / ((n : ℝ) + 2) else 1

/-- Cumulative distribution function on `[0, 1]` (monotone, right-continuous, valued in `[0, 1]`,
with `G(1) = 1`). -/
def IsCDFOnUnit (G : ℝ → ℝ) : Prop :=
  MonotoneOn G (Set.Icc (0 : ℝ) 1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G t ∧ G t ≤ 1) ∧
  G 1 = 1 ∧
  ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt G (Set.Ici t) t

/-- Strictly increasing step-function CDF on `[0, 1]` with positive atoms at `0` and `1`
(finitely many values in `(0, 1)` on `[0, 1)`). -/
def IsStrictStepCDF (G : ℝ → ℝ) : Prop :=
  IsCDFOnUnit G ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < G t ∧ G t < 1) ∧
  (G '' Set.Ico (0 : ℝ) 1).Finite

end RegularMezardParisi
