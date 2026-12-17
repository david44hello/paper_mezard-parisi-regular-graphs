# Mézard–Parisi's (2001) Spin-Glass Formula Holds and Gives Exact Max-Cut on Random Regular Graphs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 17, 2026; first version December 14, 2026)  
**Preprint:** [Zenodo DOI 10.5281/zenodo.25230913](https://doi.org/10.5281/zenodo.25230913) (latest version) | [Hexagon 2612.02323](https://hexagonmath.org/2612.02323)

## Abstract

We prove the Mézard–Parisi (2001) hierarchical cavity formula on random $d$-regular graphs, $p$-uniform $d$-regular hypergraphs, and finite-mean configuration models across all temperatures and all degrees $d \ge 3$. For any Panchenko–Talagrand Ising interaction with finite first moments (such as Rademacher $\pm J$ or Gaussian couplings) and any antiferromagnetic $q$-state Potts model of arity $p \ge 2$, the quenched limiting pressure on both the configuration model and the uniform simple hypergraph $G_{\mathrm{simple}}(N, d; p)$ matches the finite-depth Mézard–Parisi infimum. For the zero-field Rademacher spin glass on $G_{\mathrm{simple}}(N, d)$, this limit also matches Concetti's per-spin normalized full-RSB BSDE functional. Taking the zero-temperature limit gives exact fixed-$d$ variational formulas for Max-Cut, Max-Bisection, Max-$q$-Cut, spin-glass ground-state energies, and the maximum independent set ratio $\alpha^*(d)$, settling the tightness of the Lelarge–Oulamara full-RSB bound. Because fixed-degree graphs do not have Poisson deletion invariance, we replace it with a macroscopic cavity reservoir of fixed size, a maximal-placement coupling, and a permutation Doob-martingale variance bound. Elementary steps of the proofs are verified in Lean.

## Repository Contents

- [`regular_mezard_parisi_v2_609d2272.pdf`](regular_mezard_parisi_v2_609d2272.pdf) — Preprint (`v2`, 28 pages; MD5 `609d2272d0596c74d7a4a5ac993bb34e`)
- [`regular_mezard_parisi_v2.tex`](regular_mezard_parisi_v2.tex) — LaTeX source (MD5 `969fcb2b4ff90cad9a5f8890ed4f0ddc`)
- [`figs/`](figs) — Standalone vector PDF figures (`fig1_landscape.pdf`, `fig2_cavity_construction.pdf`)
- The first version (`v1.08`, December 15, 2026) remains available at tag [`v1.08`](https://github.com/david44hello/paper_mezard-parisi-regular-graphs/tree/v1.08).
- [`lean/`](lean/README.md) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization; start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)
- [`comparator/`](comparator/README.md) — Frozen Comparator challenge statements and configuration

## Building the Paper from Source

```bash
pdflatex regular_mezard_parisi_v2.tex
pdflatex regular_mezard_parisi_v2.tex
pdflatex regular_mezard_parisi_v2.tex
```

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). Of the 15 compared statements, 14 are unconditional: they cover the finite-size combinatorial, analytic and concentration steps of Lemmas 2.1–2.3, Theorem 2.4, Lemmas 3.1–3.3 and 4.1, Proposition 4.2 (Steps 1 and 4), Lemma 5.1, Theorem 5.2, Corollary 5.3, Lemmas 6.1 and 7.1, parts of Proposition 6.2, the penalized independent-set identity used for Theorem 1.2, and the spin-sum factorizations and step-CDF approximation of Proposition A.1. The fifteenth derives the BSDE infimum equality of Proposition A.1 from Concetti (2025), Theorem 1.6(3), and an explicit hypothesis for the backward Itô step. The infinite-volume Brownian BSDEs, Ruelle probability cascades and the cavity tree-calculus decorrelation are not formalized, so the main theorems are not formalized end to end. Build from `lean/` with `lake build && lake env lean PrintAxioms.lean`.

## Rights

- Manuscript (root PDF, `.tex` and `figs/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/` and `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).
