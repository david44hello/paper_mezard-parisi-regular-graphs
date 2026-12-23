# Mézard–Parisi's (2001) Spin-Glass Formula Holds and Gives Exact Max-Cut on Random Regular Graphs

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/XBKBJ.DRGNR  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550608  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25230913  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02323

## Abstract

We prove the Mézard–Parisi (2001) hierarchical cavity formula on random $d$-regular graphs, $p$-uniform $d$-regular hypergraphs, and finite-mean configuration models across all temperatures and all degrees $d \ge 3$. For any Panchenko–Talagrand Ising interaction with finite first moments (such as Rademacher $\pm J$ or Gaussian couplings) and any antiferromagnetic $q$-state Potts model of arity $p \ge 2$, the quenched limiting pressure on both the configuration model and the uniform simple hypergraph $G_{\mathrm{simple}}(N, d; p)$ matches the finite-depth Mézard–Parisi infimum. For the zero-field Rademacher spin glass on $G_{\mathrm{simple}}(N, d)$, this limit also matches Concetti's per-spin normalized full-RSB BSDE functional. Taking the zero-temperature limit gives exact fixed-$d$ variational formulas for Max-Cut, Max-Bisection, Max-$q$-Cut, spin-glass ground-state energies, and the maximum independent set ratio $\alpha^*(d)$, settling the tightness of the Lelarge–Oulamara full-RSB bound. Because fixed-degree graphs do not have Poisson deletion invariance, we replace it with a macroscopic cavity reservoir of fixed size, a maximal-placement coupling, and a permutation Doob-martingale variance bound.

## Repository Contents

- [`regular_mezard_parisi_v3.pdf`](regular_mezard_parisi_v3.pdf) — preprint PDF (`v3`, 28 pages)
- [`regular_mezard_parisi_v3.tex`](regular_mezard_parisi_v3.tex) — LaTeX source (`v3`)
- [`figs/`](figs) — Standalone vector PDF figures (`fig1_landscape.pdf`, `fig2_cavity_construction.pdf`)
- The first version (`v1.08`, December 15, 2026) remains available at tag [`v1.08`](https://github.com/david44hello/paper_mezard-parisi-regular-graphs/tree/v1.08).
- [`lean/`](lean/README.md) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization; start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)
- [`comparator/`](comparator/README.md) — Frozen Comparator challenge statements and configuration

## Building the Paper from Source

```bash
pdflatex regular_mezard_parisi_v3.tex
pdflatex regular_mezard_parisi_v3.tex
pdflatex regular_mezard_parisi_v3.tex
```

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_mezard-parisi-regular-graphs/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 14 of 15 checked statements are proved unconditionally (steps behind Lemmas 2.1–2.3, 3.1–3.3, 4.1, 5.1, 6.1, and 7.1, Theorems 1.2, 2.4, and 5.2, Corollary 5.3, and Propositions 4.2, 6.2, and A.1), and 1 (the equality of the two infima in Proposition A.1) is proved from a continuity theorem of Concetti and an identity for step functions that Appendix A proves by hand, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.4, 2.4, 4.3, and 5.2 are not formalized as stated.

Build from `lean/` with `lake build && lake env lean PrintAxioms.lean`.

## Rights

- Manuscript (root PDF, `.tex` and `figs/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/` and `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:25:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
