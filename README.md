# Weak Attraction of Long but Finite Range Makes the Density of Hard Spheres Jump, as in the Theory of van der Waals

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/MGTJT.GJFMH  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25683335  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25654637

## Abstract

Hard spheres with a weak attraction of long range should have a transition between a gas and a liquid. Lebowitz and Penrose derived the theory of van der Waals and Maxwell in 1966, in the Kac limit in which the range of the attraction tends to infinity while its strength weakens with fixed integral. We prove that a density jump of this theory persists at finite range. For hard spheres in two or more dimensions with a Kac attractive pair potential of long but finite range, for example a wide and shallow square well of fixed integral, the pressure as a function of the chemical potential has a kink, and the free energy is exactly affine between two densities that are close to those of Maxwell's rule. This holds at almost every temperature at which the theory of van der Waals and Maxwell has a jump of the density, if the range is long enough, depending on the temperature and the closeness to Maxwell's rule. For each closed and bounded interval of such temperatures and each η > 0 there is one such force with a fixed finite range that has a density jump at all temperatures of the interval, except for a set of measure at most η. We assume nothing about the hard spheres alone, and no expansion and no decay of correlations is used. So we prove nothing about the structure of either phase, and the dense phase may be a crystal. The forces act only between pairs, and all particles are of the same kind. The new step in the proof is to compare an equilibrium state with states that are glued together from pieces of independent copies of the same state.

## Lean 4 Verification

Lean 4 checked the proofs of Theorems 1.1, 1.2, and 1.3 using only Lean's three standard axioms, with no outside results assumed. `lake comparator` compared three statements — Theorem 1.1, the almost-every-α claim of the abstract, and Theorem 1.3 — and `nanoda 0.4.32` independently checked those three proofs. Theorem 1.2 (both parts) is proved in the Lean library outside that comparison.

The Lean statements are formulated in terms of the attraction strength α; translating the almost-everywhere and measure bounds to physical temperature T = 1/α on a compact positive interval is outside Lean. See [the statements and their scope](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_van_der_waals_finite_range/tree/main/lean

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_van_der_waals_finite_range/

## Contents

- `paper/van_der_waals_transition_finite_range_v3.pdf`: the paper (v3, 18 pages).
- `paper/van_der_waals_transition_finite_range_v3.tex`: its LaTeX source.
- `paper/figures/fig1_phase_coverage.pdf, paper/figures/fig2_thermodynamics.pdf, paper/figures/fig3_gluing_construction.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v1.01/SHA256SUMS.txt) (90 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 14:12:28 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 14:12 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 11:25:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981682** (`2026-12-26 11:40:34 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 15:11:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981700** (`2026-12-26 15:47:14 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_van_der_waals_finite_range/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 10:40:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981826** (`2026-12-27 11:03:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
