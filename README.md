# Kim's (2005) Nonabelian Chabauty Method Proves Mordell's Conjecture Over Every Number Field

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/KZRND.ZXHJA  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25560746  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25306139  
**Hexagon:** https://hexagonmath.org/2612.03058  

## Summary

For every smooth projective geometrically connected curve of genus at least two over a number field with a rational base point and every odd prime `p` of good reduction, we prove Kim's dimension inequality for the full lower central series at every sufficiently large depth. By separating factor maps of arbitrary subvarieties and descending the automorphism-invariant graded Lie algebra to the field of moduli, we prove that at every sufficiently large depth the simultaneous Chabauty–Kim locus has finite projection to places above `p` whose local degrees sum to at least half of the degree of the number field, and is finite when the field of moduli has one place above `p`, yielding a nonabelian Chabauty proof of Faltings's theorem over every number field without any Jacobian hypothesis.

## Repository Contents

- `paper/chabauty_kim_number_fields_v2.pdf` — Frozen `v2` manuscript PDF (26 pages).
- `paper/chabauty_kim_number_fields_v2.tex` — Public LaTeX source for `v2` (with `paper/figures/*.pdf`).
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 formalization companion and `lake comparator` harness (pinned at tag [`v1.10`](https://github.com/david44hello/paper_chabauty-kim-number-fields/tree/v1.10/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_chabauty-kim-number-fields/tree/v1.10/lean (checked with `lake comparator` using `nanoda` 0.4.32). 12 of 30 checked statements are proved unconditionally (the growth-constant bounds and normal-word recurrence of Section 3 and Lemma 3.1, the binomial filtration bound of Section 5.2, the local weight-count bound of Lemma 6.2, the root-modulus gap of Lemma 7.1, the linear-algebraic place-selection and upstairs-degree steps of Section 7.2 and Theorem B, the graph-isomorphism lemma of Section 8.1, the affine-fibre dimension identity of Lemma 10.1, and two non-vacuity witnesses for equation (7)), and 18 (the remaining growth and trace-decay deductions of Lemma 3.1, Proposition 6.1, equation (13), Theorem A, Lemma 6.2, Lemma 7.1, equation (14), Sections 8.2–8.3, Proposition 8.1, Section 10, Theorem B, and the Corollary) are proved from cited results on Galois cohomology Euler characteristics, Poitou–Tate duality, and completed enveloping algebras together with unformalized own steps of this paper—including the Labute presentation (4), crystalline and algebraic Hodge paths, Selmer schemes, equations (6)–(12), (15)–(16), (19)–(21), and Sections 2, 4–5, 8.1, and 9, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional arithmetic-geometric statements of Theorems A and B, the Corollary, Propositions 5.1, 6.1, and 8.1, and Lemmas 2.1, 3.1, 6.2, 7.1, 9.1, and 10.1 are not formalized as stated.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:15:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
