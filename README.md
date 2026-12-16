# Kim's (2005) Nonabelian Chabauty Method Proves Mordell's Conjecture Over Every Number Field

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.10` (December 16, 2026)  
**Preprint:** [Hexagon `2612.03058`](https://hexagonmath.org/2612.03058) · [Zenodo Concept DOI `10.5281/zenodo.25306139`](https://doi.org/10.5281/zenodo.25306139) (`v1.10`: [10.5281/zenodo.25306140](https://doi.org/10.5281/zenodo.25306140))

This repository contains the frozen manuscript (`v1.10`), public LaTeX source, figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Kim's (2005) Nonabelian Chabauty Method Proves Mordell's Conjecture Over Every Number Field*.

## Summary

For every smooth projective geometrically connected curve of genus at least two over a number field with a rational base point and every odd prime `p` of good reduction, we prove Kim's dimension inequality for the full lower central series at every sufficiently large depth. By separating factor maps of arbitrary subvarieties and descending the automorphism-invariant graded Lie algebra to the field of moduli, we prove that at every sufficiently large depth the simultaneous Chabauty–Kim locus has finite projection to places above `p` whose local degrees sum to at least half of the degree of the number field, and is finite when the field of moduli has one place above `p`, yielding a nonabelian Chabauty proof of Faltings's theorem over every number field without any Jacobian hypothesis.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/chabauty_kim_number_fields_v1.10.pdf` | Frozen `v1.10` manuscript PDF (26 pages) |
| `paper/chabauty_kim_number_fields.tex` | Public LaTeX source for `v1.10` (with `paper/figures/*.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion (`12` unconditional `PROVED` + `18` conditional `PROVED GIVEN` = `30` declarations, `0` custom axioms) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`12` unconditional `PROVED` + `18` conditional `PROVED GIVEN` = `30` declarations, `0` custom axioms):** Given the arithmetic and geometric inputs of the proofs as explicit hypotheses, the deductions proving Theorems A and B and the Corollary are verified in Lean 4 (`v4.35.0`), together with selected counting and linear-algebra steps in Sections 3, 5–8, and 10, checked with `lake comparator` using `nanoda 0.4.32`.
- **Scope boundary:** Lean's library does not yet contain étale fundamental groups of curves, the duality theorems of Galois cohomology over number fields, or `p`-adic Hodge theory, so those arithmetic and geometric inputs enter as explicit hypotheses documented with their sources.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map, explicit hypotheses, and verification details.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
