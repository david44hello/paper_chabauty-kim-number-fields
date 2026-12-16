# Lean proofs: the Chabauty–Kim dimension inequality and finiteness over number fields

This folder proves in Lean 4 the steps of the proofs of Theorem A, Theorem B and the Corollary that Lean's mathematical library can express: the growth of the graded Lie algebra, the assembly of the cohomological estimates, the dimension count of Theorem A, the choice of places, the obstruction on the diagonal, the final count of Theorem B, and the finiteness of the rational points. The inputs from étale fundamental groups, Galois cohomology, p-adic Hodge theory and rigid geometry, which the library does not contain, are explicit hypotheses of the Lean statements. Some steps, such as the count of normal words, are proved outright; the choice of places is proved from explicit dimension, small-error and orbit conditions.

What is proved, and what each result takes as given, with sources: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 30 distinct declarations across 20 mapped rows (10 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
