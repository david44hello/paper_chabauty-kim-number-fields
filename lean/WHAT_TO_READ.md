# What to read

This folder proves in Lean 4 the steps of the paper's proofs that can be stated with Lean's mathematical library (Mathlib). Lean's library does not contain the objects that the paper's arithmetic and geometric inputs are about: the pro-unipotent étale fundamental group of a curve, Bloch–Kato Selmer conditions and Selmer schemes, Poitou–Tate duality and the global Euler characteristic formula for Galois groups unramified outside a finite set, Iwasawa algebras of p-adic Lie groups, de Rham path torsors, Tate algebras and Albanese varieties. Each input of that kind is an explicit, named hypothesis of the Lean statement that uses it. What Lean proves is the deduction from those inputs. Nothing is assumed silently, and the Lean files contain no axioms of their own.

The paper's main claims and proof steps are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each, or the reason it is not formalized. The statements are in [ChabautyKim/Paper/Statements.lean](ChabautyKim/Paper/Statements.lean) and the shared definitions in [ChabautyKim/Defs.lean](ChabautyKim/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved with no arithmetic or geometric input

These results need no input from the paper's arithmetic or geometry. Some, such as the choice of places, have explicit linear-algebra hypotheses, stated below.

- `sec3_R_bounds`: R = g + √(g² − 1) satisfies R + 1/R = 2g, 1 < R, g < R and 2g − 1 < R for g ≥ 2.
- `lem_3_1_normal_word_count`: the words of length j in 2g letters that avoid one adjacent pair number a_0 = 1, a_1 = 2g, a_j = 2g·a_{j−1} − a_{j−2}, and a_j ≤ C·R^j.
- `sec5_2_binomial_bound`: the end of the proof of Proposition 5.1.
- `sec7_2_selection` and `sec7_2_fixed_selection`: the choice of places in §7.2. Assume independent coordinates (one per embedding of K₀), a global image of dimension at most (d₀/2 + η)·w, coordinates of dimension at least w − δ, with w > 0, δ ≥ 0, η ≥ 0 and (d₀/2 + 1)·δ < (1/4 − η)·w; assume that the coordinate and intersection dimensions are equal for embeddings above the same place, and that the degree of a place is the number of embeddings above it. Then the coordinates whose intersection with the global image has codimension at least w/(4d₀) are exactly the embeddings above a set of places of total degree at least ⌈d₀/2⌉. `sec7_2_fixed_selection` shows that one such set recurs on infinitely many even depths.
- `thm_B_upstairs_degree`: the places of K above that set have total degree at least [K : K₀]·⌈d₀/2⌉, given that local degrees above each place of K₀ add up to [K : K₀] times its degree.
- `sec8_1_graph`: the equality case of §8.1.
- `lem_7_1_root_gap`: for real x with |x| < 2g, the roots of z² − xz + 1 have modulus less than R.
- `lem_6_2_weight_count`: the count behind the local bound O(n²gⁿ) of Lemma 6.2.
- `lem_10_1_affine_fibre`: the affine step in the proof of Lemma 10.1. The inverse image of a translate of I_n under an affine map with linear part f_{n,Z} is empty or a translate of f_{n,Z}⁻¹(I_n), of dimension dim C_n(Z) − dim((im f_{n,Z} + I_n)/I_n). The rest of Lemma 10.1, the count over the path bundle and the global classes that gives (21), is not formalized.
- `nv_trace_formula` and `nv_trace_formula_conjugation`: for every g ≥ 2 there are a nonnegative real sequence b and a real sequence t with |t_n| ≤ b_n satisfying both trace identities (7). This checks that the trace inputs are consistent; it does not certify the other inputs.

## Proved from stated inputs

Sequences such as b_n = dim V_n and h¹(G_{K,T}, V_n) enter as real sequences with the properties listed (in `sec3_trace_of_pbw` the dimensions b_n are natural numbers, cast to reals in its conclusion). The Lean theorems therefore apply to any data with those properties, and in particular to the paper's.

- `lem_3_1_growth` (Lemma 3.1, b_n ~ Rⁿ/n) uses equation (7) at the identity.
- `sec3_trace_of_pbw` proves (7) at the identity from the identity of Hilbert series ∏_j (1 − z^j)^{b_j} = 1 − 2gz + z², by logarithmic differentiation. That identity is the input: it comes from the Poincaré–Birkhoff–Witt theorem and the presentation (4) [H, Proposition 9.2], which are not formalized.
- `trace_isLittleO` uses a bound of the form given by (7) for an operator whose roots have modulus at most ρ < R.
- `prop_6_1_one_operator` and `prop_6_1` (Proposition 6.1, (12)) use the bounds (6) of Lemma 3.1, the reduction (10) of §4 and the bound (11) of Proposition 5.1. The paper proves (6) with Haar measure on USp(2g), and (10) and (11) with Iwasawa algebras [AB], [AW] and Galois cohomology [M]; those proofs are not formalized.
- `eq_13` and `thm_A` (Theorem A) use (7) at the identity and at each real conjugation, (12), the global Euler characteristic formula [M, I.5.1] with h⁰ = 0, the bound dim S_N ≤ Σ_{n≤N} h¹(G_{K,T}, V_n) from the structure of the Selmer scheme [B, Theorem 2.2.1, Proposition 2.2.3], and dim L_N = Σ_{n≤N} dim D_n with the Hodge bound of §6.1 [B, Propositions 3.1.3 and 3.1.10], [BK, Corollary 3.8.4]. Lean proves dim S_N ≤ (d/2 + ε)·B(N) for every ε > 0 and all large N, dim L_N / B(N) → d, and dim S_N < dim L_N for all large N.
- `lem_6_2_kernel` and `lem_6_2_sum` (Lemma 6.2) use the Poitou–Tate bound [M, I.4.10(a)], (12), and the local bound O(n²gⁿ), whose input is the weights of Frobenius [RZ], [BL], [I] (the count itself is `lem_6_2_weight_count`).
- `lem_7_1_lower_bound` and `eq_14` (Lemma 7.1) use the averaged traces of the automorphism group and the Euler characteristic of the descended representation.
- `eq_19` uses (7) at the identity.
- `sec8_3_supported` (§8.3) uses: the normal words span the diagonal grade; the supported brackets lie in the image of the map (17); the trace identity of §8.3; the inclusion (15); the selection (16); and the exception count (19). Theorem B in Lean (`thm_B_finiteness`, `thm_B`) takes the bound of §8.3 itself as an input; `sec8_3_supported` derives that bound separately.
- `prop_8_1` (Proposition 8.1, (18)) uses the bound of §8.3 and Lemma 7.1.
- `sec10_contradiction` uses (18), (20), (21), dim Z ≤ d and Lemma 6.2.
- `thm_B_finiteness` and `thm_B` (Theorem B) use, in addition: the extraction of a subvariety and a formal germ in §9.2 (Tate algebras [Bo]), Lemma 9.1 (20), Lemma 10.1 (21), and truncation of the tower. Lean proves that one set P₀ of places of K₀ has total degree at least ⌈d₀/2⌉, the places of K above it have total degree at least [K : K₀]·⌈d₀/2⌉, and the joint projection of the simultaneous locus to exactly those places is finite at every sufficiently large depth.
- `cor_finite` (Corollary) uses injectivity of the diagonal into a finite projection.

## Not formalized

The presentation (4); §2.1 (crystalline paths, [AIK], [P]); §2.2 (cohomology schemes, [B], [BK]); Lemma 2.1; the bounds (6); §4, (8)–(10); Proposition 5.1 (11); (15); the Albanese argument of §8.1; Lemma 9.1 (20); §9.2; the dimension count of Lemma 10.1 that gives (21) (its affine step is `lem_10_1_affine_fibre`). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what Lean's library lacks.

## Where Lean takes another route

The Lean statements quantify over all real sequences and all finite-dimensional vector spaces with the stated properties, so they are slightly more general than the printed steps. In `lem_6_2_weight_count` the multiplicities of the weights 0 and −2 need not be equal. In `thm_B` the inputs of §8.3 and §9.2 are required at every large even depth for the places selected at that depth, which the paper's argument provides.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 30 theorems of `ChabautyKim/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md); the working tree stayed clean.
- `#print axioms` for each of the 30 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats eight of them.
- The Lean kernel replayed the 11 modules containing declarations. The root module contains imports only.
- The export of the whole library (25,737 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron` (verified mode), NanoDa 0.4.19 and NanoDa 0.4.32. All seven checker runs passed. Both NanoDa runs also printed a formatting message ("Unable to print axioms"); it reported no type-checking error, and the axioms were checked separately.
- `lake comparator` on the 30 theorems: four runs, standard and `--paranoid`, once with the bundled NanoDa 0.4.19 and once with NanoDa 0.4.32. All four ended with `Your solution is okay!`. The `--paranoid` runs also used `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
