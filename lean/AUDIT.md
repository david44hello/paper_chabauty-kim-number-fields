# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ChabautyKim.cor_finite` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.eq_13` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.eq_14` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.eq_19` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_10_1_affine_fibre` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_3_1_growth` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_3_1_normal_word_count` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_6_2_kernel` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_6_2_sum` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_6_2_weight_count` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_7_1_lower_bound` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.lem_7_1_root_gap` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.nv_trace_formula` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.nv_trace_formula_conjugation` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.prop_6_1` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.prop_6_1_one_operator` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.prop_8_1` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec10_contradiction` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec3_R_bounds` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec3_trace_of_pbw` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec5_2_binomial_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec7_2_fixed_selection` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec7_2_selection` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec8_1_graph` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.sec8_3_supported` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.thm_A` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.thm_B` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.thm_B_finiteness` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.thm_B_upstairs_degree` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ChabautyKim.trace_isLittleO` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
