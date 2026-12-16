-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import ChabautyKim.Proofs.AffineFibre
public import ChabautyKim.Proofs.PBW
public import ChabautyKim.Proofs.WeightCount
public import ChabautyKim.Proofs.Words
public import ChabautyKim.Proofs.GraphRoots
public import ChabautyKim.Proofs.Supported
public import ChabautyKim.Proofs.Finiteness
public import ChabautyKim.Proofs.Operators
public import ChabautyKim.Proofs.Arithmetic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.SupIndep
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Statements

Lean statements for the formalized steps of *The Chabauty–Kim dimension conjecture and finiteness over
arbitrary number fields*; `CLAIM_MAP.tsv` lists every claim of the paper, formalized or not. Lean's
library has no étale fundamental groups, Galois cohomology of number fields, `p`-adic Hodge theory,
Selmer schemes or Iwasawa algebras. Every input from those areas, including inputs that the paper
itself proves there, is an explicit hypothesis of the statement that uses it, named in its docstring
with its equation or source; the deduction from the inputs is what is proved.
-/

public section

namespace ChabautyKim

open Filter Asymptotics Finset
open scoped Topology

/-! ## Part I. Growth of the surface grades (§3) -/

/-- §3 and (19): for `g ≥ 2`, `R = g + √(g² − 1)` satisfies `R + R⁻¹ = 2g`, `1 < R`, `g < R` and
`2g − 1 < R` (the last is `√(g² − 1) − (g − 1) > 0`). -/
theorem sec3_R_bounds (g : ℕ) (hg : 2 ≤ g) :
    R g + (R g)⁻¹ = 2 * g ∧ 1 < R g ∧ (g : ℝ) < R g ∧ 2 * (g : ℝ) - 1 < R g :=
  sec3_R_bounds_proof g hg

/-- Lemma 3.1, proof: the normal words of length `j` (no adjacent `e₁ f₁`) number `a_0 = 1`,
`a_1 = 2g` and `a_j = 2g a_{j−1} − a_{j−2}`, hence `a_j ≪_g R^j`. -/
theorem lem_3_1_normal_word_count (g : ℕ) (hg : 2 ≤ g) (x y : Fin (2 * g)) (hxy : x ≠ y) :
    (normalWords g 0 x y).card = 1 ∧ (normalWords g 1 x y).card = 2 * g ∧
    (∀ j : ℕ, ((normalWords g (j + 2) x y).card : ℤ) =
        2 * g * (normalWords g (j + 1) x y).card - (normalWords g j x y).card) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ((normalWords g j x y).card : ℝ) ≤ C * R g ^ j :=
  lem_3_1_normal_word_count_proof g hg x y hxy

/-- §3, proof of Lemma 3.1: equation (7) at the identity from the Poincaré–Birkhoff–Witt theorem.
The enveloping algebra of the graded Lie algebra (4) has Hilbert series `∏_j (1 − z^j)^{−b_j}` (PBW)
and `1/(1 − 2g z + z²)` (§3); stated through each degree `N`, this is the input. Logarithmic
differentiation, with `1 − 2g z + z² = (1 − R z)(1 − R⁻¹ z)`, gives (7) at the identity. -/
theorem sec3_trace_of_pbw (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℕ)
    (hPBW : ∀ N : ℕ, 1 ≤ N →
      (PowerSeries.X : PowerSeries ℝ) ^ (N + 1) ∣
        (∏ j ∈ Icc 1 N, (1 - PowerSeries.X ^ j) ^ b j) -
          (1 - PowerSeries.C (2 * (g : ℝ)) * PowerSeries.X + PowerSeries.X ^ 2)) :
    TraceFormulaAtIdentity g (fun j => (b j : ℝ)) :=
  sec3_trace_of_pbw_proof g hg b hPBW

/-- Lemma 3.1, first assertion: from (7) at the identity and `b_n ≥ 0`, `n b_n ≤ R^n + R^{-n}` and
`b_n ∼ R^n / n`. -/
theorem lem_3_1_growth (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) :
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * b n ≤ R g ^ n + (R g)⁻¹ ^ n) ∧
      b ~[atTop] fun n => R g ^ n / (n : ℝ) :=
  lem_3_1_growth_proof g hg b hb h7

/-- §3, §6.1 and Lemma 7.1: an operator whose trace on `V_n` satisfies
`|n t_n| ≤ 2ρ^n + ∑_{j ∣ n, j < n} j b_j` with `ρ < R` (equation (7) for an operator with roots of
modulus at most `ρ` whose powers have trace at most the dimension) has `t_n = o(b_n)`. -/
theorem trace_isLittleO (g : ℕ) (hg : 2 ≤ g) (b t : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < R g)
    (ht : ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ) * t n| ≤ 2 * ρ ^ n + ∑ j ∈ n.properDivisors, (j : ℝ) * b j) :
    t =o[atTop] b :=
  trace_isLittleO_proof g hg b t hb h7 ρ hρ0 hρ ht

/-! ## Part II. The arithmetic estimates (§§5–6) -/

/-- End of the proof of Proposition 5.1 (§5.2): `dim F_l = C(l + D, D)` for `l ≥ 0` and `0` for
`l < 0`; with `L = 2D⌊B⌋`, `dim F_L − dim F_{L−a} ≪_{a,D} (1 + B)^{D−1}`. -/
theorem sec5_2_binomial_bound (D a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Bw : ℝ, 0 ≤ Bw →
      (((2 * D * ⌊Bw⌋₊ + D).choose D : ℕ) : ℝ) -
          (if a ≤ 2 * D * ⌊Bw⌋₊ then (((2 * D * ⌊Bw⌋₊ - a + D).choose D : ℕ) : ℝ) else 0)
        ≤ C * (1 + Bw) ^ (D - 1) :=
  sec5_2_binomial_bound_proof D a

/-- Proof of Proposition 6.1, one operator of (10) on one lattice: with multiplicities `m n l` of the
weights `l` in `V_n`, dimensions `e l`, nullities `k n l ∈ [0, e l]`, the two bounds (6) with
`B = √n log n` and the bound (11), the total nullity `∑_l m k` is `≪ b_n n^{−1/2} (1 + log n)^{D−1}`. -/
theorem prop_6_1_one_operator {ι : Type*} (D : ℕ) (hD : 1 ≤ D) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (supp : ℕ → Finset ι) (m k : ℕ → ι → ℝ) (e lam1 : ι → ℝ)
    (hm : ∀ n l, 0 ≤ m n l) (hk : ∀ n l, 0 ≤ k n l ∧ k n l ≤ e l)
    (C₁ C₂ C₃ c : ℝ) (hc : 0 < c) (N₀ : ℕ)
    (h6a : ∀ n, N₀ ≤ n → ∀ l ∈ supp n,
      m n l ≤ C₁ * b n * (n : ℝ) ^ (-(D : ℝ) / 2) * e l)
    (h6b : ∀ n, N₀ ≤ n →
      ∑ l ∈ (supp n).filter (fun l => Real.sqrt n * Real.log n < lam1 l), m n l * e l
        ≤ C₂ * b n * Real.exp (-c * Real.log n ^ 2))
    (h11 : ∀ n, N₀ ≤ n → ∀ Bw : ℝ, 1 ≤ Bw →
      ∑ l ∈ (supp n).filter (fun l => lam1 l ≤ Bw), e l * k n l ≤ C₃ * (1 + Bw) ^ (D - 1)) :
    (fun n => ∑ l ∈ supp n, m n l * k n l) =O[atTop]
      fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1) :=
  prop_6_1_one_operator_proof D hD b hb supp m k e lam1 hm hk C₁ C₂ C₃ c hc N₀ h6a h6b h11

/-- Proposition 6.1, (12): if `h²(G_{K,T}, V_n) + h²(G_{K,T}, V_n^*(1))` is at most the sum of the
nullities of the finitely many operators of (10) on the two lattices (input (10), §4), each bounded as in
`prop_6_1_one_operator`, then (12) holds, and the sum is `O(b_n n^{−1/3})`. -/
theorem prop_6_1 (D : ℕ) (b h2 : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (h20 : ∀ n, 0 ≤ h2 n)
    (r : ℕ) (nul : Fin r → ℕ → ℝ) (h10 : ∀ n, h2 n ≤ ∑ i, nul i n)
    (hnul : ∀ i, nul i =O[atTop]
      fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    (h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) ∧
      h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3) :=
  prop_6_1_proof D b h2 hb h20 r nul h10 hnul

/-- (13), §6.1: `h¹(G_{K,T}, V_n) = (d/2 + o(1)) b_n` with `d = r₁ + 2r₂`. Inputs: the Euler
characteristic formula [M, I.5.1] with `h⁰ = 0` (real places count the `−1` eigenspace
`(b_n − t_n)/2`, complex places `b_n`), (7) at each real conjugation with `|t_n| ≤ b_n`, and (12). -/
theorem eq_13 (g D r₁ r₂ : ℕ) (hg : 2 ≤ g) (b h1 h2 : ℕ → ℝ) (t : Fin r₁ → ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (h7 : TraceFormulaAtIdentity g b)
    (h7c : ∀ v, TraceFormulaAtConjugation b (t v)) (htb : ∀ v n, |t v n| ≤ b n)
    (hEuler : ∀ n, 1 ≤ n → h1 n - h2 n = r₂ * b n + ∑ v, (b n - t v n) / 2)
    (h20 : ∀ n, 0 ≤ h2 n)
    (h12 : h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    (fun n => h1 n - ((r₁ + 2 * r₂ : ℕ) : ℝ) / 2 * b n) =o[atTop] b :=
  eq_13_proof g D r₁ r₂ hg b h1 h2 t hb h7 h7c htb hEuler h20 h12

/-- Theorem A, (3): `dim S_N ≤ (d/2 + o(1)) B(N)` and `dim L_N = (d + o(1)) B(N)` with `d = r₁ + 2r₂`;
in particular `dim S_N < dim L_N` at every sufficiently large depth `N`. Inputs: those of (13);
`dim S_N ≤ ∑_{n ≤ N} h¹(G_{K,T}, V_n)` (§2.2, [B]); `dim L_N = ∑_{n ≤ N} dim D_n` with
`dim D_n = d b_n − f_n`, `0 ≤ f_n ≤ d g^n` ((5), §6.1). -/
theorem thm_A (g D r₁ r₂ : ℕ) (hg : 2 ≤ g) (hd : 1 ≤ r₁ + 2 * r₂)
    (b h1 h2 f dimS dimL : ℕ → ℝ) (t : Fin r₁ → ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (h7 : TraceFormulaAtIdentity g b)
    (h7c : ∀ v, TraceFormulaAtConjugation b (t v)) (htb : ∀ v n, |t v n| ≤ b n)
    (hEuler : ∀ n, 1 ≤ n → h1 n - h2 n = r₂ * b n + ∑ v, (b n - t v n) / 2)
    (h20 : ∀ n, 0 ≤ h2 n)
    (h12 : h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1))
    (hf : ∀ n, 1 ≤ n → 0 ≤ f n ∧ f n ≤ ((r₁ + 2 * r₂ : ℕ) : ℝ) * (g : ℝ) ^ n)
    (hS : ∀ N, dimS N ≤ ∑ n ∈ Icc 1 N, h1 n)
    (hL : ∀ N, dimL N = ∑ n ∈ Icc 1 N, (((r₁ + 2 * r₂ : ℕ) : ℝ) * b n - f n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, dimS N ≤ (((r₁ + 2 * r₂ : ℕ) : ℝ) / 2 + ε) * B b N) ∧
      Tendsto (fun N => dimL N / B b N) atTop (𝓝 ((r₁ + 2 * r₂ : ℕ) : ℝ)) ∧
      ∀ᶠ N in atTop, dimS N < dimL N :=
  thm_A_proof g D r₁ r₂ hg hd b h1 h2 f dimS dimL t hb h7 h7c htb hEuler h20 h12 hf hS hL

/-- Lemma 6.2, first assertion: `κ_n ≤ h²(G_{K,T}, V_n^*(1)) + ∑_{v ∈ T, v ∤ p} h¹(G_v, V_n)`
(Poitou–Tate [M, I.4.10(a)]; archimedean places add zero), the first term bounded by (12), the local
terms `≪ n² g^n` (local Euler characteristic and duality [M, I.2.3, I.2.8] and the weights [RZ], [BL],
[I]); hence `κ_n ≪ b_n n^{−1/3}`. -/
theorem lem_6_2_kernel (g D : ℕ) (hg : 2 ≤ g) (b κ h2d loc : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) (hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : ∀ n, κ n ≤ h2d n + loc n) (h2d0 : ∀ n, 0 ≤ h2d n) (hloc0 : ∀ n, 0 ≤ loc n)
    (h12 : h2d =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1))
    (hloc : loc =O[atTop] fun n => (n : ℝ) ^ 2 * (g : ℝ) ^ n) :
    κ =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3) :=
  lem_6_2_kernel_proof g D hg b κ h2d loc hb h7 hκ0 hκ h2d0 hloc0 h12 hloc

/-- Lemma 6.2, proof of the local bound: if `H` has `2g` basis vectors of weights `0`, `−1`, `−2`,
at most `g` of them of weight `0`, then the basis tensors of `H^{⊗n}` of total weight `0` or `−2` (the
only ones that can contribute to the two invariant spaces) number `O(n² g^n)`. -/
theorem lem_6_2_weight_count {ι : Type*} [Fintype ι] (g : ℕ) (hg : 2 ≤ g)
    (hcard : Fintype.card ι = 2 * g) (wt : ι → ℤ)
    (hwt : ∀ i, wt i = 0 ∨ wt i = -1 ∨ wt i = -2)
    (hzero : (univ.filter (fun i => wt i = 0)).card ≤ g) :
    (fun n : ℕ => (((univ : Finset (Fin n → ι)).filter
      (fun f => (∑ j, wt (f j)) = 0 ∨ (∑ j, wt (f j)) = -2)).card : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ 2 * (g : ℝ) ^ n :=
  lem_6_2_weight_count_proof g hg hcard wt hwt hzero

/-- Lemma 6.2, second assertion: `∑_{m < n} κ_m = o(b_n)`. -/
theorem lem_6_2_sum (g : ℕ) (hg : 2 ≤ g) (b κ : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) (hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : κ =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3)) :
    (fun n => ∑ m ∈ Ico 1 n, κ m) =o[atTop] b :=
  lem_6_2_sum_proof g hg b κ hb h7 hκ0 hκ

/-! ## Part III. The field of moduli and the choice of places (§7) -/

/-- Lemma 7.1, proof: for real `x` with `|x| < 2g` (the trace on `H` of a finite-order symplectic
operator other than `±1`), every complex root of `z² − x z + 1` has modulus less than `R`; so (7)
gives such an operator trace `o(b_n)` through `trace_isLittleO`. -/
theorem lem_7_1_root_gap (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (hx : |x| < 2 * (g : ℝ))
    (z : ℂ) (hz : z ^ 2 - (x : ℂ) * z + 1 = 0) : ‖z‖ < R g :=
  lem_7_1_root_gap_proof g hg x hx z hz

/-- Lemma 7.1, lower bound: `w_n = |Δ|^{−1} ∑_{γ ∈ Δ} tr(γ | V_n)`; for even `n` the scalars in `Δ`
contribute `b_n` each and every other element has trace `o(b_n)` (by (7), as in `trace_isLittleO`);
hence `w_n ≫ b_n` along even `n`. -/
theorem lem_7_1_lower_bound {Δ : Type*} [Fintype Δ] (b w : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (tr : Δ → ℕ → ℝ) (scal : Finset Δ) (hscal : scal.Nonempty)
    (hw : ∀ n, Even n → w n = (Fintype.card Δ : ℝ)⁻¹ * ∑ γ, tr γ n)
    (hs : ∀ γ ∈ scal, ∀ n, Even n → tr γ n = b n)
    (ho : ∀ γ, γ ∉ scal → tr γ =o[atTop] b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, Even n → c * b n ≤ w n :=
  lem_7_1_lower_bound_proof b w hb tr scal hscal hw hs ho

/-- Lemma 7.1, (14): `h¹(G_{K₀,T₀}, W_n) ≤ (d₀/2 + o(1)) w_n` along even `n`, with `d₀ = r₁ + 2r₂`
for `K₀`. Inputs: the Euler characteristic of the descended representation with `h⁰ = 0`, real-place
traces on `W_n` that are `o(b_n)`, `h²` bounded through (12) upstairs, and `w_n ≫ b_n`. -/
theorem eq_14 (D r₁ r₂ : ℕ) (b w h1 h2 : ℕ → ℝ) (t : Fin r₁ → ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (c : ℝ) (hc : 0 < c) (hwb : ∀ᶠ n in atTop, Even n → c * b n ≤ w n)
    (hEuler : ∀ n, 1 ≤ n → h1 n - h2 n = r₂ * w n + ∑ v, (w n - t v n) / 2)
    (ht : ∀ v, t v =o[atTop] b) (h20 : ∀ n, 0 ≤ h2 n)
    (h12 : h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Even n → h1 n ≤ (((r₁ + 2 * r₂ : ℕ) : ℝ) / 2 + ε) * w n :=
  eq_14_proof D r₁ r₂ b w h1 h2 t hb c hc hwb hEuler ht h20 h12

/-- §7.2 at one depth: the coordinates `Dc τ` (one per embedding `τ` of `K₀`, `d₀` in all) are
independent in `V`; the global image `I` has `dim I ≤ (d₀/2 + η) w`; each `dim Dc τ ≥ w − δ`; the errors
are small. With `ε = 1/(4d₀)` the selected coordinates, those with `codim_{Dc τ}(I ∩ Dc τ) ≥ ε w`, are
exactly the embeddings above a set `P₀` of places whose degrees sum to at least `⌈d₀/2⌉` (the number of
embeddings above a place is its degree; dimensions are constant above a place by Galois stability). -/
theorem sec7_2_selection {𝕜 V T Pl : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] [Fintype T] [DecidableEq Pl]
    (d₀ : ℕ) (hT : Fintype.card T = d₀) (Dc : T → Submodule 𝕜 V) (hind : iSupIndep Dc)
    (I : Submodule 𝕜 V) (w δ η : ℝ) (hw : 0 < w) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hI : (Module.finrank 𝕜 I : ℝ) ≤ ((d₀ : ℝ) / 2 + η) * w)
    (hD : ∀ τ, w - δ ≤ Module.finrank 𝕜 (Dc τ))
    (hsmall : ((d₀ : ℝ) / 2 + 1) * δ < (1 / 4 - η) * w)
    (place : T → Pl) (deg : Pl → ℕ)
    (hdeg : ∀ q, (univ.filter fun τ => place τ = q).card = deg q)
    (hgal : ∀ τ τ', place τ = place τ' →
      Module.finrank 𝕜 (Dc τ) = Module.finrank 𝕜 (Dc τ') ∧
        Module.finrank 𝕜 ↥(I ⊓ Dc τ) = Module.finrank 𝕜 ↥(I ⊓ Dc τ')) :
    ∃ P₀ : Finset Pl, ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ q ∈ P₀, deg q ∧
      ∀ τ, (place τ ∈ P₀ ↔
        1 / (4 * (d₀ : ℝ)) * w ≤
          (Module.finrank 𝕜 (Dc τ) : ℝ) - Module.finrank 𝕜 ↥(I ⊓ Dc τ)) :=
  sec7_2_selection_proof d₀ hT Dc hind I w δ η hw hδ hη hI hD hsmall place deg hdeg hgal

/-- §7.2, last step: a selection made at every large even depth equals one fixed `P₀` on an infinite
set of even depths, since there are finitely many possible selections. -/
theorem sec7_2_fixed_selection {Pl : Type*} [Fintype Pl] (deg : Pl → ℕ) (bound N₀ : ℕ)
    (P : ℕ → Finset Pl) (hP : ∀ n, N₀ ≤ n → Even n → bound ≤ ∑ q ∈ P n, deg q) :
    ∃ P₀ : Finset Pl, bound ≤ ∑ q ∈ P₀, deg q ∧ {n | N₀ ≤ n ∧ Even n ∧ P n = P₀}.Infinite :=
  sec7_2_fixed_selection_proof deg bound N₀ P hP

/-- Theorem B, degree count: if for each place `q` of `K₀` above `p` the local degrees of the places
of `K` above `q` sum to `[K : K₀] · deg q`, then the places of `K` above `P₀` have total degree at
least `[K : K₀] ⌈d₀/2⌉`. -/
theorem thm_B_upstairs_degree {Pl PlK : Type*} [Fintype PlK] [DecidableEq Pl]
    (deg : Pl → ℕ) (degK : PlK → ℕ) (below : PlK → Pl) (e : ℕ)
    (hfund : ∀ q, ∑ v ∈ univ.filter (fun v => below v = q), degK v = e * deg q)
    (d₀ : ℕ) (P₀ : Finset Pl) (hP₀ : ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ q ∈ P₀, deg q) :
    e * ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ v ∈ univ.filter (fun v => below v ∈ P₀), degK v :=
  thm_B_upstairs_degree_proof deg degK below e hfund d₀ P₀ hP₀

/-! ## Part IV. Brackets, horizontal dimension and finiteness (§§8–10) -/

/-- §8.1, the equality case: if the image `P` of first homology in `H_i ⊕ H_j` (here `X × Y`, equal
finite dimensions) projects onto both factors and contains no `v` with `v_j = 0`, `v_i ≠ 0`, then `P`
is the graph of a linear isomorphism. Contrapositive: outside the excluded graph some `v_j ∈ P` has
`(v_j)_j = 0` and `(v_j)_i ≠ 0`. -/
theorem sec8_1_graph {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
    (P : Submodule K (X × Y)) (hd : Module.finrank K X = Module.finrank K Y)
    (hx : ∀ x, ∃ y, (x, y) ∈ P) (hy : ∀ y, ∃ x, (x, y) ∈ P)
    (hker : ∀ x, (x, (0 : Y)) ∈ P → x = 0) :
    ∃ e : X ≃ₗ[K] Y, ∀ x y, (x, y) ∈ P ↔ e x = y :=
  sec8_1_graph_proof P hd hx hy hker

/-- (19): for `s ≥ 1` competing factors, `R^{n−1} ((2g − 1)/R)^{⌊(n−1)/s⌋} = o(b_n)`. -/
theorem eq_19 (g s : ℕ) (hg : 2 ≤ g) (hs : 1 ≤ s) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) :
    (fun n => R g ^ (n - 1) * ((2 * (g : ℝ) - 1) / R g) ^ ((n - 1) / s)) =o[atTop] b :=
  eq_19_proof g s hg hs b hb h7

/-- Proposition 8.1, (18), from §8.3: if every admissible `Z` has `c_n(Z) ≥ ε w_n − E_n` with an error
`E_n = o(b_n)` independent of `Z` (the exceptions (19) and the Hodge loss), and `w_n ≫ b_n` along even
`n` (Lemma 7.1), then `c_n(Z) ≥ c b_n` for one `c > 0` and all large even `n`, uniformly in `Z`. -/
theorem prop_8_1 (b w E : ℕ → ℝ) (ε c' : ℝ) (hε : 0 < ε) (hc' : 0 < c') (hb : ∀ n, 0 ≤ b n)
    (hwb : ∀ᶠ n in atTop, Even n → c' * b n ≤ w n) (hE : E =o[atTop] b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Even n →
      ∀ cn : ℝ, ε * w n - E n ≤ cn → c * b n ≤ cn :=
  prop_8_1_proof b w E ε c' hε hc' hb hwb hE

/-- §8.3, the obstruction on the diagonal (the input `h83` of Theorem B). Over a field of
characteristic zero: the words `word` span the diagonal grade `P`; outside a finite set `bad` of
exceptional words (at most `E` of them, (19)) their images in `D_n` under `j` are supported brackets,
so they lie in the image of `f = f_{n,Z}` (17); the trace projection `N` sends `j x` to `|J|` times the
selected-coordinate projection `q x` and carries `I_n` into `I_n⁰` ((15)); and the selected coordinate
satisfies (16). Then `c_n(Z) = rank((V → V/I_n) ∘ f) ≥ ε w − E`. -/
theorem sec8_3_supported {K P V W C ι Word : Type*} [Field K] [CharZero K]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup C] [Module K C]
    (J : Finset ι) (hJ : J.Nonempty) (q : P →ₗ[K] W) (j : P →ₗ[K] V) (N : V →ₗ[K] W)
    (I : Submodule K V) (I₀ : Submodule K W) (f : C →ₗ[K] V)
    (word : Word → P) (bad : Finset Word)
    (hspan : Submodule.span K (Set.range word) = ⊤)
    (hsupp : ∀ i, i ∉ bad → j (word i) ∈ LinearMap.range f)
    (hdiag : ∀ x, N (j x) = ∑ _i ∈ J, q x) (htrace : I.map N ≤ I₀)
    (ε w E : ℝ) (hbad : (bad.card : ℝ) ≤ E)
    (hsel : ε * w ≤ (Module.finrank K (LinearMap.range q) : ℝ) -
      Module.finrank K (LinearMap.range q ⊓ I₀ : Submodule K W)) :
    ε * w - E ≤ (Module.finrank K (LinearMap.range (I.mkQ.comp f)) : ℝ) :=
  sec8_3_supported_proof J hJ q j N I I₀ f word bad hspan hsupp hdiag htrace ε w E hbad hsel

/-- Lemma 10.1, proof: on the path fibre the map to the fibre of `L_n → L_{n−1}` is affine with linear
part `f = f_{n,Z}`; the inverse image of a translate `a + I_n` is empty or a translate of `f⁻¹(I_n)`,
of dimension `dim C_n(Z) − dim((im f + I_n)/I_n)`. -/
theorem lem_10_1_affine_fibre {K C V : Type*} [Field K]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup V] [Module K V]
    (f : C →ₗ[K] V) (I : Submodule K V) (v₀ a : V) :
    ({x : C | f x + v₀ - a ∈ I} = ∅ ∨
      ∃ x₀ : C, f x₀ + v₀ - a ∈ I ∧
        {x : C | f x + v₀ - a ∈ I} = {x : C | x - x₀ ∈ I.comap f}) ∧
    Module.finrank K (I.comap f) =
      Module.finrank K C - Module.finrank K (LinearMap.range (I.mkQ.comp f)) :=
  lem_10_1_affine_fibre_proof f I v₀ a

/-- §10, last step: (18), (20) and (21) give `c b_n ≤ c_n(Z) ≤ dim Z − r + ∑_{m<n} κ_m`, impossible
for large `n`, since `dim Z ≤ d`, `r > 0`, `∑_{m<n} κ_m = o(b_n)` (Lemma 6.2) and `b_n → ∞`. The
threshold `N₀` comes before `Z`, `a` and the germ. -/
theorem sec10_contradiction (b κ : ℕ → ℝ) (c d : ℝ) (hc : 0 < c)
    (hbt : Tendsto b atTop atTop) (hκ : (fun n => ∑ m ∈ Ico 1 n, κ m) =o[atTop] b) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ cn dimZ r dimV dimG : ℝ, c * b n ≤ cn → dimZ ≤ d → 0 < r →
      dimG + r ≤ dimV → dimV ≤ dimZ + dimG - cn + ∑ m ∈ Ico 1 n, κ m → False :=
  sec10_contradiction_proof b κ c d hc hbt hκ

/-- Theorem B, finiteness. Fix the places `P₀` and the even depths `S` of §7.2. `Loc n` is the
simultaneous locus (2) at depth `n`, nested in `n` (truncation of the tower); `proj v` is the projection
to the factor at a place `v` of `K` above `P₀` (finitely many places). Inputs at each `n ∈ S`: if the
projection of `Loc n` to some `v` is infinite, §9.2 extracts a datum `z` (subvariety `Z`, point `a`,
germ of dimension `r > 0`); every datum satisfies Lemma 9.1 (20), Lemma 10.1 (21), `dim Z ≤ d` and
§8.3 (`c_n(Z) ≥ ε w_n − E_n`). With `b` from (7), `κ` from Lemma 6.2, `w ≫ b` (Lemma 7.1) and
`E = o(b)` ((19)), the joint projection of `Loc n` to all places above `P₀` is finite for every
sufficiently large `n`. -/
theorem thm_B_finiteness {Pts Pl : Type*} [Finite Pl] {Q : Pl → Type*} (g : ℕ) (hg : 2 ≤ g)
    (b κ w E : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (h7 : TraceFormulaAtIdentity g b) (hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : κ =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3))
    (c' ε d : ℝ) (hc' : 0 < c') (hε : 0 < ε) (hwb : ∀ᶠ n in atTop, Even n → c' * b n ≤ w n)
    (hE : E =o[atTop] b) (S : Set ℕ) (hS : S.Infinite) (hSeven : ∀ n ∈ S, Even n)
    (Loc : ℕ → Set Pts) (hnest : ∀ m n, n ≤ m → Loc m ⊆ Loc n) (proj : ∀ v, Pts → Q v)
    (Zd : ℕ → Type*) (cn dimZ r dimV dimG : ∀ n, Zd n → ℝ)
    (hextract : ∀ n ∈ S, ∀ v, (proj v '' Loc n).Infinite → Nonempty (Zd n))
    (h83 : ∀ n ∈ S, ∀ z, ε * w n - E n ≤ cn n z)
    (hdimZ : ∀ n z, dimZ n z ≤ d) (hr : ∀ n z, 0 < r n z)
    (h20 : ∀ n z, dimG n z + r n z ≤ dimV n z)
    (h21 : ∀ n z, dimV n z ≤ dimZ n z + dimG n z - cn n z + ∑ m ∈ Ico 1 n, κ m) :
    ∀ᶠ n in atTop, ((fun x v => proj v x) '' Loc n).Finite :=
  thm_B_finiteness_proof g hg b κ w E hb h7 hκ0 hκ c' ε d hc' hε hwb hE S hS hSeven Loc hnest proj Zd cn dimZ r dimV dimG hextract h83 hdimZ hr h20 h21

/-- Theorem B, combined. `Psel n` is the set of places of `K₀` selected at each large even depth `n`
(§7.2, total degree at least `⌈d₀/2⌉`, as in `sec7_2_selection`); the places `v` of `K` above `p` lie
`below v` and satisfy the fundamental identity with `e = [K : K₀]`. The geometric inputs of
`thm_B_finiteness` are required at every large even depth, for the places above the selection made
there. Then one set `P₀` has degree at least `⌈d₀/2⌉`, the places of `K` above it have total degree at
least `[K : K₀] ⌈d₀/2⌉`, and the joint projection of `Loc n` to exactly those places is finite for every
sufficiently large `n`. -/
theorem thm_B {Pts Pl PlK : Type*} [Fintype Pl] [DecidableEq Pl] [Fintype PlK] {Q : PlK → Type*}
    (g : ℕ) (hg : 2 ≤ g) (b κ w E : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (h7 : TraceFormulaAtIdentity g b) (hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : κ =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3))
    (c' ε d : ℝ) (hc' : 0 < c') (hε : 0 < ε) (hwb : ∀ᶠ n in atTop, Even n → c' * b n ≤ w n)
    (hE : E =o[atTop] b)
    (d₀ e N₀ : ℕ) (deg : Pl → ℕ) (degK : PlK → ℕ) (below : PlK → Pl)
    (hfund : ∀ q, ∑ v ∈ univ.filter (fun v => below v = q), degK v = e * deg q)
    (Psel : ℕ → Finset Pl) (hsel : ∀ n, N₀ ≤ n → Even n → ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ q ∈ Psel n, deg q)
    (Loc : ℕ → Set Pts) (hnest : ∀ m n, n ≤ m → Loc m ⊆ Loc n) (proj : ∀ v, Pts → Q v)
    (Zd : ℕ → Type*) (cn dimZ r dimV dimG : ∀ n, Zd n → ℝ)
    (hextract : ∀ n, N₀ ≤ n → Even n → ∀ v, below v ∈ Psel n →
      (proj v '' Loc n).Infinite → Nonempty (Zd n))
    (h83 : ∀ n, N₀ ≤ n → Even n → ∀ z, ε * w n - E n ≤ cn n z)
    (hdimZ : ∀ n z, dimZ n z ≤ d) (hr : ∀ n z, 0 < r n z)
    (h20 : ∀ n z, dimG n z + r n z ≤ dimV n z)
    (h21 : ∀ n z, dimV n z ≤ dimZ n z + dimG n z - cn n z + ∑ m ∈ Ico 1 n, κ m) :
    ∃ P₀ : Finset Pl, ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ q ∈ P₀, deg q ∧
      e * ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ v ∈ univ.filter (fun v => below v ∈ P₀), degK v ∧
      ∀ᶠ n in atTop,
        ((fun x (v : {v : PlK // below v ∈ P₀}) => proj v.1 x) '' Loc n).Finite :=
  thm_B_proof g hg b κ w E hb h7 hκ0 hκ c' ε d hc' hε hwb hE d₀ e N₀ deg degK below hfund Psel hsel Loc hnest proj Zd cn dimZ r dimV dimG hextract h83 hdimZ hr h20 h21

/-- Corollary: the global points map into the simultaneous locus (diagonal) and inject into its
projection (to one place, or to the places above `P₀`), which is finite; so `X(K)` is finite. -/
theorem cor_finite {XK Pts Q : Type*} (Loc : Set Pts) (diag : XK → Pts) (proj : Pts → Q)
    (hdiag : ∀ x, diag x ∈ Loc) (hinj : Function.Injective (proj ∘ diag))
    (hfin : (proj '' Loc).Finite) : Finite XK :=
  cor_finite_proof Loc diag proj hdiag hinj hfin

/-! ## Part V. Non-vacuity of the inputs -/

/-- (7) at the identity is satisfiable: for every `g ≥ 2` some nonnegative sequence satisfies it. -/
theorem nv_trace_formula (g : ℕ) (hg : 2 ≤ g) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ TraceFormulaAtIdentity g b :=
  nv_trace_formula_proof g hg

/-- (7) at the identity and at a conjugation, with `|t_n| ≤ b_n`, are jointly satisfiable. -/
theorem nv_trace_formula_conjugation (g : ℕ) (hg : 2 ≤ g) :
    ∃ b t : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ TraceFormulaAtIdentity g b ∧
      TraceFormulaAtConjugation b t ∧ ∀ n, |t n| ≤ b n :=
  nv_trace_formula_conjugation_proof g hg

end ChabautyKim
