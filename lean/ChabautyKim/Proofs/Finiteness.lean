-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import ChabautyKim.Proofs.Arithmetic
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.Filter.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Asymptotics Finset
open scoped Topology

public section

namespace ChabautyKim

theorem lem_7_1_lower_bound_proof {Δ : Type*} [Fintype Δ] (b w : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (tr : Δ → ℕ → ℝ) (scal : Finset Δ) (hscal : scal.Nonempty)
    (hw : ∀ n, Even n → w n = (Fintype.card Δ : ℝ)⁻¹ * ∑ γ, tr γ n)
    (hs : ∀ γ ∈ scal, ∀ n, Even n → tr γ n = b n)
    (ho : ∀ γ, γ ∉ scal → tr γ =o[atTop] b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, Even n → c * b n ≤ w n := by
  classical
  have hd : 0 < (Fintype.card Δ:ℝ) := by
    exact_mod_cast (card_pos.mpr hscal).trans_le (card_le_univ _)
  refine ⟨(Fintype.card Δ:ℝ)⁻¹ * (1/2), by positivity, ?_⟩
  have hsmall := IsLittleO.sum (s := univ \ scal) (A := tr)
    (fun γ hγ => ho γ (mem_sdiff.mp hγ).2)
  filter_upwards [hsmall.bound (show 0 < (1:ℝ)/2 by norm_num)] with n hn hen
  rw [Finset.sum_apply, Real.norm_eq_abs, Real.norm_of_nonneg (hb _)] at hn
  rw [hw n hen, mul_assoc, ← Finset.sum_sdiff (subset_univ scal)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_congr (s₁ := scal) (g := fun _ => b n) rfl (fun i hi => hs i hi n hen),
    sum_const, nsmul_eq_mul]
  have hcard : (1:ℝ) ≤ scal.card := by exact_mod_cast card_pos.mpr hscal
  linarith [(abs_le.mp hn).1, mul_le_mul_of_nonneg_right hcard (hb n)]

theorem eq_14_proof (D r₁ r₂ : ℕ) (b w h1 h2 : ℕ → ℝ) (t : Fin r₁ → ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (c : ℝ) (hc : 0 < c) (hwb : ∀ᶠ n in atTop, Even n → c * b n ≤ w n)
    (hEuler : ∀ n, 1 ≤ n → h1 n - h2 n = r₂ * w n + ∑ v, (w n - t v n) / 2)
    (ht : ∀ v, t v =o[atTop] b) (_h20 : ∀ n, 0 ≤ h2 n)
    (h12 : h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Even n → h1 n ≤ (((r₁ + 2 * r₂ : ℕ) : ℝ) / 2 + ε) * w n := by
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(1:ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsmall : h2 =o[atTop] b := by
    simp only [mul_assoc] at h12
    refine (h12.trans ((isBigO_refl b atTop).mul (log_saving _).isBigO)).trans_isLittleO ?_
    simpa only [mul_one] using (isBigO_refl b atTop).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr hpow)
  have hs := IsLittleO.sum (s := univ) (A := t) (fun v _ => ht v)
  have herror := hsmall.sub (hs.const_mul_left (1/2))
  filter_upwards [hwb, eventually_ge_atTop 1, herror.bound (mul_pos hε hc)] with n hw hn he hen
  have h := hEuler n hn
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hb _), Finset.sum_apply] at he
  push_cast
  linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left (hw hen) hε.le]

section Linear

open Module

variable {ι : Type*} [Fintype ι]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Intersections of an image with independent coordinate spaces have
total dimension at most the dimension of the image. -/
theorem intersection_budget (D : ι → Submodule K V) (I : Submodule K V)
    (hind : iSupIndep D) :
    ∑ i, finrank K (D i ⊓ I : Submodule K V) ≤ finrank K I := by
  classical
  let A := fun i => D i ⊓ I
  have ha : iSupIndep A := hind.mono (fun _ => inf_le_left)
  have hfin (s : Finset ι) : ∑ i ∈ s, finrank K (A i) = finrank K (⨆ i ∈ s, A i : Submodule K V) := by
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ i ∈ (∅ : Finset ι), A i) = ⊥ :=
        le_bot_iff.mp (iSup_le fun i => iSup_le fun hi => (notMem_empty i hi).elim)
      rw [sum_empty, hbot, finrank_bot]
    | @insert i s hi ih =>
      have hdis : Disjoint (A i) (⨆ j ∈ s, A j) :=
        ha.disjoint_biSup (y := (s : Set ι)) hi
      rw [sum_insert hi, ih, Finset.iSup_insert, ← Submodule.finrank_sup_add_finrank_inf_eq,
        hdis.eq_bot, finrank_bot, add_zero]
  exact (hfin univ).le.trans (Submodule.finrank_mono
    (iSup_le fun _ => iSup_le fun _ => inf_le_right))

end Linear

theorem sec7_2_selection_proof {𝕜 V T Pl : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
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
          (Module.finrank 𝕜 (Dc τ) : ℝ) - Module.finrank 𝕜 ↥(I ⊓ Dc τ)) := by
  classical
  let m := fun τ => (Module.finrank 𝕜 ↥(I ⊓ Dc τ) : ℝ)
  let good := fun τ => 1 / (4 * (d₀:ℝ)) * w ≤ (Module.finrank 𝕜 (Dc τ) : ℝ) - m τ
  let G := univ.filter good
  let F := univ.filter (fun τ => ¬ good τ)
  let P := G.image place
  have hplace (τ : T) : place τ ∈ P ↔ good τ := by
    constructor
    · intro hi
      obtain ⟨u, hu, he⟩ := mem_image.mp hi
      have hgu := (mem_filter.mp hu).2
      obtain ⟨h1,h2⟩ := hgal u τ he
      unfold good m at hgu ⊢
      rwa [h1, h2] at hgu
    · exact fun hi => mem_image_of_mem place (mem_filter.mpr ⟨mem_univ _, hi⟩)
  refine ⟨P, ?_, hplace⟩
  have hwgt : ∑ q ∈ P, deg q = G.card := by
    have heq : univ.filter (fun τ => place τ ∈ P) = G := by
      ext τ
      simp only [G, mem_filter, hplace]
    simp_rw [← hdeg, sum_card_fiberwise_eq_card_filter, heq]
  rw [hwgt, Nat.ceil_le]
  by_cases hzero : d₀ = 0
  · simp [hzero]
  have hd : 0 < (d₀:ℝ) := by positivity
  have hsum : ∑ τ, m τ ≤ (Module.finrank 𝕜 I:ℝ) := by
    have h := intersection_budget Dc I hind
    unfold m
    rw [← Nat.cast_sum, Nat.cast_le]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h
    intro τ _
    rw [inf_comm I]
  have hbad : (F.card:ℝ) * (w - δ) ≤ (Module.finrank 𝕜 I:ℝ) + w/4 := by
    calc
      _ = ∑ _τ ∈ F, (w - δ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ F, (m τ + 1/(4*(d₀:ℝ))*w) := by
        apply sum_le_sum
        intro τ hτ
        have hh := lt_of_not_ge (show ¬ good τ from (mem_filter.mp hτ).2)
        linarith [hD τ]
      _ ≤ ∑ τ, (m τ + 1/(4*(d₀:ℝ))*w) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        exact fun i _ _ => add_nonneg (Nat.cast_nonneg _) (by positivity)
      _ = (∑ τ, m τ) + w/4 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, hT]
        congr 1
        field_simp
      _ ≤ _ := add_le_add_left hsum _
  have hsplit : G.card + F.card = d₀ :=
    (card_filter_add_card_filter_not good).trans (card_univ.trans hT)
  by_contra! hlo
  have hlow : 2 * G.card < d₀ := by
    have : 2 * (G.card:ℝ) < d₀ := by linarith
    exact_mod_cast this
  have hhigh : d₀ + 1 ≤ 2 * F.card := by omega
  have hhigh' : (d₀:ℝ) + 1 ≤ 2 * (F.card:ℝ) := by exact_mod_cast hhigh
  have hpos : 0 ≤ w - δ := by nlinarith [mul_nonneg hd.le hδ, mul_nonneg hη hw.le]
  nlinarith [mul_le_mul_of_nonneg_right hhigh' hpos]

theorem sec7_2_fixed_selection_proof {Pl : Type*} [Fintype Pl] (deg : Pl → ℕ) (bound N₀ : ℕ)
    (P : ℕ → Finset Pl) (hP : ∀ n, N₀ ≤ n → Even n → bound ≤ ∑ q ∈ P n, deg q) :
    ∃ P₀ : Finset Pl, bound ≤ ∑ q ∈ P₀, deg q ∧ {n | N₀ ≤ n ∧ Even n ∧ P n = P₀}.Infinite := by
  classical
  have h : ∃ᶠ n in atTop, ∃ P₀ : Finset Pl, N₀ ≤ n ∧ Even n ∧ P n = P₀ := by
    refine (Nat.frequently_even.and_eventually (eventually_ge_atTop N₀)).mono ?_
    exact fun n hn => ⟨P n, hn.2, hn.1, rfl⟩
  obtain ⟨P₀, hp⟩ := frequently_exists.mp h
  obtain ⟨n, hn, he, hpn⟩ := hp.exists
  exact ⟨P₀, hpn ▸ hP n hn he, Nat.frequently_atTop_iff_infinite.mp hp⟩

theorem thm_B_upstairs_degree_proof {Pl PlK : Type*} [Fintype PlK] [DecidableEq Pl]
    (deg : Pl → ℕ) (degK : PlK → ℕ) (below : PlK → Pl) (e : ℕ)
    (hfund : ∀ q, ∑ v ∈ univ.filter (fun v => below v = q), degK v = e * deg q)
    (d₀ : ℕ) (P₀ : Finset Pl) (hP₀ : ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ q ∈ P₀, deg q) :
    e * ⌈(d₀ : ℝ) / 2⌉₊ ≤ ∑ v ∈ univ.filter (fun v => below v ∈ P₀), degK v := by
  rw [← sum_fiberwise_eq_sum_filter univ P₀ below degK]
  simp_rw [hfund, ← mul_sum]
  exact Nat.mul_le_mul_left e hP₀

theorem prop_8_1_proof (b w E : ℕ → ℝ) (ε c' : ℝ) (hε : 0 < ε) (hc' : 0 < c') (hb : ∀ n, 0 ≤ b n)
    (hwb : ∀ᶠ n in atTop, Even n → c' * b n ≤ w n) (hE : E =o[atTop] b) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → Even n →
      ∀ cn : ℝ, ε * w n - E n ≤ cn → c * b n ≤ cn := by
  have hp : 0 < ε * c' / 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hwb.and (hE.bound hp))
  refine ⟨ε * c' / 2, hp, N, ?_⟩
  intro n hn hen cn hcn
  obtain ⟨hw, he⟩ := hN n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hb n)] at he
  linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left (hw hen) hε.le]

theorem sec10_contradiction_proof (b κ : ℕ → ℝ) (c d : ℝ) (hc : 0 < c)
    (hbt : Tendsto b atTop atTop) (hκ : (fun n => ∑ m ∈ Ico 1 n, κ m) =o[atTop] b) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ cn dimZ r dimV dimG : ℝ, c * b n ≤ cn → dimZ ≤ d → 0 < r →
      dimG + r ≤ dimV → dimV ≤ dimZ + dimG - cn + ∑ m ∈ Ico 1 n, κ m → False := by
  have hbound : ∀ᶠ n in atTop, d < (c/2) * b n :=
    (hbt.const_mul_atTop (half_pos hc)).eventually (eventually_gt_atTop d)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound.and
    ((hbt.eventually (eventually_ge_atTop 0)).and (hκ.bound (half_pos hc))))
  refine ⟨N, ?_⟩
  intro n hn cn dimZ r dimV dimG hcn hz hr hV hQ
  obtain ⟨hd,hb,he⟩ := hN n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hb] at he
  linarith [(abs_le.mp he).2]

theorem thm_B_finiteness_proof {Pts Pl : Type*} [Finite Pl] {Q : Pl → Type*} (g : ℕ) (hg : 2 ≤ g)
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
    ∀ᶠ n in atTop, ((fun x v => proj v x) '' Loc n).Finite := by
  obtain ⟨c,hc,N,hN⟩ := prop_8_1_proof b w E ε c' hε hc' hb hwb hE
  have hbt := grade_tendsto (sec3_R_bounds_proof g hg).2.1 (lem_3_1_growth_proof g hg b hb h7).2
  have hlow := lem_6_2_sum_proof g hg b κ hb h7 hκ0 hκ
  obtain ⟨M,hM⟩ := sec10_contradiction_proof b κ c d hc hbt hlow
  obtain ⟨n, hn, hnm⟩ := hS.exists_gt (max N M)
  have hnone (z : Zd n) : False :=
    hM n (le_max_right _ _ |>.trans hnm.le) (cn n z) (dimZ n z) (r n z) (dimV n z) (dimG n z)
      (hN n (le_max_left _ _ |>.trans hnm.le) (hSeven n hn) _ (h83 n hn z))
      (hdimZ n z) (hr n z) (h20 n z) (h21 n z)
  have hfinite (v : Pl) : (proj v '' Loc n).Finite := by
    by_contra h
    exact (hextract n hn v h).elim hnone
  have hjoint : ((fun x v => proj v x) '' Loc n).Finite := by
    apply (Set.Finite.pi' (t := fun v => proj v '' Loc n) hfinite).subset
    rintro _ ⟨x,hx,rfl⟩ v
    exact ⟨x,hx,rfl⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hjoint.subset (Set.image_mono (hnest m n hm))

theorem thm_B_proof {Pts Pl PlK : Type*} [Fintype Pl] [DecidableEq Pl] [Fintype PlK] {Q : PlK → Type*}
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
        ((fun x (v : {v : PlK // below v ∈ P₀}) => proj v.1 x) '' Loc n).Finite := by
  obtain ⟨P, hp, hinf⟩ := sec7_2_fixed_selection_proof deg _ N₀ Psel hsel
  refine ⟨P, hp, thm_B_upstairs_degree_proof deg degK below e hfund d₀ P hp, ?_⟩
  let S := {n | N₀ ≤ n ∧ Even n ∧ Psel n = P}
  refine thm_B_finiteness_proof (Pl := {v : PlK // below v ∈ P}) (Q := fun v => Q v.1)
    g hg b κ w E hb h7 hκ0 hκ c' ε d hc' hε hwb hE S hinf (fun _ hn => hn.2.1)
    Loc hnest (fun v => proj v.1) Zd cn dimZ r dimV dimG ?_ ?_ hdimZ hr h20 h21
  · intro n hn v
    exact hextract n hn.1 hn.2.1 v.1 (by rw [hn.2.2]; exact v.2)
  · exact fun n hn => h83 n hn.1 hn.2.1

theorem cor_finite_proof {XK Pts Q : Type*} (Loc : Set Pts) (diag : XK → Pts) (proj : Pts → Q)
    (hdiag : ∀ x, diag x ∈ Loc) (hinj : Function.Injective (proj ∘ diag))
    (hfin : (proj '' Loc).Finite) : Finite XK := by
  apply (Set.finite_range_iff hinj).mp
  refine hfin.subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨diag x, hdiag x, rfl⟩

end ChabautyKim
