-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Asymptotics Finset
open scoped Topology

public section

namespace ChabautyKim

section GradeGrowth

variable {b e : ℕ → ℝ} {R : ℝ}

/-- Proper divisor terms in the trace recurrence are exponentially smaller
than the leading contribution, independently of the operator. -/
theorem proper_divisor_error (hR : 1 < R) (hn : 0 ≤ b)
    (htrace : ∀ n : ℕ, 0 < n → n * b n = R ^ n + R⁻¹ ^ n -
      ∑ j ∈ n.properDivisors, (j : ℝ) * b j) :
    (fun n : ℕ => ∑ j ∈ n.properDivisors, (j : ℝ) * b j) =o[atTop] fun n => R ^ n := by
  have hp : 0 < R := by linarith
  have hi : R⁻¹ < R := (inv_lt_one_of_one_lt₀ hR).trans hR
  have hroot : 1 < Real.sqrt R := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg R]
  have hs : Real.sqrt R < R := by
    nlinarith [Real.sq_sqrt hp.le]
  have hub (j : ℕ) : (j : ℝ) * b j ≤ 2 * R ^ j := by
    rcases j.eq_zero_or_pos with hj | hj
    · simp [hj]
    rw [htrace j hj]
    have hsum : 0 ≤ ∑ i ∈ j.properDivisors, (i : ℝ) * b i :=
      sum_nonneg fun i _ => mul_nonneg (by positivity) (hn i)
    linarith [pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi.le j]
  have hrem : (fun n : ℕ => ∑ j ∈ n.properDivisors, (j : ℝ) * b j) =o[atTop]
      fun n => R ^ n := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 2 ?_)
      (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt 1
        (show ‖Real.sqrt R‖ < R by rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _) ]))
    filter_upwards with n
    have hsum : 0 ≤ ∑ j ∈ n.properDivisors, (j : ℝ) * b j :=
      sum_nonneg fun j _ => mul_nonneg (by positivity) (hn j)
    rw [Real.norm_of_nonneg hsum, Real.norm_of_nonneg (by positivity), pow_one]
    calc
      _ ≤ ∑ _j ∈ n.properDivisors, 2 * Real.sqrt R ^ n := by
        refine sum_le_sum fun j hj => (hub j).trans ?_
        obtain ⟨⟨q, hq⟩, hjn⟩ := Nat.mem_properDivisors.mp hj
        have hq2 : 2 ≤ q := by
          by_contra! h
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl <;> simp [hq] at hjn
        have h2 : 2 * j ≤ n := by
          rw [hq, mul_comm 2]
          exact Nat.mul_le_mul_left j hq2
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc
          R ^ j = (Real.sqrt R) ^ (2 * j) := by rw [pow_mul, Real.sq_sqrt hp.le]
          _ ≤ _ := pow_le_pow_right₀ hroot.le h2
      _ = 2 * ((n.properDivisors.card : ℝ) * Real.sqrt R ^ n) := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hc : n.properDivisors.card ≤ n :=
          (card_le_card Nat.properDivisors_subset_divisors).trans (Nat.card_divisors_le_self _)
        gcongr
  exact hrem

/-- With nonnegative grades, the identity specialization of the trace recurrence
already determines the leading term of the dimension. -/
theorem grade_equivalent_of_trace (hR : 1 < R) (hn : 0 ≤ b)
    (htrace : ∀ n : ℕ, 0 < n → n * b n = R ^ n + R⁻¹ ^ n -
      ∑ j ∈ n.properDivisors, (j : ℝ) * b j) :
    b ~[atTop] fun n => R ^ n / (n : ℝ) := by
  have hp : 0 < R := by linarith
  have hi : R⁻¹ < R := (inv_lt_one_of_one_lt₀ hR).trans hR
  have hrem := proper_divisor_error hR hn htrace
  have hinv := (isLittleO_pow_pow_of_lt_left (inv_nonneg.mpr hp.le) hi).tendsto_div_nhds_zero
  apply isEquivalent_of_tendsto_one
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).add (hinv.sub hrem.tendsto_div_nhds_zero)
  rw [sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
  rw [Pi.div_apply, div_div_eq_mul_div, mul_comm (b n), htrace n hn', sub_div, add_div,
    div_self (pow_ne_zero _ hp.ne')]
  ring

/-- The uniform exponential saving on one of at most d blocks absorbs
the linear cost of comparing with the current grade. -/
theorem block_decay {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * q ^ ((n-1)/d)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n-1)/d) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Nat.add_sub_cancel] using Nat.tendsto_div_const_atTop hd.ne'
  have hl := (((tendsto_self_mul_const_pow_of_lt_one hq hq').add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq')).const_mul (d : ℝ)).comp ht
  rw [add_zero, mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards with n using by positivity
  · filter_upwards with n
    simp only [Function.comp_apply]
    have h : n ≤ d * ((n-1)/d + 1) := by have := Nat.lt_mul_div_succ (n-1) hd; omega
    have hh : (n:ℝ) ≤ (d:ℝ) * (↑((n-1)/d) + 1 : ℝ) := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hq _)).trans_eq (by ring)

/-- The exceptional-word bound in the supported-bracket argument is
uniform in the number of competitors, even when that number varies. -/
theorem block_loss {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hR : 0 < R) (hb : b ~[atTop] fun n => R ^ n / (n : ℝ))
    (s : ℕ → ℕ) (hs : ∀ᶠ n in atTop, 0 < s n ∧ s n ≤ d) :
    (fun n : ℕ => R ^ (n-1) * q ^ ((n-1) / s n)) =o[atTop] b := by
  apply IsLittleO.trans_isBigO _ hb.symm.isBigO
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have ht := (block_decay hd hq hq').div_const R
    rw [zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards with n using by positivity
    · filter_upwards [hs, eventually_gt_atTop (0:ℕ)] with n hsn hn
      have he : (n-1)/d ≤ (n-1)/s n := Nat.div_le_div_left hsn.2 hsn.1
      have hpow := pow_le_pow_of_le_one hq hq'.le he
      rw [div_div_eq_mul_div, show R ^ n = R ^ (n-1) * R by
          rw [← pow_succ, Nat.sub_add_cancel hn]]
      calc
        _ = (n:ℝ) * q ^ ((n-1)/s n) / R := by field_simp
        _ ≤ _ := by gcongr
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => absurd h (by positivity)

/-- Identity trace on the full divisor sum. Removing the last term
recovers the proper-divisor recurrence without a sign convention. -/
theorem growth_from_divisors (hR : 1 < R) (hn : 0 ≤ b)
    (htrace : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ n.divisors, (j : ℝ) * b j =
      R ^ n + R⁻¹ ^ n) :
    (b ~[atTop] fun n => R ^ n / (n : ℝ)) ∧
      ∀ n : ℕ, (n : ℝ) * b n ≤ R ^ n + R⁻¹ ^ n := by
  have hrec : ∀ n : ℕ, 0 < n → (n : ℝ) * b n = R ^ n + R⁻¹ ^ n -
      ∑ j ∈ n.properDivisors, (j : ℝ) * b j := by
    intro n hp
    have h := htrace n hp
    rw [← Nat.insert_self_properDivisors hp.ne', sum_insert Nat.self_notMem_properDivisors] at h
    exact eq_sub_iff_add_eq.mpr h
  refine ⟨grade_equivalent_of_trace hR hn hrec, fun n => ?_⟩
  rcases n.eq_zero_or_pos with hz | hp
  · simp [hz]
  rw [hrec _ hp]
  exact sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (by positivity) (hn j))

/-- Both Hodge and exceptional-word bases are below the surface growth
base, including at genus two. -/
theorem surface_gaps {g : ℕ} (hg : 2 ≤ g) :
    (1 : ℝ) < g ∧ (g : ℝ) ≤ 2 * g - 1 ∧
      2 * (g:ℝ) - 1 < (g:ℝ) + Real.sqrt ((g:ℝ)^2 - 1) := by
  have h : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hpos : 0 ≤ (g:ℝ)^2 - 1 := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hx := Real.sq_sqrt hpos
  have hn := Real.sqrt_nonneg ((g:ℝ)^2 - 1)
  by_contra! hle
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (g:ℝ) - 1 +
    Real.sqrt ((g:ℝ)^2 - 1) by linarith)]

/-- The surface growth law forces divergence, even with the factor of n in
the denominator. -/
theorem grade_tendsto (hR : 1 < R)
    (hb : b ~[atTop] fun n => R ^ n / (n : ℝ)) : Tendsto b atTop atTop := by
  apply hb.symm.tendsto_atTop
  have hp : 0 < R := by linarith
  have h : Tendsto (fun n : ℕ => (n : ℝ) / R ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hR
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact div_pos (by exact_mod_cast hn) (pow_pos hp _)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

/-- The ratio of successive grades converges to the exponential base. -/
theorem grade_ratio (hR : 1 < R)
    (hb : b ~[atTop] fun n => R ^ n / (n : ℝ)) :
    Tendsto (fun n => b (n+1) / b n) atTop (𝓝 R) := by
  apply ((hb.comp_tendsto (tendsto_add_atTop_nat 1)).div hb).symm.tendsto_nhds
  have hp : 0 < R := by linarith
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul R
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- For an eventually expanding positive sequence the preceding grades
together cost at most a constant multiple of the last grade. -/
theorem sum_before_isBigO (hn : 0 ≤ b) (ht : Tendsto b atTop atTop) (hR : 1 < R)
    (hr : Tendsto (fun n => b (n+1) / b n) atTop (𝓝 R)) :
    (fun n => ∑ i ∈ range n, b i) =O[atTop] b := by
  obtain ⟨r, h1, h2⟩ := exists_between hR
  have hd : 0 < r - 1 := sub_pos.mpr h1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hr.eventually (lt_mem_nhds h2)).and (ht.eventually (eventually_gt_atTop 0)))
  have hstep : ∀ n ≥ N, (r - 1) * (∑ i ∈ range n, b i) ≤
      (r - 1) * (∑ i ∈ range N, b i) + b n := by
    intro n hle
    induction n, hle using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (hn _)
    | succ n hle ih =>
      have hh := (lt_div_iff₀ (hN n hle).2).mp (hN n hle).1
      rw [sum_range_succ, mul_add]
      linarith
  refine IsBigO.of_bound (2 / (r - 1)) ?_
  filter_upwards [eventually_ge_atTop N,
      ht.eventually (eventually_ge_atTop ((r - 1) * (∑ i ∈ range N, b i)))] with n hle hbn
  rw [Real.norm_of_nonneg (sum_nonneg fun i _ => hn i), Real.norm_of_nonneg (hn n),
      div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith [hstep n hle]

/-- Lower-level errors negligible grade by grade are negligible even
after summation, relative to the single current grade. -/
theorem sum_before_isLittleO (hn : 0 ≤ b) (hR : 1 < R)
    (hb : b ~[atTop] fun n => R ^ n / (n : ℝ)) (he : e =o[atTop] b) :
    (fun n => ∑ i ∈ range n, e i) =o[atTop] b := by
  have ht := grade_tendsto hR hb
  have hsum : Tendsto (fun n => ∑ i ∈ range n, b i) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine tendsto_atTop_mono (fun n => ?_) ht
    rw [sum_range_succ]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => hn i)
  exact (he.sum_range hn hsum).trans_isBigO (sum_before_isBigO hn ht hR (grade_ratio hR hb))

/-- The polynomial losses in the local invariant-space estimate are
absorbed by the gap between the bases. -/
theorem poly_geom_isLittleO (k : ℕ) {g : ℝ} (hg : ‖g‖ < R)
    (hb : b ~[atTop] fun n => R ^ n / (n : ℝ)) :
    (fun n : ℕ => (n : ℝ) ^ k * g ^ n) =o[atTop] b := by
  apply IsLittleO.trans_isBigO _ hb.symm.isBigO
  have hR := (norm_nonneg _).trans_lt hg
  apply (isLittleO_iff_tendsto' ?_).mpr
  · refine (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (k+1) hg).tendsto_div_nhds_zero.congr ?_
    intro n
    rw [div_div_eq_mul_div, pow_succ]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => absurd h (by positivity)

/-- Lemma 6.2, passing from a power saving in one degree to a bound on
all preceding degrees. No condition is needed on the value in degree zero. -/
theorem lower_level_error (hn : 0 ≤ b) (hR : 1 < R)
    (hb : b ~[atTop] fun n => R ^ n / (n : ℝ))
    (he : e =O[atTop] fun n => b n * (n : ℝ) ^ (-(1:ℝ)/3)) :
    (fun n => ∑ i ∈ Ico 1 n, e i) =o[atTop] b := by
  have hpow : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(1:ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  have herr : e =o[atTop] b := by
    refine he.trans_isLittleO ?_
    simpa only [mul_one] using (isBigO_refl b atTop).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr hpow)
  have hzero : (fun _ : ℕ => e 0) =o[atTop] b :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp (grade_tendsto hR hb)))
  refine ((sum_before_isLittleO hn hR hb herr).sub hzero).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn'
  rw [← sum_range_add_sum_Ico e hn', sum_range_one]
  ring

/-- The supported-bracket loss of (19) with the surface root. -/
theorem bracket_error {g s : ℕ} (hg : 2 ≤ g) (hs : 1 ≤ s)
    (hR : R = (g:ℝ) + Real.sqrt ((g:ℝ)^2 - 1))
    (hb : b ~[atTop] fun n => R ^ n / (n : ℝ)) :
    (fun n : ℕ => R ^ (n-1) * ((2 * (g:ℝ) - 1) / R) ^ ((n-1) / s)) =o[atTop] b := by
  obtain ⟨h1,h2,h3⟩ := surface_gaps hg
  rw [← hR] at h3
  have hp : 0 < R := by linarith
  exact block_loss hs (div_nonneg (by linarith) hp.le) ((div_lt_one hp).mpr h3)
    hp hb (fun _ => s) (Eventually.of_forall fun _ => ⟨hs, le_rfl⟩)

end GradeGrowth

section DimensionBounds

variable {b f : ℕ → ℝ} {c : ℝ}

private lemma sum_grades_eq (u : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, u n = ∑ i ∈ range N, u (i + 1) := by
  have hi : Icc 1 N = Ico 1 (N+1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm 1]

/-- The cumulative dimension tends to infinity when the single grade does. -/
theorem total_tendsto (hn : 0 ≤ b) (ht : Tendsto b atTop atTop) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, b n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact single_le_sum (f := b) (fun i _ => hn i) (mem_Icc.mpr ⟨hN, le_rfl⟩)

/-- Weighted summation starting at one. A negligible error per grade
remains negligible after summation relative to the total dimension. -/
theorem sum_grade_error (hn : 0 ≤ b) (ht : Tendsto b atTop atTop)
    (hf : f =o[atTop] b) :
    (fun N => ∑ n ∈ Icc 1 N, f n) =o[atTop] fun N => ∑ n ∈ Icc 1 N, b n := by
  have hs := total_tendsto hn ht
  simp_rw [sum_grades_eq] at hs ⊢
  exact (hf.comp_tendsto (tendsto_add_atTop_nat 1)).sum_range (fun n => hn (n+1)) hs

theorem sum_grade_main (hn : 0 ≤ b) (ht : Tendsto b atTop atTop)
    (hf : (fun n => f n - c * b n) =o[atTop] b) :
    (fun N => (∑ n ∈ Icc 1 N, f n) - c * ∑ n ∈ Icc 1 N, b n) =o[atTop]
      fun N => ∑ n ∈ Icc 1 N, b n := by
  simpa only [sum_sub_distrib, mul_sum] using sum_grade_error hn ht hf

/-- The two main terms are separated by a positive multiple of the
cumulative grade. The global dimension only needs an upper bound. -/
theorem dimension_comparison {d : ℝ} {S L H D : ℕ → ℝ}
    (hd : 0 < d) (hn : 0 ≤ b) (ht : Tendsto b atTop atTop)
    (hh : (fun n => H n - d / 2 * b n) =o[atTop] b)
    (hl : (fun n => D n - d * b n) =o[atTop] b)
    (hs : ∀ᶠ N in atTop, S N ≤ ∑ n ∈ Icc 1 N, H n)
    (he : ∀ᶠ N in atTop, L N = ∑ n ∈ Icc 1 N, D n) :
    ((fun N => (∑ n ∈ Icc 1 N, H n) - d / 2 * ∑ n ∈ Icc 1 N, b n) =o[atTop]
         fun N => ∑ n ∈ Icc 1 N, b n) ∧
    ((fun N => L N - d * ∑ n ∈ Icc 1 N, b n) =o[atTop] fun N => ∑ n ∈ Icc 1 N, b n) ∧
    ∀ᶠ N in atTop, S N < L N := by
  have hH := sum_grade_main hn ht hh
  have hL : (fun N => L N - d * ∑ n ∈ Icc 1 N, b n) =o[atTop]
      fun N => ∑ n ∈ Icc 1 N, b n := by
    refine (sum_grade_main hn ht hl).congr' ?_ EventuallyEq.rfl
    filter_upwards [he] with N heN using by rw [heN]
  refine ⟨hH, hL, ?_⟩
  filter_upwards [hs, (total_tendsto hn ht).eventually (eventually_gt_atTop 0),
    (hH.sub hL).bound (show 0 < d/4 by linarith)] with N hSN hpos hbound
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos.le] at hbound
  linarith [(abs_le.mp hbound).2, mul_pos hd hpos]

end DimensionBounds

section Traces

theorem sec3_R_bounds_proof (g : ℕ) (hg : 2 ≤ g) :
    R g + (R g)⁻¹ = 2 * g ∧ 1 < R g ∧ (g : ℝ) < R g ∧ 2 * (g : ℝ) - 1 < R g := by
  obtain ⟨h1, h2, h3⟩ := surface_gaps hg
  change 2 * (g:ℝ) - 1 < R g at h3
  have h4 := h2.trans_lt h3
  have hp : 0 < R g := by linarith
  refine ⟨?_, h1.trans h4, h4, h3⟩
  have hs := Real.sq_sqrt (show 0 ≤ (g:ℝ)^2 - 1 by nlinarith)
  have hi : (R g)⁻¹ = (g:ℝ) - Real.sqrt ((g:ℝ)^2 - 1) := by
    rw [inv_eq_one_div, div_eq_iff hp.ne']
    unfold R
    nlinarith
  rw [hi]
  unfold R
  ring

theorem lem_3_1_growth_proof (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) :
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * b n ≤ R g ^ n + (R g)⁻¹ ^ n) ∧
      b ~[atTop] fun n => R g ^ n / (n : ℝ) := by
  obtain ⟨he, hu⟩ := growth_from_divisors (b := b) (sec3_R_bounds_proof g hg).2.1 hb h7
  exact ⟨fun n _ => hu n, he⟩

theorem trace_isLittleO_proof (g : ℕ) (hg : 2 ≤ g) (b t : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < R g)
    (ht : ∀ n : ℕ, 1 ≤ n →
      |(n : ℝ) * t n| ≤ 2 * ρ ^ n + ∑ j ∈ n.properDivisors, (j : ℝ) * b j) :
    t =o[atTop] b := by
  have hR := (sec3_R_bounds_proof g hg).2.1
  have he := (lem_3_1_growth_proof g hg b hb h7).2
  have hp : 0 < R g := by linarith
  have hr := proper_divisor_error (b := b) hR hb (by
    intro n hn
    have h := h7 n hn
    rw [← Nat.insert_self_properDivisors hn.ne', sum_insert Nat.self_notMem_properDivisors] at h
    exact eq_sub_iff_add_eq.mpr h)
  have hdom := ((isLittleO_pow_pow_of_lt_left hρ0 hρ).const_mul_left 2).add hr
  have ht' : (fun n : ℕ => (n:ℝ) * t n) =o[atTop] fun n => R g ^ n := by
    refine IsBigO.trans_isLittleO (IsBigO.of_norm_eventuallyLE ?_) hdom
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.norm_eq_abs _).le.trans (ht n hn)
  refine IsLittleO.trans_isBigO ?_ he.symm.isBigO
  apply (isLittleO_iff_tendsto' ?_).mpr
  · exact ht'.tendsto_div_nhds_zero.congr fun n => by rw [div_div_eq_mul_div, mul_comm]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fun h => absurd h (by positivity)

theorem lem_6_2_sum_proof (g : ℕ) (hg : 2 ≤ g) (b κ : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) (_hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : κ =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3)) :
    (fun n => ∑ m ∈ Ico 1 n, κ m) =o[atTop] b := by
  exact lower_level_error hb (sec3_R_bounds_proof g hg).2.1
    (lem_3_1_growth_proof g hg b hb h7).2 hκ

theorem eq_19_proof (g s : ℕ) (hg : 2 ≤ g) (hs : 1 ≤ s) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) :
    (fun n => R g ^ (n - 1) * ((2 * (g : ℝ) - 1) / R g) ^ ((n - 1) / s)) =o[atTop] b := by
  exact bracket_error hg hs rfl (lem_3_1_growth_proof g hg b hb h7).2

end Traces

section GlobalEstimates

/-- With a fixed exponent, the logarithmic factor costs less than
a sixth of a power, leaving the saving used for the lower levels. -/
theorem log_saving (k : ℕ) :
    (fun n : ℕ => (n:ℝ) ^ (-(1:ℝ)/2) * (1 + Real.log n) ^ k) =o[atTop]
    (fun n => (n:ℝ) ^ (-(1:ℝ)/3)) := by
  have hlog : (fun n : ℕ => (1 + Real.log n) ^ k) =O[atTop]
      (fun n => Real.log n ^ (k:ℝ)) := by
    refine IsBigO.of_bound (2^k) ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n hn
    change 1 ≤ Real.log (n:ℝ) at hn
    have hp : 0 ≤ Real.log (n:ℝ) := by linarith
    rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← mul_pow]
    gcongr
    linarith
  have hsmall := hlog.trans_isLittleO
    ((isLittleO_log_rpow_rpow_atTop (k:ℝ) (show 0 < (1:ℝ)/6 by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop)
  refine ((isBigO_refl (fun n : ℕ => (n:ℝ) ^ (-(1:ℝ)/2)) atTop).mul_isLittleO
    hsmall).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_add (show (0:ℝ) < n by exact_mod_cast hn)]
  norm_num

private theorem combine_saving {D : ℕ} {b u : ℕ → ℝ}
    (h : u =O[atTop] fun n => b n * (n:ℝ) ^ (-(1:ℝ)/2) * (1 + Real.log n)^(D-1)) :
    u =O[atTop] fun n => b n * (n:ℝ) ^ (-(1:ℝ)/3) := by
  simp only [mul_assoc] at h
  exact h.trans ((isBigO_refl b atTop).mul (log_saving _).isBigO)

private theorem small_cohomology {D : ℕ} {b u : ℕ → ℝ}
    (h : u =O[atTop] fun n => b n * (n:ℝ) ^ (-(1:ℝ)/2) * (1 + Real.log n)^(D-1)) :
    u =o[atTop] b := by
  have hpow : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(1:ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  refine (combine_saving h).trans_isLittleO ?_
  simpa only [mul_one] using (isBigO_refl b atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr hpow)

theorem prop_6_1_proof (D : ℕ) (b h2 : ℕ → ℝ) (_hb : ∀ n, 0 ≤ b n) (h20 : ∀ n, 0 ≤ h2 n)
    (r : ℕ) (nul : Fin r → ℕ → ℝ) (h10 : ∀ n, h2 n ≤ ∑ i, nul i n)
    (hnul : ∀ i, nul i =O[atTop]
      fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    (h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) ∧
      h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hsum := IsBigO.sum (s := univ) (A := nul) (fun i _ => hnul i)
  have hu : h2 =O[atTop] fun n => b n * (n:ℝ) ^ (-(1:ℝ)/2) * (1 + Real.log n)^(D-1) := by
    refine (IsBigO.of_norm_le ?_).trans hsum
    intro n
    rw [Real.norm_of_nonneg (h20 _), Finset.sum_apply]
    exact h10 n
  exact ⟨hu, combine_saving hu⟩

private theorem conjugation_small {g : ℕ} (hg : 2 ≤ g)
    {b t : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (h7 : TraceFormulaAtIdentity g b)
    (h7c : TraceFormulaAtConjugation b t) (htb : ∀ n, |t n| ≤ b n) :
    t =o[atTop] b := by
  apply trace_isLittleO_proof g hg b t hb h7 1 zero_le_one (sec3_R_bounds_proof g hg).2.1
  intro n hn
  rw [h7c n hn]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    norm_num [abs_pow]
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg j)
    split
    · exact (abs_of_nonneg (hb j)).le
    · exact htb j

private theorem euler_error {D r₁ r₂ : ℕ} {b w h1 h2 : ℕ → ℝ} {t : Fin r₁ → ℕ → ℝ}
    (hEuler : ∀ n, 1 ≤ n → h1 n - h2 n = r₂ * w n + ∑ v, (w n - t v n) / 2)
    (ht : ∀ v, t v =o[atTop] b)
    (h12 : h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    (fun n => h1 n - ((r₁ + 2 * r₂ : ℕ) : ℝ) / 2 * w n) =o[atTop] b := by
  have hs := IsLittleO.sum (s := univ) (A := t) (fun v _ => ht v)
  refine ((small_cohomology h12).sub (hs.const_mul_left (1/2))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := hEuler n hn
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Finset.sum_apply]
  push_cast
  linarith

theorem eq_13_proof (g D r₁ r₂ : ℕ) (hg : 2 ≤ g) (b h1 h2 : ℕ → ℝ) (t : Fin r₁ → ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (h7 : TraceFormulaAtIdentity g b)
    (h7c : ∀ v, TraceFormulaAtConjugation b (t v)) (htb : ∀ v n, |t v n| ≤ b n)
    (hEuler : ∀ n, 1 ≤ n → h1 n - h2 n = r₂ * b n + ∑ v, (b n - t v n) / 2)
    (_h20 : ∀ n, 0 ≤ h2 n)
    (h12 : h2 =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1)) :
    (fun n => h1 n - ((r₁ + 2 * r₂ : ℕ) : ℝ) / 2 * b n) =o[atTop] b := by
  exact euler_error hEuler (fun v => conjugation_small hg hb h7 (h7c v) (htb v)) h12

theorem lem_6_2_kernel_proof (g D : ℕ) (hg : 2 ≤ g) (b κ h2d loc : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (h7 : TraceFormulaAtIdentity g b) (hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : ∀ n, κ n ≤ h2d n + loc n) (_h2d0 : ∀ n, 0 ≤ h2d n) (_hloc0 : ∀ n, 0 ≤ loc n)
    (h12 : h2d =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1))
    (hloc : loc =O[atTop] fun n => (n : ℝ) ^ 2 * (g : ℝ) ^ n) :
    κ =O[atTop] fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hgR := (sec3_R_bounds_proof g hg).2.2.1
  have hbg := (lem_3_1_growth_proof g hg b hb h7).2
  have hpoly := poly_geom_isLittleO 3
    (show ‖(g:ℝ)‖ < R g by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]) hbg
  have hloc' : loc =O[atTop] fun n => b n * (n:ℝ) ^ (-(1:ℝ)/3) := by
    refine hloc.trans (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [eventually_ge_atTop 1, hpoly.bound one_pos] with n hn he
    have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp' : 0 < (n:ℝ) := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hb _), one_mul] at he
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ b n * (n:ℝ) ^ (-(1:ℝ)) := by
        rw [Real.rpow_neg hp'.le, Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ hp']
        exact le_trans (by ring_nf; exact le_rfl) he
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)) (hb n)
  refine (IsBigO.of_norm_le ?_).trans ((combine_saving h12).add hloc')
  intro n
  rw [Real.norm_of_nonneg (hκ0 n)]
  exact hκ n

theorem thm_A_proof (g D r₁ r₂ : ℕ) (hg : 2 ≤ g) (hd : 1 ≤ r₁ + 2 * r₂)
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
      ∀ᶠ N in atTop, dimS N < dimL N := by
  let d := ((r₁ + 2 * r₂ : ℕ) : ℝ)
  have hdp : 0 < d := by unfold d; exact_mod_cast (show 0 < r₁ + 2 * r₂ from hd)
  have hgrade := (lem_3_1_growth_proof g hg b hb h7).2
  have ht := grade_tendsto (sec3_R_bounds_proof g hg).2.1 hgrade
  have hh := eq_13_proof g D r₁ r₂ hg b h1 h2 t hb h7 h7c htb hEuler h20 h12
  have hf' : f =o[atTop] b := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound (g := fun n : ℕ => (g:ℝ)^n) d ?_) ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (hf n hn).1, Real.norm_of_nonneg (by positivity)]
      exact (hf n hn).2
    · have hgR := (sec3_R_bounds_proof g hg).2.2.1
      simpa using poly_geom_isLittleO 0
        (show ‖(g:ℝ)‖ < R g by rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]) hgrade
  have hl : (fun n => (d * b n - f n) - d * b n) =o[atTop] b := by
    refine hf'.neg_left.congr_left fun n => by ring
  obtain ⟨hG,hL',hstrict⟩ := dimension_comparison (S := dimS) (L := dimL) (H := h1)
    (D := fun n => d * b n - f n) hdp hb ht hh hl (Eventually.of_forall hS) (Eventually.of_forall hL)
  have hpos : ∀ᶠ N in atTop, 0 < B b N := (total_tendsto hb ht).eventually (eventually_gt_atTop 0)
  refine ⟨?_, ?_, hstrict⟩
  · intro ε hε
    filter_upwards [hpos, hG.bound hε] with N hN he
    change ‖(∑ n ∈ Icc 1 N, h1 n) - d / 2 * B b N‖ ≤ ε * ‖B b N‖ at he
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hN.le] at he
    change dimS N ≤ (d / 2 + ε) * B b N
    linarith [(abs_le.mp he).2, hS N]
  · have hlim := hL'.tendsto_div_nhds_zero.add_const d
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [hpos] with N hN
    change (dimL N - d * B b N) / B b N + d = dimL N / B b N
    field_simp
    ring

end GlobalEstimates

end ChabautyKim
