-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Asymptotics Finset
open scoped Topology

public section

namespace ChabautyKim

section FilteredWindow

open Module LinearMap

private theorem count_layers (n k : ℕ) :
    ∑ i ∈ range n, (i+k).choose k = (n+k).choose (k+1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_add, Nat.sum_range_add_choose]

/-- Count at most a top layers of the ordinary enveloping algebra on
k+1 generators. Truncating L+1 before adding k also covers a > L:
the smaller filtration is then zero. -/
theorem pbw_layer_bound (L a k : ℕ) :
    (L+1+k).choose (k+1) - (L+1-a+k).choose (k+1) ≤ a * (L+k)^k := by
  have hn : L+1-a ≤ L+1 := Nat.sub_le _ _
  rw [← count_layers, ← count_layers, ← sum_range_add_sum_Ico _ hn, Nat.add_sub_cancel_left]
  calc
    _ ≤ ∑ _i ∈ Ico (L+1-a) (L+1), (L+k)^k := by
      refine sum_le_sum fun i hi => (Nat.choose_le_pow _ _).trans ?_
      have := (mem_Ico.mp hi).2
      exact Nat.pow_le_pow_left (by omega) _
    _ = (L+1-(L+1-a)) * (L+k)^k := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A surjection onto the reduced quotient and injectivity of multiplication
before passage to the image order suffice. Faithfulness after reduction
is unnecessary. -/
theorem filtered_quotient_bound {K F T Q : Type*} [Field K]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    (q : F →ₗ[K] Q) (u : T →ₗ[K] F)
    (hq : Function.Surjective q) (hu : Function.Injective u) (hzero : q.comp u = 0)
    (L a k : ℕ)
    (hF : finrank K F = (L+1+k).choose (k+1))
    (hT : finrank K T = (L+1-a+k).choose (k+1)) :
    finrank K Q ≤ a * (L+k)^k := by
  have hsub : LinearMap.range u ≤ LinearMap.ker q := LinearMap.range_le_ker_iff.mpr hzero
  have hle := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hu] at hle
  have hdim := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top] at hdim
  exact le_trans (by omega) (pbw_layer_bound L a k)

/-- In the weight window the filtration cutoff is 2 D B, where D=k+1.
The resulting constant is independent of the window and of the scalar weight. -/
theorem window_degree_bound (a k B : ℕ) :
    a * (2 * (k+1) * B + k)^k ≤ (a * (2 * (k+1))^k) * (1+B)^k := by
  rw [mul_assoc a, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add _ 1 B, mul_one]; omega) _)

end FilteredWindow

section WindowEstimate

/-- The window has one fewer power than the dimension of the group. -/
theorem window_main_bound {x : ℝ} (hx : 1 ≤ x) {D : ℕ} (hD : 1 ≤ D) :
    x ^ (-(D:ℝ)/2) * (1 + Real.sqrt x * Real.log x) ^ (D-1) ≤
    x ^ (-(1:ℝ)/2) * (1 + Real.log x) ^ (D-1) := by
  have hp : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have hs : 1 ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hx (by norm_num)
  calc
    _ ≤ x ^ (-(D:ℝ)/2) * (Real.sqrt x * (1 + Real.log x)) ^ (D-1) := by
      gcongr
      linarith
    _ = _ := by
      rw [mul_pow, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1/(2:ℝ))),
        ← Real.rpow_mul hp.le, ← Real.rpow_add hp, Nat.cast_sub hD, Nat.cast_one]
      ring_nf

/-- The high-weight tail is smaller than the window bound. -/
theorem window_tail_bound {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (fun n : ℕ => Real.exp (-c * (Real.log n)^2)) =O[atTop]
      fun n => (n:ℝ) ^ (-(1:ℝ)/2) * (1 + Real.log n) ^ k := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1/c))] with n hn hlog
  change 1/c ≤ Real.log (n:ℝ) at hlog
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := (one_div_pos.mpr hc).le.trans hlog
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (le_mul_of_one_le_right (Real.rpow_nonneg hp.le _)
    (one_le_pow₀ (le_add_of_nonneg_right hl)))
  rw [Real.rpow_def_of_pos hp, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlog) hl]

theorem sec5_2_binomial_bound_proof (D a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Bw : ℝ, 0 ≤ Bw →
      (((2 * D * ⌊Bw⌋₊ + D).choose D : ℕ) : ℝ) -
          (if a ≤ 2 * D * ⌊Bw⌋₊ then (((2 * D * ⌊Bw⌋₊ - a + D).choose D : ℕ) : ℝ) else 0)
        ≤ C * (1 + Bw) ^ (D - 1) := by
  cases D with
  | zero =>
    refine ⟨1, one_pos, fun Bw _ => ?_⟩
    split <;> simp
  | succ k =>
    let C := a * (2 * (k+1))^k
    refine ⟨(C:ℝ)+1, by positivity, ?_⟩
    intro Bw hp
    let L := 2 * (k+1) * ⌊Bw⌋₊
    have heq : (if a ≤ L then (((L-a+(k+1)).choose (k+1):ℕ):ℝ) else 0) =
        ((L+1-a+k).choose (k+1):ℝ) := by
      split
      · rw [show L-a+(k+1) = L+1-a+k by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    have hx : (L+1+k).choose (k+1) ≤ C * (1 + ⌊Bw⌋₊)^k + (L+1-a+k).choose (k+1) :=
      Nat.sub_le_iff_le_add.mp ((pbw_layer_bound L a k).trans (window_degree_bound a k ⌊Bw⌋₊))
    change ((L+(k+1)).choose (k+1):ℝ) -
      (if a ≤ L then (((L-a+(k+1)).choose (k+1):ℕ):ℝ) else 0) ≤ ((C:ℝ)+1)*(1+Bw)^k
    rw [heq, show L+(k+1) = L+1+k by omega]
    calc
      _ ≤ (C:ℝ) * (1 + (⌊Bw⌋₊:ℝ))^k := by
        rw [sub_le_iff_le_add]
        exact_mod_cast hx
      _ ≤ _ := by
        have := Nat.floor_le hp
        gcongr
        linarith

theorem prop_6_1_one_operator_proof {ι : Type*} (D : ℕ) (hD : 1 ≤ D) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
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
      fun n => b n * (n : ℝ) ^ (-(1 : ℝ) / 2) * (1 + Real.log n) ^ (D - 1) := by
  have htail := ((isBigO_refl b atTop).mul (window_tail_bound hc (D-1))).const_mul_left C₂
  let main := fun n => b n * ((n:ℝ)^(-(1:ℝ)/2) * (1 + Real.log n)^(D-1))
  have hu := ((isBigO_refl main atTop).const_mul_left (|C₁| * C₃)).add htail
  simp only [main, ← mul_assoc] at hu
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) hu
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)] with n hn hn1 hlog
  change 1 ≤ Real.log (n:ℝ) at hlog
  let W := Real.sqrt n * Real.log n
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hw : 1 ≤ W := by
    unfold W
    rw [Real.sqrt_eq_rpow]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx (by norm_num)) hlog
  have hbn := hb n
  have he : ∀ l, 0 ≤ e l := fun l => (hk n l).1.trans (hk n l).2
  have hnn : 0 ≤ ∑ l ∈ supp n, m n l * k n l :=
    sum_nonneg fun l _ => mul_nonneg (hm n l) (hk n l).1
  rw [Real.norm_of_nonneg hnn, ← sum_filter_add_sum_filter_not _ (fun l => lam1 l ≤ W)]
  apply add_le_add
  · have hcoef : 0 ≤ |C₁| * b n * (n:ℝ)^(-(D:ℝ)/2) := by positivity
    have hcs : 0 ≤ C₃ := by
      have hpos : 0 < (1+W)^(D-1) := pow_pos (by linarith) _
      apply nonneg_of_mul_nonneg_left _ hpos
      exact le_trans (sum_nonneg fun i _ => mul_nonneg (he i) (hk n i).1) (h11 n hn W hw)
    calc
      _ ≤ ∑ l ∈ (supp n).filter (fun l => lam1 l ≤ W),
          (|C₁| * b n * (n:ℝ)^(-(D:ℝ)/2)) * (e l * k n l) := by
        refine sum_le_sum fun l hl => ?_
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hk n l).1
        refine (h6a n hn l (mem_filter.mp hl).1).trans ?_
        have := he l
        gcongr
        exact le_abs_self _
      _ ≤ |C₁| * b n * (n:ℝ)^(-(D:ℝ)/2) * (C₃ * (1+W)^(D-1)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h11 n hn W hw) hcoef
      _ = (|C₁| * C₃ * b n) * ((n:ℝ)^(-(D:ℝ)/2) * (1+W)^(D-1)) := by ring
      _ ≤ _ := by
        rw [mul_assoc (|C₁| * C₃ * b n)]
        exact mul_le_mul_of_nonneg_left (window_main_bound hx hD) (by positivity)
  · simp only [not_le]
    refine le_trans ?_ (h6b n hn)
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hk n l).2 (hm n l)

end WindowEstimate

end ChabautyKim
