-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
import ChabautyKim.Proofs.Arithmetic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The negative logarithmic derivative multiplied by X, written after
clearing the denominator. A coefficient through degree n only depends
on coefficients through degree n, so all products can be finite. -/

open Finset PowerSeries

public section

namespace ChabautyKim

private def HasEuler (p a : PowerSeries ℝ) : Prop :=
  p * a = -X * derivative p

private lemma euler_one : HasEuler 1 0 := by
  simp [HasEuler]

private lemma euler_mul {p q a b : PowerSeries ℝ}
    (hp : HasEuler p a) (hq : HasEuler q b) : HasEuler (p*q) (a+b) := by
  unfold HasEuler at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination q * hp + p * hq

private lemma euler_pow {p a : PowerSeries ℝ} (hp : HasEuler p a) (n : ℕ) :
    HasEuler (p^n) (n * a) := by
  induction n with
  | zero => simpa using euler_one
  | succ n ih => simpa [pow_succ, add_mul] using euler_mul ih hp

private lemma euler_prod {ι : Type*} (s : Finset ι) (p a : ι → PowerSeries ℝ)
    (h : ∀ i ∈ s, HasEuler (p i) (a i)) : HasEuler (∏ i ∈ s, p i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using euler_one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact euler_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma euler_coeff {p q a b : PowerSeries ℝ} (hp : HasEuler p a)
    (hq : HasEuler q b) (hunit : constantCoeff q = 1) (n : ℕ)
    (he : X^(n+1) ∣ p - q) : coeff n a = coeff n b := by
  have hd : X^(n+1) ∣ -X * derivative (p-q) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [neg_mul, map_neg, ← pow_one (X : PowerSeries ℝ), coeff_X_pow_mul']
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le, ite_true, coeff_derivative]
      rw [X_pow_dvd_iff.mp he _ hi, zero_mul, neg_zero]
  have hmul : X^(n+1) ∣ q*(a-b) := by
    convert hd.sub (he.mul_right a) using 1
    unfold HasEuler at hp hq
    rw [map_sub]
    linear_combination hp - hq
  have hdiff := hmul.mul_left q⁻¹
  rw [← mul_assoc, PowerSeries.inv_mul_cancel q (by simp [hunit]), one_mul] at hdiff
  have ht := X_pow_dvd_iff.mp hdiff n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at ht

private noncomputable def multiples (j : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if j ∣ n then 1 else 0

private lemma multiples_mul (j : ℕ) (hj : 0 < j) :
    (1-X^j) * multiples j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [multiples, coeff_mk]
  by_cases h : j ≤ n
  · have hn : n ≠ 0 := (hj.trans_le h).ne'
    simp [h, Nat.dvd_sub_iff_left h (Nat.dvd_refl j), hn]
  · rw [ite_eq_right h, sub_zero]
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right hn, ite_eq_right (fun hd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd))]

private lemma euler_multiples (j : ℕ) (hj : 0 < j) :
    HasEuler (1-X^j) ((j:PowerSeries ℝ) * (multiples j - 1)) := by
  unfold HasEuler
  rw [map_sub, derivative_one, derivative_pow, derivative_X, mul_one, zero_sub]
  have hpow : (X:PowerSeries ℝ) ^ (j-1) * X = X ^ j := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  linear_combination (j : PowerSeries ℝ) * multiples_mul j hj - (j:PowerSeries ℝ) * hpow

private noncomputable def geometric (r : ℝ) : PowerSeries ℝ := PowerSeries.mk (r ^ ·)

private lemma geometric_mul (r : ℝ) : (1 - C r * X) * geometric r = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, ← pow_one (X:PowerSeries ℝ),
    coeff_X_pow_mul', coeff_one]
  cases n with
  | zero => simp [geometric]
  | succ n => simp [geometric, pow_succ, mul_comm]

private lemma euler_linear (r : ℝ) : HasEuler (1-C r*X) (geometric r - 1) := by
  unfold HasEuler
  rw [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X,
    smul_eq_mul, smul_eq_mul]
  linear_combination geometric_mul r

private lemma factor_quadratic (g : ℕ) (hg : 2 ≤ g) :
    (1-C (R g)*X) * (1-C (R g)⁻¹*X) = 1-C (2*(g:ℝ))*X + X^2 := by
  obtain ⟨hR, hpos, _⟩ := sec3_R_bounds_proof g hg
  have hinv : C (R g) * C (R g)⁻¹ = (1 : PowerSeries ℝ) := by
    rw [← map_mul, mul_inv_cancel₀ (by linarith : R g ≠ 0), map_one]
  rw [← hR, map_add]
  linear_combination X^2 * hinv

/-- The PBW product is given after clearing denominators to each finite
order. Its negative logarithmic derivative has the divisor sums as
coefficients. The quadratic contributes the power sums of its two roots. -/
theorem sec3_trace_of_pbw_proof (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℕ)
    (hPBW : ∀ N : ℕ, 1 ≤ N →
      (PowerSeries.X : PowerSeries ℝ) ^ (N+1) ∣
        (∏ j ∈ Icc 1 N, (1 - PowerSeries.X ^ j) ^ b j) -
          (1 - PowerSeries.C (2 * (g:ℝ)) * PowerSeries.X + PowerSeries.X ^ 2)) :
    TraceFormulaAtIdentity g (fun j => (b j : ℝ)) := by
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let A := fun j : ℕ => ((b j:ℕ) : PowerSeries ℝ) *
    ((j : PowerSeries ℝ) * (multiples j - 1))
  have hp := euler_prod (Icc 1 n) (fun j => (1-X^j)^b j) A
    (fun j hj => euler_pow (euler_multiples j (mem_Icc.mp hj).1) (b j))
  have hq := euler_mul (euler_linear (R g)) (euler_linear (R g)⁻¹)
  rw [factor_quadratic g hg] at hq
  have hc := euler_coeff hp hq (by simp) n (hPBW n hn)
  have hd : n.divisors = (Icc 1 n).filter (fun j => j ∣ n) := by
    ext j
    rw [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h.1⟩,
      fun h => ⟨h.2, hn0⟩⟩
  rw [map_sum] at hc
  simp only [geometric, map_add, map_sub, coeff_mk, coeff_one, ite_eq_right hn0, sub_zero] at hc
  rw [← hc, hd, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [A, coeff_natCast_mul, map_sub, multiples, coeff_mk, coeff_one, ite_eq_right hn0,
    sub_zero]
  split <;> ring

end ChabautyKim
