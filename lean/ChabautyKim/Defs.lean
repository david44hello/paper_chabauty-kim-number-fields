-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.Pi

/-!
# Definitions

The growth constant `R g = g + √(g² − 1)`, the partial sums `B`, equation (7) at the identity and at a
complex conjugation, and the normal words of §3.
-/

@[expose] public section

namespace ChabautyKim

open Finset

/-- §3: `R = g + √(g² − 1)`, the larger root of `t² − 2g t + 1`. -/
noncomputable def R (g : ℕ) : ℝ := (g : ℝ) + Real.sqrt ((g : ℝ) ^ 2 - 1)

/-- §1: `B(N) = ∑_{n=1}^{N} b_n`. -/
def B (b : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, b n

/-- Equation (7) of §3 at `s = 1` (trace `x = 2g`, multiplier `u = 1`, roots `R` and `R⁻¹`):
`∑_{j ∣ n} j b_j = R^n + R^{-n}` for every `n ≥ 1`, where `b_j = dim V_j`. -/
def TraceFormulaAtIdentity (g : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ j ∈ n.divisors, (j : ℝ) * b j = R g ^ n + (R g)⁻¹ ^ n

/-- Equation (7) of §3 at a complex conjugation `c` (trace `x = 0`, multiplier `u = −1`, roots `±1`),
with `t_n = tr(c | V_n)`: `n t_n = 1 + (−1)^n − ∑_{j ∣ n, j < n} j tr(c^{n/j} | V_j)`, where `c^{n/j}`
is the identity (trace `b_j`) when `n/j` is even and `c` (trace `t_j`) when `n/j` is odd. -/
def TraceFormulaAtConjugation (b t : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) * t n =
    1 + (-1 : ℝ) ^ n - ∑ j ∈ n.properDivisors, (j : ℝ) * (if Even (n / j) then b j else t j)

/-- §3: the words of length `j` in `2g` letters with no adjacent pair `x y` (the normal words, for the
letters `x = e₁`, `y = f₁`). -/
def normalWords (g j : ℕ) (x y : Fin (2 * g)) : Finset (Fin j → Fin (2 * g)) :=
  univ.filter fun w => ∀ i : Fin j, ∀ h : (i : ℕ) + 1 < j, ¬ (w i = x ∧ w ⟨(i : ℕ) + 1, h⟩ = y)

end ChabautyKim
