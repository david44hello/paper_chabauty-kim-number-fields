-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Normal words and non-vacuity of the trace formulas

Proofs of `lem_3_1_normal_word_count`, `nv_trace_formula` and `nv_trace_formula_conjugation`.
-/

public section

namespace ChabautyKim

open Finset

/-! ## Basic facts about `R g` -/

/-- For `g ≥ 2`: `R ≥ 37/10`, `0 < R⁻¹ ≤ 1`, `R + R⁻¹ = 2g`, `R R⁻¹ = 1`. -/
theorem R_facts (g : ℕ) (hg : 2 ≤ g) :
    37 / 10 ≤ R g ∧ 0 < (R g)⁻¹ ∧ (R g)⁻¹ ≤ 1 ∧ R g + (R g)⁻¹ = 2 * g ∧
      R g * (R g)⁻¹ = 1 := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  set s := Real.sqrt ((g : ℝ) ^ 2 - 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (g : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs17 : 17 / 10 ≤ s := by nlinarith
  have hRdef : R g = g + s := rfl
  have hprod : R g * (g - s) = 1 := by rw [hRdef]; nlinarith
  have hinv : (R g)⁻¹ = g - s := inv_eq_of_mul_eq_one_right hprod
  have hR : 37 / 10 ≤ R g := by rw [hRdef]; linarith
  have hRpos : 0 < R g := by linarith
  refine ⟨hR, inv_pos.2 hRpos, inv_le_one_of_one_le₀ (by linarith), ?_, ?_⟩
  · rw [hinv, hRdef]; ring
  · exact mul_inv_cancel₀ hRpos.ne'

/-! ## Normal words -/

section Words

variable {g : ℕ} {x y : Fin (2 * g)}

theorem mem_normalWords_iff {j : ℕ} (w : Fin j → Fin (2 * g)) :
    w ∈ normalWords g j x y ↔
      ∀ i : Fin j, ∀ h : (i : ℕ) + 1 < j, ¬ (w i = x ∧ w ⟨(i : ℕ) + 1, h⟩ = y) := by
  unfold normalWords
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem cons_mk_zero {α : Type*} {k : ℕ} (c : α) (u : Fin k → α) (h : 0 < k + 1) :
    (Fin.cons c u : Fin (k + 1) → α) ⟨0, h⟩ = c := by
  rw [Fin.zero_eta, Fin.cons_zero]

theorem cons_mk_succ {α : Type*} {k i : ℕ} (c : α) (u : Fin k → α) (h : i + 1 < k + 1) :
    (Fin.cons c u : Fin (k + 1) → α) ⟨i + 1, h⟩ = u ⟨i, by omega⟩ := by
  have : (⟨i + 1, h⟩ : Fin (k + 1)) = Fin.succ ⟨i, by omega⟩ := rfl
  rw [this, Fin.cons_succ]

theorem cons_mem_normalWords {k : ℕ} (c : Fin (2 * g)) (u : Fin k → Fin (2 * g)) :
    (Fin.cons c u : Fin (k + 1) → Fin (2 * g)) ∈ normalWords g (k + 1) x y ↔
      (∀ h : 0 < k, ¬ (c = x ∧ u ⟨0, h⟩ = y)) ∧ u ∈ normalWords g k x y := by
  rw [mem_normalWords_iff, mem_normalWords_iff]
  constructor
  · intro H
    refine ⟨fun h hc => ?_, fun i h hc => ?_⟩
    · have H0 := H ⟨0, by omega⟩ (by simp only; omega)
      rw [cons_mk_zero, cons_mk_succ] at H0
      exact H0 hc
    · have H1 := H ⟨(i : ℕ) + 1, by omega⟩ (by simp only; omega)
      rw [cons_mk_succ, cons_mk_succ] at H1
      exact H1 hc
  · rintro ⟨H0, H1⟩ ⟨i, hi⟩ h hc
    rcases i with _ | i
    · rw [cons_mk_zero, cons_mk_succ] at hc
      exact H0 (by simp only at h; omega) hc
    · rw [cons_mk_succ, cons_mk_succ] at hc
      exact H1 ⟨i, by omega⟩ (by simp only at h ⊢; omega) hc

/-- Words of length `j + 2`: first letter and a normal word of length `j + 1`, not starting a
forbidden pair. -/
theorem card_normalWords_succ_succ (j : ℕ) :
    (normalWords g (j + 2) x y).card =
      ((univ ×ˢ normalWords g (j + 1) x y).filter
        (fun p : Fin (2 * g) × (Fin (j + 1) → Fin (2 * g)) => ¬ (p.1 = x ∧ p.2 0 = y))).card := by
  refine Finset.card_bij' (fun w _ => (w 0, Fin.tail w))
    (fun p _ => (Fin.cons p.1 p.2 : Fin (j + 2) → Fin (2 * g))) ?_ ?_ ?_ ?_
  · intro w hw
    rw [← Fin.cons_self_tail w, cons_mem_normalWords] at hw
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, hw.2⟩, ?_⟩
    exact hw.1 (Nat.succ_pos j)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    rw [cons_mem_normalWords]
    exact ⟨fun _ => hp2, (Finset.mem_product.1 hp1).2⟩
  · intro w _
    exact Fin.cons_self_tail w
  · intro p _
    simp

/-- Words of length `j + 1` starting with `y`, paired with the letter `x`, correspond to normal
words of length `j`. -/
theorem card_normalWords_forbidden (hxy : x ≠ y) (j : ℕ) :
    ((univ ×ˢ normalWords g (j + 1) x y).filter
        (fun p : Fin (2 * g) × (Fin (j + 1) → Fin (2 * g)) => p.1 = x ∧ p.2 0 = y)).card =
      (normalWords g j x y).card := by
  refine Finset.card_bij' (fun p _ => Fin.tail p.2)
    (fun u _ => (x, (Fin.cons y u : Fin (j + 1) → Fin (2 * g)))) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hp
    have h2 := (Finset.mem_product.1 hp1).2
    rw [← Fin.cons_self_tail p.2, cons_mem_normalWords] at h2
    exact h2.2
  · intro u hu
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, rfl, ?_⟩
    · rw [cons_mem_normalWords]
      exact ⟨fun _ hc => hxy hc.1.symm, hu⟩
    · simp
  · intro p hp
    obtain ⟨-, hpx, hpy⟩ := Finset.mem_filter.1 hp
    ext1
    · exact hpx.symm
    · simp only
      rw [← hpy]
      exact Fin.cons_self_tail p.2
  · intro u _
    simp

theorem card_normalWords_rec (hxy : x ≠ y) (j : ℕ) :
    (normalWords g (j + 2) x y).card + (normalWords g j x y).card =
      2 * g * (normalWords g (j + 1) x y).card := by
  rw [card_normalWords_succ_succ, ← card_normalWords_forbidden hxy j, add_comm,
    Finset.card_filter_add_card_filter_not, Finset.card_product, Finset.card_univ,
    Fintype.card_fin]

theorem card_normalWords_zero : (normalWords g 0 x y).card = 1 := by
  unfold normalWords
  rw [Finset.filter_true_of_mem (fun w _ i => i.elim0), Finset.card_univ]
  simp

theorem card_normalWords_one : (normalWords g 1 x y).card = 2 * g := by
  unfold normalWords
  rw [Finset.filter_true_of_mem (fun w _ i h => absurd h (by omega)), Finset.card_univ]
  simp

end Words

/-- A real sequence with `a₀ = 1`, `a₁ = 2g`, `a_{j+2} = 2g a_{j+1} − a_j` is `≤ C R^j`. -/
theorem seq_le_R_pow (g : ℕ) (hg : 2 ≤ g) (a : ℕ → ℝ) (h0 : a 0 = 1) (h1 : a 1 = 2 * g)
    (hrec : ∀ j, a (j + 2) = 2 * g * a (j + 1) - a j) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, a j ≤ C * R g ^ j := by
  obtain ⟨hR, hr0, -, hsum, hprod⟩ := R_facts g hg
  set r := (R g)⁻¹
  have hstep : ∀ j, a (j + 1) = r * a j + R g ^ (j + 1) := by
    intro j
    induction j with
    | zero => rw [h1, h0]; linear_combination -hsum
    | succ j ih =>
      linear_combination hrec j - a (j + 1) * hsum + R g * ih + a j * hprod
  have hRr : 0 < R g - r := by
    have : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  refine ⟨R g / (R g - r), div_pos (by linarith) hRr, ?_⟩
  have hC : R g / (R g - r) * (R g - r) = R g := div_mul_cancel₀ _ hRr.ne'
  intro j
  induction j with
  | zero =>
    rw [h0, pow_zero, mul_one, le_div_iff₀ hRr]
    linarith
  | succ j ih =>
    rw [hstep j]
    calc r * a j + R g ^ (j + 1) ≤ r * (R g / (R g - r) * R g ^ j) + R g ^ (j + 1) := by
          gcongr
      _ = R g / (R g - r) * R g ^ (j + 1) := by
          linear_combination (-(R g ^ j)) * hC

theorem lem_3_1_normal_word_count_proof (g : ℕ) (hg : 2 ≤ g) (x y : Fin (2 * g)) (hxy : x ≠ y) :
    (normalWords g 0 x y).card = 1 ∧ (normalWords g 1 x y).card = 2 * g ∧
    (∀ j : ℕ, ((normalWords g (j + 2) x y).card : ℤ) =
        2 * g * (normalWords g (j + 1) x y).card - (normalWords g j x y).card) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ((normalWords g j x y).card : ℝ) ≤ C * R g ^ j := by
  refine ⟨card_normalWords_zero, card_normalWords_one, fun j => ?_, ?_⟩
  · have h := card_normalWords_rec hxy j
    have h' : (((normalWords g (j + 2) x y).card + (normalWords g j x y).card : ℕ) : ℤ) =
        ((2 * g * (normalWords g (j + 1) x y).card : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linarith
  · refine seq_le_R_pow g hg (fun j => ((normalWords g j x y).card : ℝ)) ?_ ?_ ?_
    · simp [card_normalWords_zero]
    · simp [card_normalWords_one]
    · intro j
      have h := card_normalWords_rec hxy j
      have h' : (((normalWords g (j + 2) x y).card + (normalWords g j x y).card : ℕ) : ℝ) =
          ((2 * g * (normalWords g (j + 1) x y).card : ℕ) : ℝ) := by rw [h]
      push_cast at h'
      linarith

/-! ## The trace formula at the identity -/

/-- `b₀ = 0`, `n b_n = R^n + R^{-n} − ∑_{j ∣ n, j < n} j b_j` for `n ≥ 1`. -/
noncomputable def bSeq (g : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (R g ^ (n + 1) + (R g)⁻¹ ^ (n + 1) -
      ∑ j ∈ (n + 1).properDivisors.attach, ((j : ℕ) : ℝ) * bSeq g j) / ((n + 1 : ℕ) : ℝ)
termination_by n => n
decreasing_by exact (Nat.mem_properDivisors.1 j.2).2

theorem bSeq_zero (g : ℕ) : bSeq g 0 = 0 := by
  rw [bSeq]

theorem bSeq_spec (g n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * bSeq g n =
      R g ^ n + (R g)⁻¹ ^ n - ∑ j ∈ n.properDivisors, (j : ℝ) * bSeq g j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [bSeq.eq_2, Finset.sum_attach (m + 1).properDivisors (fun j => (j : ℝ) * bSeq g j)]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- For `R ≥ 37/10` and `m ≥ 1`: `∑_{j=1}^m (R^j + 1) ≤ R^{2m}/2 − 1`. -/
theorem sum_Icc_pow_add_one_le (Rv : ℝ) (hR : 37 / 10 ≤ Rv) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Icc 1 m, (Rv ^ j + 1) ≤ Rv ^ (2 * m) / 2 - 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp; nlinarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hX : 1 ≤ Rv ^ (2 * m) := one_le_pow₀ (by linarith)
    have hY : Rv ^ (m + 1) ≤ Rv ^ (2 * m) * Rv := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
    have hZ : Rv ^ (2 * (m + 1)) = Rv ^ (2 * m) * Rv ^ 2 := by ring
    rw [hZ]
    have hq : 0 ≤ Rv ^ (2 * m) * ((Rv - 3) * (Rv + 1)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-- For `n ≥ 1`: `∑_{j ∣ n, j < n} (R^j + 1) ≤ R^n/2 − 1`. -/
theorem sum_properDivisors_le (Rv : ℝ) (hR : 37 / 10 ≤ Rv) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ n.properDivisors, (Rv ^ j + 1) ≤ Rv ^ n / 2 - 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp; linarith
  · have hsub : n.properDivisors ⊆ Icc 1 (n / 2) := by
      intro j hj
      obtain ⟨⟨k, hk⟩, hjn⟩ := Nat.mem_properDivisors.1 hj
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · omega
        · omega
        · omega
      have hj1 : 1 ≤ j := by
        rcases j with _ | j
        · omega
        · omega
      refine Finset.mem_Icc.2 ⟨hj1, (Nat.le_div_iff_mul_le (by norm_num)).2 ?_⟩
      rw [hk]; exact Nat.mul_le_mul_left j hk2
    calc ∑ j ∈ n.properDivisors, (Rv ^ j + 1)
        ≤ ∑ j ∈ Icc 1 (n / 2), (Rv ^ j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
      _ ≤ Rv ^ (2 * (n / 2)) / 2 - 1 := sum_Icc_pow_add_one_le Rv hR _ (by omega)
      _ ≤ Rv ^ n / 2 - 1 := by
          have : Rv ^ (2 * (n / 2)) ≤ Rv ^ n := pow_le_pow_right₀ (by linarith) (by omega)
          linarith

/-- If `j b_j ≤ R^j + R^{-j}` on the proper divisors of `n ≥ 1`, then
`∑_{j ∣ n, j < n} j b_j ≤ R^n/2 − 1`. -/
theorem sum_properDivisors_bSeq_le (g : ℕ) (hg : 2 ≤ g) (n : ℕ) (hn : 1 ≤ n)
    (H : ∀ j ∈ n.properDivisors, (j : ℝ) * bSeq g j ≤ R g ^ j + (R g)⁻¹ ^ j) :
    ∑ j ∈ n.properDivisors, (j : ℝ) * bSeq g j ≤ R g ^ n / 2 - 1 := by
  obtain ⟨hR, hr0, hr1, -, -⟩ := R_facts g hg
  calc ∑ j ∈ n.properDivisors, (j : ℝ) * bSeq g j
      ≤ ∑ j ∈ n.properDivisors, (R g ^ j + 1) := by
        refine Finset.sum_le_sum fun j hj => (H j hj).trans ?_
        have : (R g)⁻¹ ^ j ≤ 1 := pow_le_one₀ hr0.le hr1
        linarith
    _ ≤ R g ^ n / 2 - 1 := sum_properDivisors_le (R g) hR n hn

theorem bSeq_bounds (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    0 ≤ bSeq g n ∧ (n : ℝ) * bSeq g n ≤ R g ^ n + (R g)⁻¹ ^ n := by
  obtain ⟨hR, hr0, -, -, -⟩ := R_facts g hg
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bSeq_zero]
    · have hspec := bSeq_spec g n hn
      have hS := sum_properDivisors_bSeq_le g hg n hn
        (fun j hj => (ih j (Nat.mem_properDivisors.1 hj).2).2)
      have hS0 : 0 ≤ ∑ j ∈ n.properDivisors, (j : ℝ) * bSeq g j :=
        Finset.sum_nonneg fun j hj =>
          mul_nonneg (Nat.cast_nonneg j) (ih j (Nat.mem_properDivisors.1 hj).2).1
      have hrn : 0 ≤ (R g)⁻¹ ^ n := pow_nonneg hr0.le n
      have hRn : 0 ≤ R g ^ n := pow_nonneg (by linarith) n
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hnb : 0 ≤ (n : ℝ) * bSeq g n := by linarith
      refine ⟨?_, by linarith⟩
      by_contra hneg
      have := mul_neg_of_pos_of_neg hnpos (not_le.1 hneg)
      linarith

theorem bSeq_trace (g : ℕ) : TraceFormulaAtIdentity g (bSeq g) := by
  intro n hn
  rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons]
  linarith [bSeq_spec g n hn]

theorem nv_trace_formula_proof (g : ℕ) (hg : 2 ≤ g) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ TraceFormulaAtIdentity g b :=
  ⟨bSeq g, fun n => (bSeq_bounds g hg n).1, bSeq_trace g⟩

/-! ## The trace formula at a conjugation -/

/-- `t₀ = 0`, `n t_n = 1 + (−1)^n − ∑_{j ∣ n, j < n} j (b_j if `n/j` even, else `t_j`)`. -/
noncomputable def tSeq (g : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + (-1 : ℝ) ^ (n + 1) -
      ∑ j ∈ (n + 1).properDivisors.attach,
        ((j : ℕ) : ℝ) * (if Even ((n + 1) / (j : ℕ)) then bSeq g j else tSeq g j)) /
        ((n + 1 : ℕ) : ℝ)
termination_by n => n
decreasing_by exact (Nat.mem_properDivisors.1 j.2).2

theorem tSeq_zero (g : ℕ) : tSeq g 0 = 0 := by
  rw [tSeq]

theorem tSeq_spec (g n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * tSeq g n = 1 + (-1 : ℝ) ^ n -
      ∑ j ∈ n.properDivisors, (j : ℝ) * (if Even (n / j) then bSeq g j else tSeq g j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [tSeq.eq_2, Finset.sum_attach (m + 1).properDivisors
    (fun j => (j : ℝ) * (if Even ((m + 1) / j) then bSeq g j else tSeq g j))]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem tSeq_abs_le (g : ℕ) (hg : 2 ≤ g) (n : ℕ) : |tSeq g n| ≤ bSeq g n := by
  obtain ⟨hR, hr0, -, -, -⟩ := R_facts g hg
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [tSeq_zero, bSeq_zero]; simp
    · have hspec := tSeq_spec g n hn
      have hbspec := bSeq_spec g n hn
      have hS := sum_properDivisors_bSeq_le g hg n hn
        (fun j hj => (bSeq_bounds g hg j).2)
      have hrn : 0 ≤ (R g)⁻¹ ^ n := pow_nonneg hr0.le n
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      -- bound on the correction sum
      have hsum : |∑ j ∈ n.properDivisors,
            (j : ℝ) * (if Even (n / j) then bSeq g j else tSeq g j)| ≤
          ∑ j ∈ n.properDivisors, (j : ℝ) * bSeq g j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [abs_mul, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)
        split_ifs
        · exact (abs_of_nonneg (bSeq_bounds g hg j).1).le
        · exact ih j (Nat.mem_properDivisors.1 hj).2
      have hpm : |1 + (-1 : ℝ) ^ n| ≤ 2 := by
        rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
      have habs : |(n : ℝ) * tSeq g n| ≤ (n : ℝ) * bSeq g n := by
        obtain ⟨hpm1, hpm2⟩ := abs_le.1 hpm
        obtain ⟨hs1, hs2⟩ := abs_le.1 hsum
        rw [hspec, abs_le]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hnpos] at habs
      exact le_of_mul_le_mul_left habs hnpos

theorem tSeq_trace (g : ℕ) : TraceFormulaAtConjugation (bSeq g) (tSeq g) :=
  fun n hn => tSeq_spec g n hn

theorem nv_trace_formula_conjugation_proof (g : ℕ) (hg : 2 ≤ g) :
    ∃ b t : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ TraceFormulaAtIdentity g b ∧
      TraceFormulaAtConjugation b t ∧ ∀ n, |t n| ≤ b n :=
  ⟨bSeq g, tSeq g, fun n => (bSeq_bounds g hg n).1, bSeq_trace g, tSeq_trace g,
    tSeq_abs_le g hg⟩

end ChabautyKim
