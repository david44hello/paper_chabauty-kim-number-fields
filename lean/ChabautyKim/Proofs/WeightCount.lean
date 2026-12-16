-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Asymptotics Finset
open scoped Topology

public section

namespace ChabautyKim

private theorem weight_support_pair {ι : Type*} {n : ℕ} (hn : 0 < n)
    (f : Fin n → ι) (wt : ι → ℤ) (hw : ∀ i, wt i = 0 ∨ wt i = -1 ∨ wt i = -2)
    (ht : -2 ≤ ∑ j, wt (f j)) :
    ∃ p : Fin n × Fin n, ∀ i, i ≠ p.1 → i ≠ p.2 → wt (f i) = 0 := by
  let s := univ.filter fun j => wt (f j) ≠ 0
  have hs : (s.card:ℤ) ≤ -(∑ j, wt (f j)) := by
    calc
      _ = ∑ _j ∈ s, (1:ℤ) := by simp
      _ ≤ ∑ j ∈ s, -wt (f j) := by
        refine sum_le_sum fun i hi => ?_
        have hne := (mem_filter.mp hi).2
        have := hw (f i)
        omega
      _ ≤ ∑ j, -wt (f j) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        have := hw (f i)
        omega
      _ = _ := sum_neg_distrib _
  obtain ⟨a,b,hab⟩ : ∃ a b : Fin n, s ⊆ {a,b} := by
    rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with h|h|h
    · exact ⟨⟨0, hn⟩, ⟨0, hn⟩, by rw [card_eq_zero.mp h]; exact empty_subset _⟩
    · obtain ⟨a,ha⟩ := card_eq_one.mp h
      exact ⟨a,a,by simp [ha]⟩
    · obtain ⟨a,b,_,he⟩ := card_eq_two.mp h
      exact ⟨a,b,he.le⟩
  refine ⟨(a,b), ?_⟩
  intro i hi hj
  by_contra hne
  have hm := hab (mem_filter.mpr ⟨mem_univ i,hne⟩)
  exact (mem_insert.mp hm).elim hi (fun h => hj (mem_singleton.mp h))

/-- Every tuple of total weight zero or minus two has at most two
exceptional positions. Cover by the n² ordered choices of those positions,
allowing a repeated position. Each unrestricted position costs a factor two. -/
theorem lem_6_2_weight_count_proof {ι : Type*} [Fintype ι] (g : ℕ) (_hg : 2 ≤ g)
    (hcard : Fintype.card ι = 2 * g) (wt : ι → ℤ)
    (hwt : ∀ i, wt i = 0 ∨ wt i = -1 ∨ wt i = -2)
    (hzero : (univ.filter (fun i => wt i = 0)).card ≤ g) :
    (fun n : ℕ => (((univ : Finset (Fin n → ι)).filter
      (fun f => (∑ j, wt (f j)) = 0 ∨ (∑ j, wt (f j)) = -2)).card : ℝ)) =O[atTop]
      fun n => (n:ℝ)^2 * (g:ℝ)^n := by
  classical
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let Z := univ.filter fun i => wt i = 0
  let allowed := fun (p : Fin n × Fin n) (i : Fin n) =>
    if i = p.1 ∨ i = p.2 then (univ : Finset ι) else Z
  let box := fun p => Fintype.piFinset (allowed p)
  have hb (p : Fin n × Fin n) : (box p).card ≤ g^n * 2 * 2 := by
    have hZ : Z.card ≤ g := hzero
    unfold box
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i, g * (if i = p.1 then 2 else 1) * (if i = p.2 then 2 else 1) := by
        apply Finset.prod_le_prod
        intro i _
        unfold allowed
        by_cases h1 : i = p.1 <;> by_cases h2 : i = p.2 <;>
          simp [h1,h2,hcard,hZ] <;> split_ifs <;> omega
      _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        simp
  let T := (univ : Finset (Fin n → ι)).filter
    fun f => (∑ j, wt (f j)) = 0 ∨ (∑ j, wt (f j)) = -2
  have hsub : T ⊆ univ.biUnion box := by
    intro f hf
    have h := (mem_filter.mp hf).2
    obtain ⟨p,hp⟩ := weight_support_pair hn f wt hwt (by omega)
    refine mem_biUnion.mpr ⟨p,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    unfold allowed
    split
    · exact mem_univ _
    · next hi => exact mem_filter.mpr ⟨mem_univ _, hp i (not_or.mp hi).1 (not_or.mp hi).2⟩
  have hcard' : T.card ≤ 4 * (n^2 * g^n) := by
    calc
      _ ≤ ∑ p, (box p).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p : Fin n × Fin n, g^n * 2 * 2 := sum_le_sum fun p _ => hb p
      _ = _ := by simp [Fintype.card_prod]; ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hcard'

end ChabautyKim
