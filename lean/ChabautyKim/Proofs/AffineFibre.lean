-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

public section

namespace ChabautyKim

/-- The pullback of a coset along an affine map is either empty or a
translate of the inverse image of the direction subspace. Rank-nullity
for the map to the quotient computes its dimension. -/
theorem lem_10_1_affine_fibre_proof {K C V : Type*} [Field K]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup V] [Module K V]
    (f : C →ₗ[K] V) (I : Submodule K V) (v₀ a : V) :
    ({x : C | f x + v₀ - a ∈ I} = ∅ ∨
      ∃ x₀ : C, f x₀ + v₀ - a ∈ I ∧
        {x : C | f x + v₀ - a ∈ I} = {x : C | x - x₀ ∈ I.comap f}) ∧
    Module.finrank K (I.comap f) =
      Module.finrank K C - Module.finrank K (LinearMap.range (I.mkQ.comp f)) := by
  constructor
  · by_cases h : ∃ x : C, f x + v₀ - a ∈ I
    · obtain ⟨x₀,h₀⟩ := h
      refine Or.inr ⟨x₀, h₀, ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Submodule.mem_comap, map_sub]
      have hd : f x - f x₀ = (f x + v₀ - a) - (f x₀ + v₀ - a) := by abel
      rw [hd]
      exact ⟨fun hx => I.sub_mem hx h₀,
        fun hx => by simpa only [sub_add_cancel] using I.add_mem hx h₀⟩
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩)
  · have h := (I.mkQ.comp f).finrank_range_add_finrank_ker
    rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h
    omega

end ChabautyKim
