-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

public section

namespace ChabautyKim

variable {K P V W C : Type*} [Field K]
    [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [AddCommGroup C] [Module K C]

/-- Summing identical projections over a nonempty diagonal class preserves
the full range. The size of the class need not be a unit in a valuation ring. -/
theorem diagonal_range [CharZero K] {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (q : P →ₗ[K] W) (j : P →ₗ[K] V) (N : V →ₗ[K] W)
    (h : ∀ x, N (j x) = ∑ _i ∈ J, q x) : range (N.comp j) = range q := by
  have hn : (J.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hJ).ne'
  have hp (x : P) : (N.comp j) x = (J.card : K) • q x := by
    rw [comp_apply, h, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(J.card : K) • x, by rw [hp, map_smul]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(J.card : K)⁻¹ • x, by rw [hp, map_smul, smul_inv_smul₀ hn]⟩

variable [FiniteDimensional K P]

/-- Rank-nullity inside a subspace, with the kernel computed in the
original ambient space. -/
theorem map_rank_identity (A : Submodule K P) (f : P →ₗ[K] V) :
    finrank K (A.map f) + finrank K (A ⊓ ker f : Submodule K P) = finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq A,
    Submodule.map_comap_subtype] at h
  exact h

/-- Removing directions of total codimension r can lose at most r
dimensions in any linear image. -/
theorem map_rank_loss (A : Submodule K P) (f : P →ₗ[K] V) :
    finrank K (range f) ≤ finrank K (A.map f) + (finrank K P - finrank K A) := by
  have hk : finrank K (A ⊓ ker f : Submodule K P) ≤ finrank K (ker f) :=
    Submodule.finrank_mono inf_le_right
  have ha := map_rank_identity A f
  have hf := f.finrank_range_add_finrank_ker
  omega

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- Transfer a coordinate obstruction through the trace. Here A is the
part of the diagonal spanned by supported brackets, j maps the diagonal
to the local space and N maps local classes to the descended space. -/
theorem obstruction_transfer (A : Submodule K P) (j : P →ₗ[K] V)
    (N : V →ₗ[K] W) (I : Submodule K V) (I₀ D : Submodule K W) (f : C →ₗ[K] V)
    (hdiag : range (N.comp j) = D) (htrace : I.map N ≤ I₀) (hsupp : A.map j ≤ range f) :
    finrank K D - finrank K (D ⊓ I₀ : Submodule K W) ≤
      finrank K (range (I.mkQ.comp f)) + (finrank K P - finrank K A) := by
  let u := I.mapQ I₀ N (Submodule.map_le_iff_le_comap.mp htrace)
  let h := I₀.mkQ.comp (N.comp j)
  have hle : A.map h ≤ (range (I.mkQ.comp f)).map u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hsupp (show j x ∈ A.map j from ⟨x, hx, rfl⟩)
    refine ⟨I.mkQ (j x), ⟨y, ?_⟩, rfl⟩
    rw [comp_apply, hy]
  have hbound := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le u _)
  have hloss := map_rank_loss A h
  have hr : range h = D.map I₀.mkQ := by
    unfold h
    rw [range_comp, hdiag]
  have hi := map_rank_identity D I₀.mkQ
  rw [Submodule.ker_mkQ] at hi
  rw [hr] at hloss
  omega

/-- The selected coordinate obstruction survives removal of the exceptional
words and passage back through the trace map. -/
theorem sec8_3_supported_proof {K P V W C ι Word : Type*} [Field K] [CharZero K]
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
    (ε w E : ℝ) (hbad : (bad.card:ℝ) ≤ E)
    (hsel : ε * w ≤ (Module.finrank K (LinearMap.range q) : ℝ) -
      Module.finrank K (LinearMap.range q ⊓ I₀ : Submodule K W)) :
    ε * w - E ≤ (Module.finrank K (LinearMap.range (I.mkQ.comp f)) : ℝ) := by
  let A := (range f).comap j
  let exceptional := fun i : ↥bad => word i
  let B := Submodule.span K (Set.range exceptional)
  have htop : A ⊔ B = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ bad
    · exact (show B ≤ A ⊔ B from le_sup_right) (Submodule.subset_span
        (show word i ∈ Set.range exceptional from ⟨⟨i,hi⟩,rfl⟩))
    · exact (show A ≤ A ⊔ B from le_sup_left) (hsupp i hi)
  have hcost : finrank K P - finrank K A ≤ bad.card := by
    have hdim := Submodule.finrank_add_le_finrank_add_finrank A B
    rw [htop, finrank_top] at hdim
    have hb : finrank K B ≤ bad.card := by
      simpa only [Fintype.card_coe, Set.finrank, B] using finrank_range_le_card (R := K) exceptional
    omega
  have h := obstruction_transfer A j N I I₀ (range q) f (diagonal_range J hJ q j N hdiag)
    htrace (Submodule.map_comap_le _ _)
  have hdim := Nat.sub_le_iff_le_add.mp (h.trans (Nat.add_le_add_left hcost _))
  have hr : (finrank K (range q) : ℝ) ≤ (finrank K (range (I.mkQ.comp f)) : ℝ) +
      bad.card + finrank K (range q ⊓ I₀ : Submodule K W) := by
    exact_mod_cast hdim
  linarith

end ChabautyKim
