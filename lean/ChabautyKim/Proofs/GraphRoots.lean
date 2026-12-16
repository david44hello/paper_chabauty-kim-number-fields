-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChabautyKim.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Asymptotics Finset
open scoped Topology

public section

namespace ChabautyKim

/-- Equal dimensions and both projections onto give the graph alternative
when the kernel of the second projection vanishes. -/
theorem sec8_1_graph_proof {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
    (P : Submodule K (X × Y)) (hd : Module.finrank K X = Module.finrank K Y)
    (hx : ∀ x, ∃ y, (x,y) ∈ P) (hy : ∀ y, ∃ x, (x,y) ∈ P)
    (hker : ∀ x, (x, (0:Y)) ∈ P → x = 0) :
    ∃ e : X ≃ₗ[K] Y, ∀ x y, (x,y) ∈ P ↔ e x = y := by
  let p := (LinearMap.fst K X Y).domRestrict P
  let q := (LinearMap.snd K X Y).domRestrict P
  have hq : Function.Bijective q := by
    constructor
    · intro u v he
      have he' : u.val.2 = v.val.2 := he
      have hp : (u.val.1 - v.val.1, (0:Y)) ∈ P := by
        have h := P.sub_mem u.property v.property
        change (u.val.1 - v.val.1, u.val.2 - v.val.2) ∈ P at h
        rwa [he', sub_self] at h
      exact Subtype.ext (Prod.ext (sub_eq_zero.mp (hker _ hp)) he')
    · intro y
      obtain ⟨x,h⟩ := hy y
      exact ⟨⟨(x,y),h⟩,rfl⟩
  let ey := LinearEquiv.ofBijective q hq
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y,h⟩ := hx x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have hinj : Function.Injective p :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (ey.finrank_eq.trans hd.symm)).mpr hp
  let ex := LinearEquiv.ofBijective p ⟨hinj,hp⟩
  let e := ex.symm.trans ey
  have hproj (a : P) : e a.val.1 = a.val.2 := by
    change ey (ex.symm (ex a)) = ey a
    rw [ex.symm_apply_apply]
  refine ⟨e, fun x y => ⟨fun h => hproj ⟨(x,y),h⟩, ?_⟩⟩
  intro he
  obtain ⟨v,hv⟩ := hx x
  have hev : e x = v := hproj ⟨(x,v),hv⟩
  rwa [← he, hev]

/-- For nonreal roots the norm is one. For real roots compare the
quadratic with its extremal value at the surface root. -/
theorem lem_7_1_root_gap_proof (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (hx : |x| < 2 * (g:ℝ))
    (z : ℂ) (hz : z^2 - (x:ℂ) * z + 1 = 0) : ‖z‖ < R g := by
  have hreal := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hreal him
  have hnorm : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm]
    rfl
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hR : (g:ℝ) ≤ R g := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hquad : R g ^ 2 - 2 * g * R g + 1 = 0 := by
    unfold R
    nlinarith [Real.sq_sqrt (show 0 ≤ (g:ℝ)^2 - 1 by nlinarith)]
  by_contra! hle
  have hpos : 0 < ‖z‖ := by linarith
  have hfactor : (2 * z.re - x) * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hfactor with h | h
  · have heq : x = 2 * z.re := by linarith
    rw [heq] at hreal
    nlinarith
  · have hlt : x * z.re < 2 * (g:ℝ) * ‖z‖ := by
      calc
        _ ≤ |x * z.re| := le_abs_self _
        _ = |x| * |z.re| := abs_mul _ _
        _ ≤ |x| * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
        _ < _ := mul_lt_mul_of_pos_right hx hpos
    rw [h] at hreal hnorm
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ ‖z‖ + R g - 2 * g by linarith)]

end ChabautyKim
