import OMAStatements.S_mo_435770
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric Real NormedSpace

namespace Cylinder

private theorem circle_obstruction (X : Type) [TopologicalSpace X]
    (i : C(Circle, X)) (r : C(X, Circle)) (hi : ∀ z, r (i z) = z)
    (h : ∀ x : X, Subsingleton (FundamentalGroup X x)) : False := by
  have loops (z : Circle) : Subsingleton (Path.Homotopic.Quotient z z) := by
    constructor
    intro a b
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    have : Subsingleton (Path.Homotopic.Quotient (i z) (i z)) := h (i z)
    have hp : (p.map i.continuous).Homotopic (q.map i.continuous) :=
      Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
    have hq := (hp.map r).pathCast (hi z).symm (hi z).symm
    have cancel (u : Path z z) :
        ((u.map i.continuous).map r.continuous).cast (hi z).symm (hi z).symm = u := by
      ext t : 2
      exact hi (u t)
    rw [cancel, cancel] at hq
    exact Path.Homotopic.Quotient.eq.mpr hq
  have uniq (x y : Circle) (e : x = y) : Subsingleton (Path.Homotopic.Quotient x y) := by
    subst y
    exact loops x
  let a : Circle.exp ⁻¹' ({1} : Set Circle) := ⟨0, Circle.exp_zero⟩
  let b : Circle.exp ⁻¹' ({1} : Set Circle) := ⟨2 * π, Circle.exp_two_pi⟩
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.val b.val)
  have := uniq (Circle.exp a.val) (Circle.exp b.val)
    (Circle.exp_zero.trans Circle.exp_two_pi.symm)
  have he := Circle.isCoveringMap_exp.monodromy_eq_of_map_eq
    (γ := .refl 1) (ex := a) (ey := b) p (Subsingleton.elim _ _)
  rw [Circle.isCoveringMap_exp.monodromy_refl] at he
  have he' : (0 : ℝ) = 2 * π := congrArg Subtype.val he
  exact (ne_of_lt (by positivity : (0 : ℝ) < 2 * π)) he'

end Cylinder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435770.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 3)
  let L : E ≃L[ℝ] (ℂ × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [E, Module.finrank_prod, Complex.finrank_real_complex])
  let e := L.toHomeomorph
  let U := ball (0 : ℂ) 1 ×ˢ (univ : Set ℝ)
  let D := e ⁻¹' U
  have ho : IsOpen D := (isOpen_ball.prod isOpen_univ).preimage e.continuous
  have hd : Nonempty (D ≃ₜ ball (0 : E) 1) := by
    refine ⟨(e.image D).trans ((Homeomorph.setCongr (e.image_preimage U)).trans ?_)⟩
    exact (Homeomorph.Set.prod _ _).trans
      ((Homeomorph.unitBall.symm.prodCongr (Homeomorph.Set.univ ℝ)).trans
        (e.symm.trans Homeomorph.unitBall))
  let X := ↥(Dᶜ : Set E)
  have outside (x : E) : x ∈ Dᶜ ↔ 1 ≤ ‖(e x).1‖ := by
    simp [D, U, mem_ball, dist_zero_right]
  let z : X → ℂ := fun x => (e x.val).1
  have hz : Continuous z := e.continuous.comp continuous_subtype_val |>.fst
  have hz1 (x : X) : 1 ≤ ‖z x‖ := (outside x.val).mp x.property
  have hn (x : X) : z x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hz1 x))
  let r : C(X, Circle) :=
    ⟨fun x => ⟨NormedSpace.normalize (z x), mem_sphere_zero_iff_norm.mpr (norm_normalize (hn x))⟩,
      by
        apply Continuous.subtype_mk
        exact (hz.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hz⟩
  let F : C(Circle × Ici (1 : ℝ) × ℝ, X) :=
    ⟨fun t => ⟨e.symm (t.2.1.val • (t.1 : ℂ), t.2.2), by
      rw [outside, e.apply_symm_apply]
      have ht : 1 ≤ t.2.1.val := t.2.1.property
      simpa only [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ht)] using ht⟩,
      by apply Continuous.subtype_mk; fun_prop⟩
  have surj : Function.Surjective F := by
    intro x
    refine ⟨(r x, ⟨‖z x‖, hz1 x⟩, (e x.val).2), ?_⟩
    apply Subtype.ext
    change e.symm (‖z x‖ • NormedSpace.normalize (z x), (e x.val).2) = x.val
    rw [norm_smul_normalize]
    exact e.symm_apply_apply _
  have pc : IsPathConnected Dᶜ := by
    have : PathConnectedSpace (Ici (1 : ℝ)) :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Ici (1 : ℝ)).isPathConnected ⟨1, mem_Ici.mpr le_rfl⟩)
    exact isPathConnected_iff_pathConnectedSpace.mpr (surj.pathConnectedSpace F.continuous)
  let i : C(Circle, X) := ⟨fun u => F (u, ⟨1, mem_Ici.mpr le_rfl⟩, 0),
    by apply F.continuous.comp (f := fun u => (u, ⟨1, mem_Ici.mpr le_rfl⟩, 0)); exact continuous_id.prodMk continuous_const⟩
  refine Cylinder.circle_obstruction X i r ?_ (h 3 le_rfl D ho hd pc)
  intro u
  apply Circle.ext
  change NormedSpace.normalize (e (e.symm ((1 : ℝ) • (u : ℂ), 0))).1 = (u : ℂ)
  rw [e.apply_symm_apply, one_smul]
  exact normalize_eq_self_of_norm_eq_one (Circle.norm_coe u)
