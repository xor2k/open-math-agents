import OMAStatements.S_mo_107876
import Mathlib
theorem OMA.S_mo_107876_aux.unc : ¬ Countable Circle := by
  intro hc
  have h1 : (Set.Icc (-1:ℝ) 1).Countable := by
    have : Set.Icc (-1:ℝ) 1 ⊆ Set.range (fun z : Circle => (z:ℂ).re) := by
      intro r hr
      refine ⟨Circle.exp (Real.arccos r), ?_⟩
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hr.1 hr.2]
    exact (Set.countable_range _).mono this
  have h2 := Cardinal.mk_Icc_real (show (-1:ℝ) < 1 by norm_num)
  have h3 := Cardinal.mk_le_aleph0_iff.2 h1.to_subtype
  rw [h2] at h3
  exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)

def OMA.S_mo_107876_aux.G : Type := Circle
namespace OMA.S_mo_107876_aux
noncomputable instance : Group G := inferInstanceAs (Group Circle)
instance : TopologicalSpace G := ⊥
noncomputable instance : MulAction G Circle := inferInstanceAs (MulAction Circle Circle)
instance : DiscreteTopology G := ⟨rfl⟩
instance : IsTopologicalGroup G :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
instance : ContinuousSMul G Circle :=
  ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const.mul continuous_id⟩
instance : FaithfulSMul G Circle :=
  ⟨fun {a b} hab => by
    have := hab 1
    exact (mul_one (a : Circle)).symm.trans (this.trans (mul_one (b : Circle)))⟩
end OMA.S_mo_107876_aux

theorem OMA.S_mo_107876_aux.key (g x y : Circle) : dist x y ≤ dist (g * x) (g * y) := by
  have : dist (g * x) (g * y) = dist x y := by
    show dist ((g * x : Circle) : ℂ) ((g * y : Circle) : ℂ) = dist (x:ℂ) (y:ℂ)
    rw [Circle.coe_mul, Circle.coe_mul, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
    rw [Circle.norm_coe, one_mul]
  exact this.ge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  have hsc := h OMA.S_mo_107876_aux.G Circle inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance ⟨1⟩ inferInstance inferInstance inferInstance
    (fun x y hxy => ⟨dist x y, dist_pos.2 hxy, fun g => OMA.S_mo_107876_aux.key g x y⟩)
  have hcount : Countable OMA.S_mo_107876_aux.G := countable_of_Lindelof_of_discrete
  exact OMA.S_mo_107876_aux.unc hcount
