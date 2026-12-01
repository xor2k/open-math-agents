import OMAStatements.S_mo_508534

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open OMA.S_mo_508534

universe u

/-- Pulling back along the diagonal and pushing out along the codiagonal adds the two classes. -/
private theorem baerSum_eq_add {R : Type u} [Ring R]
    {M N : ModuleCat.{u} Rᵐᵒᵖ} (x y : Ext M N 1) :
    baerSum x y = x + y := by
  simp only [baerSum, extDirectSum, Ext.biprodAddEquiv_symm_apply, Ext.comp_add,
    Ext.mk₀_comp_mk₀_assoc, biprod.lift_fst, biprod.lift_snd, Ext.mk₀_id_comp,
    Ext.add_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inl_desc, biprod.inr_desc, Ext.comp_mk₀_id]

theorem OMA.solution : type_of% @OMA.S_mo_508534.main := by
  intro R _ M N x y z
  simpa only [baerSum_eq_add] using (add_assoc x y z)
