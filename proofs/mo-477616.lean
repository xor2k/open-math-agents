import OMAStatements.S_mo_477616

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_477616.main := by
  intro C _ _ _ X Y f g d hd hcomp
  refine IsSplitMono.mk' ⟨d⁻¹ • g, ?_⟩
  rw [Linear.comp_smul, hcomp, smul_smul, inv_mul_cancel₀ hd, one_smul]
