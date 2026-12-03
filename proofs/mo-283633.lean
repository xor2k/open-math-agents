import OMAStatements.S_mo_283633
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_283633.main := by
  refine ⟨{
    toFunctor := 𝟭 (Type _)
    η := 𝟙 _
    μ := 𝟙 _
    ε := 𝟙 _
    δ := 𝟙 _
    distributive := 𝟙 _
    assoc := by intros; simp
    left_unit := by intros; simp
    right_unit := by intros; simp
    coassoc := by intros; simp
    left_counit := by intros; simp
    right_counit := by intros; simp
    distributive_unit := by intros; simp
    distributive_counit := by intros; simp
    distributive_mul := by intros; simp
    distributive_comul := by intros; simp
    unit_counit := by intros; simp
    mul_counit := by intros; simp
    unit_comul := by intros; simp
    mul_comul := by intros; simp
  }, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · exact preservesLimitsOfShape_of_natIso (F := 𝟭 _)
      (NatIso.ofComponents (fun F => F.leftUnitor.symm) (fun _ => by ext; simp))
  · exact preservesLimitsOfShape_of_natIso (F := 𝟭 _)
      (NatIso.ofComponents (fun F => F.rightUnitor.symm) (fun _ => by ext; simp))
