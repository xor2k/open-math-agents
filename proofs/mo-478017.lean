import OMAStatements.S_mo_478017
import Mathlib

/-! Both residuals vanish for the zero matrix `C = 0` and the zero column `v = 0`:
every term contains a factor `C` or `v`, and the entrywise mean of the zero function is zero. -/

namespace OMA.P478017

lemma meanM_zero {Ω 𝕜 i j : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : MeasureTheory.Measure Ω) :
    OMA.S_mo_478017.meanM μ (fun _ : Ω => (0 : Matrix i j 𝕜)) = 0 := by
  ext a b
  simp [OMA.S_mo_478017.meanM]

end OMA.P478017

theorem OMA.solution : type_of% @OMA.S_mo_478017.main := by
  intro Ω 𝕜 _ _ _ _ μ _ m n r P D x hP hD hx hE hED hcenter hsymm
  refine ⟨0, 0, ?_, ?_⟩
  · simp [OMA.P478017.meanM_zero]
  · simp [OMA.P478017.meanM_zero]
