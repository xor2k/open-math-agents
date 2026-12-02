import OMAStatements.S_mo_320767
import Mathlib

namespace OMAH320767
open OMA.S_mo_320767

noncomputable def P : Weight := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma normP : ‖P‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def, norm_zero]
    exact max_le (by positivity) (le_max_right _ _)
  · have h := P.le_opNorm ((0:ℝ), (1:ℝ))
    have e : P ((0:ℝ), (1:ℝ)) = ((0:ℝ), (1:ℝ)) := by simp [P]
    rw [e] at h
    simpa [Prod.norm_def] using h

end OMAH320767

open OMA.S_mo_320767 OMAH320767 in
theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  refine ⟨ContinuousLinearMap.id ℝ Input, (1/10 : ℝ) • ContinuousLinearMap.id ℝ Input,
    (1/10 : ℝ) • P, ((1:ℝ), (-1:ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.norm_id
  · simp [Prod.norm_def]
  · rw [norm_smul, ContinuousLinearMap.norm_id]; norm_num
  · rw [norm_smul, normP, ContinuousLinearMap.norm_id]; norm_num
  · simp only [symmetricError, relu, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    norm_num [Prod.norm_def]
  · simp only [symmetricError, relu, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, P,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd']
    norm_num [Prod.norm_def]
