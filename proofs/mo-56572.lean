import OMAStatements.S_mo_56572

open OMA.S_mo_56572
open scoped BigOperators

namespace Mo56572

def data : BlockData 4 2 :=
  ![![![1, 0], ![0, 0], ![0, 0]],
    ![![0, 0], ![1, 0], ![0, 0]],
    ![![0, 0], ![0, 0], ![1, 0]],
    ![![0, 1], ![0, 0], ![0, 0]]]

def firstFrame : Frame :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

def secondFrame : Frame :=
  ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

def firstVector : Fin 2 → ℝ := ![1, 0]

def secondVector : Fin 2 → ℝ := ![0, 1]

lemma firstFrame_isFrame : IsFrame firstFrame := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [firstFrame, dotProduct, Fin.sum_univ_succ]

lemma secondFrame_isFrame : IsFrame secondFrame := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondFrame, dotProduct, Fin.sum_univ_succ]

lemma firstVector_isUnit : IsUnitVector firstVector := by
  norm_num [IsUnitVector, firstVector, dotProduct, Fin.sum_univ_succ]

lemma secondVector_isUnit : IsUnitVector secondVector := by
  norm_num [IsUnitVector, secondVector, dotProduct, Fin.sum_univ_succ]

lemma cost_eq (f : Frame) (θ : Fin 2 → ℝ) :
    cost 0 0 data 0 f θ =
      (f 0 ⬝ᵥ f 0) * (θ 0)^2 + (f 0 0 * θ 1)^2 := by
  simp [cost, blockResidual, data, dotProduct, Fin.sum_univ_succ]
  ring

lemma cost_firstVector (f : Frame) (hf : IsFrame f) :
    cost 0 0 data 0 f firstVector = 1 := by
  rw [cost_eq, show f 0 ⬝ᵥ f 0 = 1 by simpa using hf 0 0]
  norm_num [firstVector]

lemma cost_firstFrame (θ : Fin 2 → ℝ) (hθ : IsUnitVector θ) :
    cost 0 0 data 0 firstFrame θ = 1 := by
  rw [cost_eq, show firstFrame 0 ⬝ᵥ firstFrame 0 = 1 by
    simpa using firstFrame_isFrame 0 0]
  simpa [IsUnitVector, firstFrame, dotProduct, Fin.sum_univ_succ, pow_two] using hθ

lemma cost_zero : cost 0 0 data 0 secondFrame secondVector = 0 := by
  rw [cost_eq]
  norm_num [secondFrame, secondVector]

end Mo56572

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56572.main) := by
  intro h
  open Mo56572 in
  have hz :=
    h 4 2 (by decide) (by decide) 0 0 data 0
      ⟨secondFrame, secondVector, secondFrame_isFrame, secondVector_isUnit, cost_zero⟩
      firstFrame firstVector firstFrame_isFrame firstVector_isUnit
      (by
        intro g hg
        rw [cost_firstVector firstFrame firstFrame_isFrame, cost_firstVector g hg])
      (by
        intro η hη
        rw [cost_firstFrame firstVector firstVector_isUnit, cost_firstFrame η hη])
  rw [Mo56572.cost_firstVector _ Mo56572.firstFrame_isFrame] at hz
  exact one_ne_zero hz
