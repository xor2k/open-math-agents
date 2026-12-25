import OMAStatements.S_mo_332933
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_332933

lemma gauge_eq {R : Type} [CommRing R] (D : Derivation ℤ R R) (w q : R) :
    gaugeAct D w (operMat q) = !![-w, 1; q - w ^ 2 - D w, w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeAct, operMat, unip, unipInv, matDeriv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_332933.main := by
  intro R _ D
  refine ⟨fun q => ?_, fun q u v => ?_, fun q w => ?_, fun q₁ q₂ t h => ?_⟩
  · simp [OMA.S_mo_332933.operMat, Matrix.trace, Fin.sum_univ_two]
  · constructor
    · rintro ⟨h1, h2⟩
      have h : v = D u := (sub_eq_zero.mp h1).symm
      subst h
      exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩
      exact ⟨sub_self _, h2⟩
  · rw [OMA_Helpers.gauge_eq, map_neg]
    constructor
    · intro h
      have h10 := congrFun (congrFun h 1) 0
      simp [OMA.S_mo_332933.borelMat] at h10
      linear_combination h10
    · rintro rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_332933.borelMat]
  · rw [OMA_Helpers.gauge_eq] at h
    have h11 := congrFun (congrFun h 1) 1
    have h10 := congrFun (congrFun h 1) 0
    simp [OMA.S_mo_332933.operMat] at h11 h10
    subst h11
    refine ⟨rfl, ?_⟩
    simpa using h10
