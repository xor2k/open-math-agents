import OMAStatements.S_mo_307106

namespace OMA.JarlskogProof

open scoped ComplexConjugate BigOperators
open OMA.S_mo_307106 (J)

private def orientation (i j : Fin 3) : ℝ :=
  if i = j then 0 else if i + 1 = j then 1 else -1

private lemma orientation_swap (i j : Fin 3) :
    orientation j i = -orientation i j := by
  fin_cases i <;> fin_cases j <;> simp (disch := decide) [orientation]

private lemma orientation_add (i j t : Fin 3) :
    orientation (i + t) (j + t) = orientation i j := by
  simp [orientation, add_right_comm i t 1]

private def bracket (z w : ℂ) : ℝ := (z * conj w).im

private lemma bracket_eq (a : Fin 3 → ℂ) (ha : ∑ r, a r = 0) (i j : Fin 3) :
    bracket (a i) (a j) = orientation i j * bracket (a 0) (a 1) := by
  rw [Fin.sum_univ_three] at ha
  have h₂ : a 2 = -(a 0 + a 1) := by
    linear_combination ha
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [orientation, bracket, h₂, Complex.mul_im] <;> ring

private lemma row_factor (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) {k l : Fin 3} (hkl : k ≠ l)
    (i j : Fin 3) :
    J U i j k l = orientation i j * J U 0 1 k l := by
  let a (r : Fin 3) := U r k * conj (U r l)
  have ha : ∑ r, a r = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M l k)
      (Matrix.mem_unitaryGroup_iff'.mp hU)
    simpa only [a, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply_ne hkl.symm, mul_comm] using h
  have he (r s : Fin 3) : bracket (a r) (a s) = J U r s k l := by
    unfold bracket J a
    apply congrArg Complex.im
    simp only [map_mul, starRingEnd_self_apply]
    ring
  simpa only [he] using bracket_eq a ha i j

private lemma col_factor (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) {i j : Fin 3} (hij : i ≠ j)
    (k l : Fin 3) :
    J U i j k l = orientation k l * J U i j 0 1 := by
  let a (r : Fin 3) := U i r * conj (U j r)
  have ha : ∑ r, a r = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j)
      (Matrix.mem_unitaryGroup_iff.mp hU)
    simpa only [a, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply_ne hij] using h
  have he (r s : Fin 3) : bracket (a r) (a s) = J U i j r s := by
    unfold bracket J a
    apply congrArg Complex.im
    simp only [map_mul, starRingEnd_self_apply]
    ring
  simpa only [he] using bracket_eq a ha k l

private lemma factor (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (i j : Fin 3) {k l : Fin 3}
    (hkl : k ≠ l) :
    J U i j k l = orientation i j * (orientation k l * J U 0 1 0 1) := by
  rw [row_factor U hU hkl i j, col_factor U hU (by decide : (0 : Fin 3) ≠ 1) k l]

end OMA.JarlskogProof

open OMA.JarlskogProof in
theorem OMA.solution : type_of% @OMA.S_mo_307106.main := by
  intro U hU i j k l hij hkl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [factor U hU j i hkl, factor U hU i j hkl, orientation_swap i j]
    ring
  · rw [factor U hU i j hkl.symm, factor U hU i j hkl, orientation_swap k l]
    ring
  · rw [factor U hU k l hij, factor U hU i j hkl]
    ring
  · intro t
    rw [factor U hU (i + t) (j + t) hkl, factor U hU i j hkl, orientation_add]
  · intro t
    rw [factor U hU i j (fun h => hkl (add_right_cancel h)), factor U hU i j hkl,
      orientation_add]
