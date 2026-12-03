import OMAStatements.S_mo_330312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hproj hu j
  have hjj : (Matrix.conjTranspose u * u) j j = 1 := by
    rw [hu]
    simp
  rw [Matrix.mul_apply] at hjj
  simpa [Matrix.conjTranspose_apply, (hproj _ _).1, (hproj _ _).2] using hjj
