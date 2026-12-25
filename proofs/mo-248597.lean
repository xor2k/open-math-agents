import OMAStatements.S_mo_248597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248597.main := by
  intro ι _ _ D Z hZ hD w
  have h : star D.det * D.det = Z := by
    rw [← hD, Matrix.det_mul, Matrix.det_conjTranspose]
  have hd : D.det ≠ 0 := by
    intro h0
    apply hZ
    rw [← h, h0, mul_zero]
  have hs : star D.det ≠ 0 := star_ne_zero.mpr hd
  constructor
  · intro hw
    refine ⟨w / D.det, ?_, (div_mul_cancel₀ w hd).symm⟩
    rw [star_div₀, div_mul_div_comm, hw, h, div_self hZ]
  · rintro ⟨u, hu, rfl⟩
    rw [star_mul]
    calc star D.det * star u * (u * D.det) = (star u * u) * (star D.det * D.det) := by ring
      _ = Z := by rw [hu, h, one_mul]
