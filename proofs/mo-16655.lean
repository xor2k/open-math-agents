import OMAStatements.S_mo_16655

open OMA.S_mo_16655
open MeasureTheory

private lemma gramVolume_eq_abs_det {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : gramVolume A = |Matrix.det A| := by
  rw [gramVolume, Matrix.det_mul, Matrix.det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_16655.main := by
  constructor
  · intro n _ _ A B
    simp only [gramVolume_eq_abs_det, Matrix.det_mul, abs_mul]
  · intro n _ _ s f f' g hs hf hi
    first
    | exact integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hi g
    | exact integral_image_eq_integral_abs_det_fderiv_smul hs hf hi g
    | exact?
