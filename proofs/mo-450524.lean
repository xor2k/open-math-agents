import OMAStatements.S_mo_450524

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω _ μ _ Z ell t x y
  have h : (fun ω => |(Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω)|) =
      fun _ => Real.exp (-ell * t) * |x - y| := by
    ext ω
    have hsub : (Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω) =
        Real.exp (-ell * t) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (-ell * t))]
  rw [h, integral_const]
  simp
