import OMAStatements.S_mo_220498

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hu hu_int hAu_int _ hevol t h _
  have hprimitive (b : ℝ) :
      HasDerivAt (fun r => ∫ s in 0..r, j (u s)) (j (u b)) b :=
    (hu.integral_hasStrictDerivAt 0 b).hasDerivAt
  have hwindow (r : ℝ) : (∫ s in r..r+h, j (u s)) =
      (∫ s in 0..r+h, j (u s)) - (∫ s in 0..r, j (u s)) :=
    (intervalIntegral.integral_interval_sub_left
      (hu.intervalIntegrable 0 (r + h)) (hu.intervalIntegrable 0 r)).symm
  have hfrozen : IntervalIntegrable (fun s => A t (u s)) volume t (t + h) :=
    ⟨(A t).integrable_comp (hu_int t (t + h)).1,
      (A t).integrable_comp (hu_int t (t + h)).2⟩
  have hcomm : (∫ s in t..t+h, (A s - A t) (u s)) =
      (∫ s in t..t+h, A s (u s)) - A t (∫ s in t..t+h, u s) := by
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub (hAu_int t (t + h)) hfrozen,
      (A t).intervalIntegral_comp_comm (hu_int t (t + h))]
  have hvalue : h⁻¹ • (j (u (t + h)) - j (u t)) =
      h⁻¹ • (∫ s in t..t+h, f s) - A t (h⁻¹ • (∫ s in t..t+h, u s)) -
        h⁻¹ • (∫ s in t..t+h, (A s - A t) (u s)) := by
    simp only [hevol t (t + h), hcomm, map_smul, smul_sub]
    abel
  simp only [hwindow, ← hvalue]
  exact (((hprimitive (t + h)).comp_add_const t h).sub (hprimitive t)).const_smul h⁻¹
