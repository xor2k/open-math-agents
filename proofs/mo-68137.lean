import OMAStatements.S_mo_68137

open OMA.S_mo_68137

theorem OMA.solution : type_of% @OMA.S_mo_68137.main := by
  have second_coords (e : ℝ) : second e = ![0, -e, e] := by
    funext i
    fin_cases i <;> simp [second, dot, a, b, Pi.sub_apply]
  have first_sub_coords (e : ℝ) : firstSub e = ![0, -e, 0] := by
    funext i
    fin_cases i <;> simp [firstSub, dot, a, c, Pi.sub_apply]
  have classical_coords (e : ℝ) : classical e = ![0, -e, 0] := by
    simp [classical, second_coords, first_sub_coords, dot, c]
  have modified_coords (e : ℝ) (he : 0 < e) : modified e = ![0, -e / 2, -e / 2] := by
    have coeff : dot (![0, -e, e] : V) ![0, -e, 0] / dot ![0, -e, e] ![0, -e, e] = 1 / 2 := by
      simp [dot]
      field_simp
      ring
    rw [modified, second_coords, first_sub_coords, coeff]
    funext i
    fin_cases i <;> simp [Pi.sub_apply, smul_eq_mul] <;> ring
  have classical_angle (e : ℝ) (he : 0 < e) :
      angleError (second e) (classical e) = 1 / 2 := by
    simp [second_coords, classical_coords, angleError, dot]
    field_simp
    ring
  have orthogonal (e : ℝ) (he : 0 < e) : dot (second e) (modified e) = 0 := by
    simp [second_coords, modified_coords e he, dot]
  have second_angle (e : ℝ) (he : 0 < e) :
      angleError (a e) (second e) = e^2 / (2 * (1 + e^2)) := by
    simp [second_coords, angleError, dot, a]
    field_simp
    ring
  have modified_angle (e : ℝ) (he : 0 < e) :
      angleError (a e) (modified e) = e^2 / (2 * (1 + e^2)) := by
    simp [modified_coords e he, angleError, dot, a]
    field_simp
    ring
  have angle_bound (e : ℝ) : e^2 / (2 * (1 + e^2)) ≤ e^2 := by
    apply div_le_self (sq_nonneg e)
    nlinarith [sq_nonneg e]
  have ne_zero_of_coord (v : V) (hv : v 1 ≠ 0) : v ≠ 0 := by
    intro h
    exact hv (congrFun h 1)
  constructor
  · intro e he
    refine ⟨second_coords e, classical_coords e, modified_coords e he, ?_, ?_, ?_,
      classical_angle e he, orthogonal e he, ?_, ?_⟩
    · apply ne_zero_of_coord
      simpa [second_coords] using he.ne'
    · apply ne_zero_of_coord
      simpa [classical_coords] using he.ne'
    · apply ne_zero_of_coord
      simpa [modified_coords e he] using he.ne'
    · rw [second_angle e he]
      exact angle_bound e
    · rw [modified_angle e he]
      exact angle_bound e
  · intro δ hδ
    let e := min 1 δ / 2
    have he : 0 < e := half_pos (lt_min zero_lt_one hδ)
    have he_one : e ≤ 1 := by
      dsimp [e]
      linarith [min_le_left (1 : ℝ) δ]
    have he_delta : e < δ := by
      dsimp [e]
      linarith [min_le_right (1 : ℝ) δ]
    have he_sq : e^2 < δ := by
      calc
        e^2 = e * e := sq e
        _ ≤ e * 1 := mul_le_mul_of_nonneg_left he_one he.le
        _ = e := mul_one e
        _ < δ := he_delta
    refine ⟨e, he, ?_, classical_angle e he, ?_, ?_, ?_⟩
    · have hnorm : dot (a e) (a e) - 1 = e^2 := by
        simp [dot, a]
        ring
      rwa [hnorm, abs_of_nonneg (sq_nonneg e)]
    · simp [angleError, orthogonal e he]
    · rw [second_angle e he]
      exact (angle_bound e).trans_lt he_sq
    · rw [modified_angle e he]
      exact (angle_bound e).trans_lt he_sq
