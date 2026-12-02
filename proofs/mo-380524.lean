import OMAStatements.S_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hcomm hab4
  have hdvd : orderOf (a * b) ∣ 4 := orderOf_dvd_of_pow_eq_one hab4
  have hpos : 0 < orderOf (a * b) := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : orderOf (a * b) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : orderOf (a * b) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have hinv : (a * b)⁻¹ = b * a := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (by simpa [sq] using hb),
        inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)]
    apply hcomm
    calc a * b = 1 := h1
      _ = (a * b)⁻¹ := by rw [h1, inv_one]
      _ = b * a := hinv
  have hne2 : orderOf (a * b) ≠ 2 := by
    intro h2
    have hsq : (a * b) ^ 2 = 1 := by
      rw [← h2, pow_orderOf_eq_one]
    have hinv : (a * b)⁻¹ = b * a := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (by simpa [sq] using hb),
        inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)]
    apply hcomm
    have hself : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [sq] using hsq)
    exact hself.trans hinv
  have hne3 : orderOf (a * b) ≠ 3 := by
    intro h3
    rw [h3] at hdvd
    norm_num at hdvd
  omega
