import OMAStatements.S_mo_182053

open OMA.S_mo_182053

-- The absolute observable differences in the spectral distance formula of
-- https://mathoverflow.net/questions/182053 obey the triangle inequality.
theorem OMA.solution : type_of% @OMA.S_mo_182053.main := by
  rintro ⟨A, hA⟩
  let p : Event := ![0, 0, 0, 0]
  let q : Event := ![2, 1, 0, 0]
  let r : Event := ![4, 0, 0, 0]
  have hpq : interval p q = 3 := by dsimp [interval, p, q]; norm_num
  have hqr : interval q r = 3 := by dsimp [interval, q, r]; norm_num
  have hpr : interval p r = 16 := by dsimp [interval, p, r]; norm_num
  have lubPQ := hA p q (by norm_num [p, q]) (by rw [hpq]; norm_num)
  have lubQR := hA q r (by norm_num [q, r]) (by rw [hqr]; norm_num)
  have lubPR := hA p r (by norm_num [p, r]) (by rw [hpr]; norm_num)
  rw [hpq] at lubPQ
  rw [hqr] at lubQR
  rw [hpr] at lubPR
  have triangle : Real.sqrt 16 ≤ Real.sqrt 3 + Real.sqrt 3 := by
    apply lubPR.2
    rintro _ ⟨f, hf, rfl⟩
    have legPQ : |f q - f p| ≤ Real.sqrt 3 :=
      lubPQ.1 (Set.mem_image_of_mem _ hf)
    have legQR : |f r - f q| ≤ Real.sqrt 3 :=
      lubQR.1 (Set.mem_image_of_mem _ hf)
    calc
      |f r - f p| ≤ |f r - f q| + |f q - f p| := abs_sub_le _ _ _
      _ ≤ Real.sqrt 3 + Real.sqrt 3 := add_le_add legQR legPQ
  have hshort : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hlong : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith
