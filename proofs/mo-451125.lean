import OMAStatements.S_mo_451125

open OMA.S_mo_451125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro H
  obtain ⟨h, hh⟩ := H 1 (by simp)
  let z : DelignePoints := (-1, 1)
  have hz : z * z = 1 := by ext <;> simp [z]
  obtain ⟨c, hc⟩ := hh.2.2 z
  have hg : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [hg, Matrix.mul_one, Matrix.one_mul] at hc
  let A : Matrix (Fin 2) (Fin 2) ℂ := h z
  have ha : A 0 0 = 0 := by
    unfold A
    rw [hc]
    simp [rotationRep, z]
  have hs : A * A = 1 := by
    unfold A
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, hz, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hs
  have hd : A.det = 1 := (h z).property
  simp [Matrix.mul_apply, Fin.sum_univ_two, ha] at he
  rw [Matrix.det_fin_two, ha, zero_mul, he] at hd
  norm_num at hd
