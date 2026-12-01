import OMAStatements.S_mo_445329

open OMA.S_mo_445329

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445329.main) := by
  intro inclusion
  let A : H 2 := Matrix.single 0 1 1
  let B : H 2 := Matrix.single 1 0 1
  let R (X : H 2) : H 2 := (1 / 2 : ℂ) • X
  have hresolvent (X : H 2) : S (S X) + ((1 : ℝ) : ℂ) • X = (2 : ℂ) • X := by
    simpa [S] using (two_smul ℂ X).symm
  have hleft (X : H 2) : R (S (S X) + ((1 : ℝ) : ℂ) • X) = X := by
    rw [hresolvent]
    norm_num [R, smul_smul]
  have hright (X : H 2) : S (S (R X)) + ((1 : ℝ) : ℂ) • R X = X := by
    rw [hresolvent]
    norm_num [R, smul_smul]
  have h := inclusion 2 (by decide) A 1 (by norm_num) R hleft hright B 1
  have hproducts : (1 / 2 : ℂ) • (A * B) = (1 / 2 : ℂ) • (B * A) := by
    simpa [left, R, Matrix.mul_smul] using h
  have hentry := congrArg (fun M : H 2 => M 0 0) hproducts
  norm_num [A, B, Matrix.smul_apply, Matrix.single_apply] at hentry
