import OMAStatements.S_mo_450065

open OMA.S_mo_450065

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t ht
  have hmax : max (t - 1) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ht.2)
  rw [hmax]
  have hzero : (1 / 2 : ℝ) - (9 / 4 : ℝ) * 0 = 1 / 2 := by norm_num
  rw [hzero]
  refine ⟨rfl, ?_⟩
  have hc : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 t :=
    hasDerivAt_const t _
  have hl : HasDerivAt (fun x : ℝ => (9 / 4 : ℝ) * x) (9 / 4) t := by
    have h := (hasDerivAt_id t).const_mul (9 / 4 : ℝ)
    rw [mul_one] at h
    exact h
  have hcoef : (1 / 2 : ℝ) * (1 - 1 / 2) * (-9) = 0 - 9 / 4 := by norm_num
  rw [hcoef]
  exact hc.sub hl
