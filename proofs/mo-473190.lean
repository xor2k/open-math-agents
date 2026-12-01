import OMAStatements.S_mo_473190

open MeasureTheory Set OMA.S_mo_473190

private lemma delzant_of_pos {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    delzantRectangle w h := by
  refine ⟨hw, hh, ?_⟩
  intro upperX upperY
  cases upperX <;> cases upperY <;> norm_num [inward]

-- adapted from `isProb_unitSquare` in proofs/mo-173347.lean
private lemma rectangle_volume {w : ℝ} (hw : 0 ≤ w) (h : ℝ) :
    volume (rectangle w h) = ENNReal.ofReal (w * h) := by
  rw [rectangle, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ← ENNReal.ofReal_mul hw]

private lemma eq_zero_of_short_step {t : ℝ} {n : ℤ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : (n : ℝ) * 2 + t ∈ Icc (0 : ℝ) 1) :
    n = 0 := by
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [ht.2, hn.1]
  have hhi : (n : ℝ) < 1 := by linarith [ht.1, hn.2]
  have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
  have hhi' : n < 1 := by exact_mod_cast hhi
  omega

theorem OMA.solution : type_of% @OMA.S_mo_473190.main := by
  refine ⟨2, 2, 1, 4, delzant_of_pos (by norm_num) (by norm_num),
    delzant_of_pos (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [rectangle_volume (by norm_num : (0 : ℝ) ≤ 2),
      rectangle_volume (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · rintro ⟨a, b, c, d, z, _, himage⟩
    have hfirst (p : ℝ × ℝ) (hp : p ∈ rectangle 2 2) :
        (intAffine a b c d z p).1 ∈ Icc (0 : ℝ) 1 := by
      have hmem : intAffine a b c d z p ∈ rectangle 1 4 := by
        rw [← himage]
        exact mem_image_of_mem _ hp
      exact hmem.1
    have hz : z.1 ∈ Icc (0 : ℝ) 1 := by
      simpa [intAffine] using hfirst (0, 0) (by norm_num [rectangle])
    have ha : a = 0 := by
      apply eq_zero_of_short_step hz
      simpa [intAffine] using hfirst (2, 0) (by norm_num [rectangle])
    have hb : b = 0 := by
      apply eq_zero_of_short_step hz
      simpa [intAffine] using hfirst (0, 2) (by norm_num [rectangle])
    have hconstant (q : ℝ × ℝ) (hq : q ∈ rectangle 1 4) : z.1 = q.1 := by
      rw [← himage] at hq
      obtain ⟨p, _, hp⟩ := hq
      simpa [intAffine, ha, hb] using congrArg Prod.fst hp
    have hzero := hconstant (0, 0) (by norm_num [rectangle])
    have hone := hconstant (1, 0) (by norm_num [rectangle])
    linarith
