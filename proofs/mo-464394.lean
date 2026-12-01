import OMAStatements.S_mo_464394

open OMA.S_mo_464394 (romberg)

theorem OMA.solution : type_of% @OMA.S_mo_464394.main := by
  constructor
  · intro A F approx c x h K hh hbound
    let r (s : ℝ) := approx s x - F x - c x * s ^ 2
    have hhalf : |r (h / 2)| ≤ K * (h / 2) ^ 4 := hbound _ (by linarith) (by linarith)
    have hfull : |r h| ≤ K * h ^ 4 := hbound _ hh le_rfl
    have hcancel : romberg approx h x - F x = (4 / 3) * r (h / 2) - (1 / 3) * r h := by
      unfold romberg r
      ring
    rw [hcancel]
    calc
      _ ≤ |(4 / 3) * r (h / 2)| + |(1 / 3) * r h| := abs_sub _ _
      _ = (4 / 3) * |r (h / 2)| + (1 / 3) * |r h| := by
        rw [abs_mul, abs_mul]
        norm_num
      _ ≤ (4 / 3) * (K * (h / 2) ^ 4) + (1 / 3) * (K * h ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hhalf (by norm_num))
          (mul_le_mul_of_nonneg_left hfull (by norm_num))
      _ = (5 / 12) * K * h ^ 4 := by ring
  · let a (x : ℝ × ℝ × ℝ) : ℝ := |x.2.1|
    let approx (h : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := x.1 * (h ^ 2 * min (a x * h ^ 2) 1)
    let radius (x : ℝ × ℝ × ℝ) : ℝ := min 1 (1 / (a x + 1))
    have ha (x) : 0 ≤ a x := abs_nonneg _
    have hradius (x) : 0 < radius x := by
      unfold radius
      exact lt_min (by norm_num) (one_div_pos.mpr (by linarith [ha x]))
    have hquartic (x) (h : ℝ) (hh : 0 < h) (hsmall : h < radius x) :
        approx h x = x.1 * a x * h ^ 4 := by
      have hle_one : h ≤ 1 := hsmall.le.trans (min_le_left _ _)
      have hsquare : h ^ 2 ≤ h := by
        simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hle_one hh.le
      have hstep : h < 1 / (a x + 1) := hsmall.trans_le (min_le_right _ _)
      have hprod := (lt_div_iff₀ (by linarith [ha x] : 0 < a x + 1)).mp hstep
      have hcap : a x * h ^ 2 ≤ 1 := by
        calc
          a x * h ^ 2 ≤ a x * h := mul_le_mul_of_nonneg_left hsquare (ha x)
          _ ≤ 1 := by linarith
      unfold approx
      rw [min_eq_left hcap]
      ring
    refine ⟨fun _ => 0, approx, fun x => |x.1|, ?_, ?_, ?_, ?_⟩
    · intro x
      exact abs_eq_zero
    · intro x h _
      simp only [approx, sub_zero, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg h)]
      have hmin : 0 ≤ min (a x * h ^ 2) 1 :=
        le_min (mul_nonneg (ha x) (sq_nonneg _)) zero_le_one
      rw [abs_of_nonneg hmin, ← mul_assoc, mul_comm |x.1| (h ^ 2)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (min_le_right (a x * h ^ 2) (1 : ℝ))
          (mul_nonneg (sq_nonneg h) (abs_nonneg x.1))
    · intro x
      refine ⟨0, x.1 * a x, radius x, hradius x, ?_⟩
      intro h hh hsmall
      simpa using hquartic x h hh hsmall
    · rintro ⟨K, δ, hδ, hbound⟩
      let x : ℝ × ℝ × ℝ := (1, 4 * (|K| + 1), 0)
      obtain ⟨h, hh, hsmall⟩ := exists_between (lt_min hδ (hradius x))
      have hlocal : h < radius x := hsmall.trans_le (min_le_right _ _)
      have heval := hbound x h hh (hsmall.trans_le (min_le_left _ _))
      have hromberg : romberg approx h x = -(a x / 4 * h ^ 4) := by
        unfold romberg
        rw [hquartic x (h / 2) (by linarith) (by linarith), hquartic x h hh hlocal]
        change 4 / 3 * (1 * a x * (h / 2) ^ 4) - 1 / 3 * (1 * a x * h ^ 4) = _
        ring
      rw [hromberg, sub_zero, abs_neg, abs_of_nonneg (by positivity)] at heval
      have hineq : a x / 4 * h ^ 4 ≤ K * h ^ 4 := by simpa [x] using heval
      have hK : a x / 4 ≤ K := (mul_le_mul_iff_left₀ (pow_pos hh 4)).mp hineq
      have hax : a x = 4 * (|K| + 1) := abs_of_nonneg (by positivity)
      rw [hax] at hK
      linarith [le_abs_self K]
