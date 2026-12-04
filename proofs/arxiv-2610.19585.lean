import OMAStatements.S_arxiv_2610_19585

open OMA.S_arxiv_2610_19585

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := by
  let r : ℝ := Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1)
  let s : ℝ := Real.sqrt 2
  let t : ℝ := (0.761337 - 0.064738) / r
  change 1.4016 < 0.794982 + t ∧
    0.9911021 < (0.794982 + t) / s ∧ (0.794982 + t) / s < 0.991103
  have hr_lower : 1.148275276 < r := by
    calc
      (1.148275276 : ℝ) = Real.sqrt ((1.148275276 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ < r := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_upper : r < 1.148275277 := by
    calc
      r < Real.sqrt ((1.148275277 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1.148275277 := Real.sqrt_sq (by norm_num)
  have hs_lower : 1.414213562 < s := by
    calc
      (1.414213562 : ℝ) = Real.sqrt ((1.414213562 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ < s := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_upper : s < 1.414213563 := by
    calc
      s < Real.sqrt ((1.414213563 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 1.414213563 := Real.sqrt_sq (by norm_num)
  have hr_pos : 0 < r := lt_trans (by norm_num) hr_lower
  have hs_pos : 0 < s := lt_trans (by norm_num) hs_lower
  have ht_lower : 0.606648086 < t := by
    change (0.606648086 : ℝ) < (0.761337 - 0.064738) / r
    apply (lt_div_iff₀ hr_pos).2
    calc
      (0.606648086 : ℝ) * r < 0.606648086 * 1.148275277 :=
        mul_lt_mul_of_pos_left hr_upper (by norm_num)
      _ < 0.761337 - 0.064738 := by norm_num
  have ht_upper : t < 0.606648088 := by
    change (0.761337 - 0.064738) / r < (0.606648088 : ℝ)
    apply (div_lt_iff₀ hr_pos).2
    calc
      (0.761337 - 0.064738 : ℝ) < 0.606648088 * 1.148275276 := by norm_num
      _ < 0.606648088 * r := mul_lt_mul_of_pos_left hr_lower (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [ht_lower]
  · apply (lt_div_iff₀ hs_pos).2
    calc
      (0.9911021 : ℝ) * s < 0.9911021 * 1.414213563 :=
        mul_lt_mul_of_pos_left hs_upper (by norm_num)
      _ < 0.794982 + t := by linarith only [ht_lower]
  · apply (div_lt_iff₀ hs_pos).2
    calc
      (0.794982 : ℝ) + t < 0.991103 * 1.414213562 := by linarith only [ht_upper]
      _ < 0.991103 * s := mul_lt_mul_of_pos_left hs_lower (by norm_num)
