import OMAStatements.S_mo_267030

open OMA.S_mo_267030

theorem OMA.solution : type_of% @OMA.S_mo_267030.main := by
  intro C
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (2 * C))
  have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmnat : 0 < m := by exact_mod_cast hmpos
  have hmone : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from hmnat)
  refine ⟨m, hmnat, ?_⟩
  intro T
  obtain ⟨n, hn⟩ := exists_nat_gt T
  let t : ℝ := (m : ℝ) * ((n : ℝ) + 1 / 2)
  have htpos : 0 ≤ t := by dsimp [t]; positivity
  have hnt : (n : ℝ) ≤ t := by
    dsimp [t]
    have h := mul_nonneg (sub_nonneg.mpr hmone)
      (show 0 ≤ (n : ℝ) + 1 / 2 by positivity)
    nlinarith only [h]
  refine ⟨t, htpos, hn.le.trans hnt, ?_⟩
  have hdiv : t / (m : ℝ) = (n : ℝ) + 1 / 2 := by
    apply (div_eq_iff (ne_of_gt hmpos)).2
    exact mul_comm _ _
  have hfloor : ⌊t / (m : ℝ)⌋₊ = n := by
    rw [hdiv]
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  have hcount : count m t = m * n := by
    simp [count, hfloor, nsmul_eq_mul]
  have herr : (count m t : ℝ) - t = -((m : ℝ) / 2) := by
    rw [hcount, Nat.cast_mul]
    dsimp [t]
    ring
  rw [herr, abs_neg, abs_of_nonneg (by positivity)]
  have hC : 2 * C < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  linarith
