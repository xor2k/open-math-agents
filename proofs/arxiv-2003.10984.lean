import OMAStatements.S_arxiv_2003_10984

open OMA.S_arxiv_2003_10984

private theorem dividesQuadratic_of_fourPointCondition {d : ℤ}
    (h : fourPointCondition d) : dividesQuadratic d := by
  obtain ⟨n, a, _, heq⟩ := h
  refine ⟨3 * n + 1, 3 * a ^ 2, ?_⟩
  calc
    2 * (3 * n + 1) ^ 2 + 2 * (3 * n + 1) + 2 = 3 * (6 * n ^ 2 + 6 * n + 2) := by ring
    _ = d * (3 * a ^ 2) := by rw [← heq]; ring

private theorem twoPointCondition_42 : twoPointCondition 42 :=
  ⟨4, 1, by norm_num, by norm_num⟩

private theorem not_fourPointCondition_42 : ¬ fourPointCondition 42 := by
  rintro ⟨n, a, _, heq⟩
  have hdiv : (3 : ℤ) ∣ 2 := ⟨14 * a ^ 2 - 2 * n ^ 2 - 2 * n, by linarith⟩
  norm_num at hdiv

/-- Multiplication by $73-12\sqrt{37}$ preserves the norm of $x+2a\sqrt{37}$
and decreases the positive coefficient parameter $a$ after replacing $x$ by $|x|$. -/
private theorem no_pell_solution (a : ℕ) (x : ℤ) : x ^ 2 - 148 * (a : ℤ) ^ 2 ≠ -3 := by
  induction a using Nat.strong_induction_on generalizing x with
  | _ a ih =>
    intro heq
    by_cases ha0 : a = 0
    · subst a
      simp at heq
      nlinarith [sq_nonneg x]
    have ha : 1 ≤ (a : ℤ) := by omega
    let u : ℤ := |x|
    have hu : 0 ≤ u := abs_nonneg x
    have hnorm : u ^ 2 - 148 * (a : ℤ) ^ 2 = -3 := by
      simpa only [u, sq_abs] using heq
    have haSq : (1 : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 :=
      (sq_le_sq₀ (by norm_num) (by omega)).2 ha
    have hlower : 12 * (a : ℤ) < u :=
      (sq_lt_sq₀ (by positivity) hu).1 (by nlinarith only [hnorm, haSq])
    have hupper : 6 * u < 73 * (a : ℤ) :=
      (sq_lt_sq₀ (by positivity) (by positivity)).1
        (by nlinarith only [hnorm, haSq])
    let b : ℤ := 73 * (a : ℤ) - 6 * u
    have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by dsimp [b]; omega)
    have hba : b.toNat < a := by
      dsimp [b] at hb
      omega
    apply ih b.toNat hba (73 * u - 888 * (a : ℤ))
    rw [hb]
    calc
      (73 * u - 888 * (a : ℤ)) ^ 2 - 148 * b ^ 2 = u ^ 2 - 148 * (a : ℤ) ^ 2 := by
        dsimp [b]
        ring
      _ = -3 := hnorm

private theorem not_twoPointCondition_74 : ¬ twoPointCondition 74 := by
  rintro ⟨n, a, _, heq⟩
  apply no_pell_solution a.natAbs (2 * n + 1)
  rw [Int.natCast_natAbs, sq_abs]
  nlinarith only [heq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10984.main := by
  have hadm42 : admissible 42 := by norm_num [admissible]
  have hfour74 : fourPointCondition 74 := ⟨3, 1, by norm_num, by norm_num⟩
  refine ⟨fun _ _ h => dividesQuadratic_of_fourPointCondition h, ?_, ?_, ?_⟩
  · exact ⟨42, hadm42, ⟨4, 1, by norm_num⟩, not_fourPointCondition_42⟩
  · exact ⟨42, hadm42, twoPointCondition_42, not_fourPointCondition_42⟩
  · exact ⟨74, by norm_num [admissible], hfour74, not_twoPointCondition_74⟩
