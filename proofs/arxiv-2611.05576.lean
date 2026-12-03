import OMAStatements.S_arxiv_2611_05576

open OMA.S_arxiv_2611_05576

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05576.main := by
  intro p r hp _hr
  let A : ℝ := 4 * p + 2 * p ^ 2
  let B : ℝ := p ^ 4 + 2 * p ^ 3 - p ^ 2
  let Δ : ℝ := A ^ 2 / 4 + A * p - B
  let c : ℝ := p + A / 2
  let s : ℝ := Real.sqrt Δ
  change (0 ≤ A * r - B ∧ r - p ≤ Real.sqrt (A * r - B)) ↔
    (if p < Real.sqrt 5 then B / A ≤ r ∧ r ≤ c + s
      else c - s ≤ r ∧ r ≤ c + s)
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hΔ : 0 ≤ Δ := by
    have h : Δ = p ^ 2 * (4 * p + 9) := by
      dsimp [Δ, A, B]
      ring
    rw [h]
    positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ
  have hsq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      x ^ 2 ≤ y ^ 2 ↔ x ≤ y := by
    constructor
    · intro h
      by_contra! hxy
      have hprod : 0 < (x - y) * (x + y) :=
        mul_pos (sub_pos.mpr hxy)
          (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hy hxy) hy)
      nlinarith only [h, hprod]
    · intro h
      have hprod : 0 ≤ (y - x) * (y + x) :=
        mul_nonneg (sub_nonneg.mpr h) (add_nonneg hy hx)
      nlinarith only [hprod]
  have hinterval (x : ℝ) :
      (x - p) ^ 2 ≤ A * x - B ↔ c - s ≤ x ∧ x ≤ c + s := by
    have hfactor :
        (x - (c - s)) * (c + s - x) = A * x - B - (x - p) ^ 2 := by
      calc
        _ = s ^ 2 - (x - c) ^ 2 := by ring
        _ = _ := by
          rw [hs2]
          dsimp [c, Δ]
          ring
    constructor
    · intro h
      have hprod : 0 ≤ (x - (c - s)) * (c + s - x) := by
        rw [hfactor]
        exact sub_nonneg.mpr h
      constructor
      · by_contra! hl
        have hu : 0 < c + s - x := by linarith only [hl, hs]
        exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos (sub_neg.mpr hl) hu)
      · by_contra! hu
        have hl : 0 < x - (c - s) := by linarith only [hu, hs]
        exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hl (sub_neg.mpr hu))
    · rintro ⟨hl, hu⟩
      have hprod := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
      rw [hfactor] at hprod
      exact sub_nonneg.mp hprod
  have hdiv : B / A ≤ r ↔ 0 ≤ A * r - B := by
    rw [div_le_iff₀ hA, sub_nonneg, mul_comm r A]
  have hroot (hq : 0 ≤ A * r - B) (hpr : p ≤ r) :
      r - p ≤ Real.sqrt (A * r - B) ↔ (r - p) ^ 2 ≤ A * r - B := by
    have h := hsq (r - p) (Real.sqrt (A * r - B))
      (sub_nonneg.mpr hpr) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hq] at h
    exact h.symm
  have hbelow (hrp : r ≤ p) : r - p ≤ Real.sqrt (A * r - B) :=
    (sub_nonpos.mpr hrp).trans (Real.sqrt_nonneg _)
  have hAtP : A * p - B = p ^ 2 * (5 - p ^ 2) := by
    dsimp [A, B]
    ring
  have hfive : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  have hfive2 : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  by_cases hp5 : p < Real.sqrt (5 : ℝ)
  · rw [if_pos hp5]
    have hp2 : p ^ 2 ≤ (Real.sqrt (5 : ℝ)) ^ 2 :=
      (hsq p _ hp.le hfive).mpr hp5.le
    rw [hfive2] at hp2
    have hqp : 0 ≤ A * p - B := by
      rw [hAtP]
      exact mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp2)
    have hpInterval : c - s ≤ p ∧ p ≤ c + s :=
      (hinterval p).mp (by simpa using hqp)
    constructor
    · rintro ⟨hq, hineq⟩
      refine ⟨hdiv.mpr hq, ?_⟩
      by_cases hpr : p ≤ r
      · exact ((hinterval r).mp ((hroot hq hpr).mp hineq)).2
      · exact (le_of_not_ge hpr).trans hpInterval.2
    · rintro ⟨hbr, hu⟩
      have hq := hdiv.mp hbr
      refine ⟨hq, ?_⟩
      by_cases hpr : p ≤ r
      · exact (hroot hq hpr).mpr ((hinterval r).mpr ⟨hpInterval.1.trans hpr, hu⟩)
      · exact hbelow (le_of_not_ge hpr)
  · rw [if_neg hp5]
    have hp2 : (Real.sqrt (5 : ℝ)) ^ 2 ≤ p ^ 2 :=
      (hsq _ p hfive hp.le).mpr (le_of_not_gt hp5)
    rw [hfive2] at hp2
    have hqp : A * p - B ≤ 0 := by
      rw [hAtP]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) (sub_nonpos.mpr hp2)
    constructor
    · rintro ⟨hq, hineq⟩
      have hpr : p ≤ r := by
        by_contra! h
        have hmul := mul_lt_mul_of_pos_left h hA
        linarith only [hmul, hqp, hq]
      exact (hinterval r).mp ((hroot hq hpr).mp hineq)
    · intro h
      have hsqBound := (hinterval r).mpr h
      have hq := (sq_nonneg (r - p)).trans hsqBound
      refine ⟨hq, ?_⟩
      by_cases hpr : p ≤ r
      · exact (hroot hq hpr).mpr hsqBound
      · exact hbelow (le_of_not_ge hpr)
