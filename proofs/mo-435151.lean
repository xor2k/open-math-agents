import OMAStatements.S_mo_435151

open scoped BigOperators

/-- Normalization of a nonzero vector to the unit sphere versus scaling by a nonzero coordinate's
absolute value gives an equivalence between closed-hemisphere feasibility and linear feasibility
with one coordinate fixed to `1` or `-1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_435151.main := by
  intro k n x S
  constructor
  · rintro ⟨u, hu, hS⟩
    have hne : ∃ j : Fin (k + 1), u j ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (∑ j : Fin (k + 1), u j ^ 2) = 0 := by
        simp [h]
      linarith
    rcases hne with ⟨j, hj⟩
    refine ⟨j, fun l => u l / |u j|, ?_, ?_⟩
    · dsimp only
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · right
        rw [abs_of_neg hlt, div_neg, div_self (ne_of_lt hlt)]
      · left
        rw [abs_of_pos hgt, div_self (ne_of_gt hgt)]
    · intro i hi
      have hpos : 0 < |u j| := abs_pos.mpr hj
      have hsum : (∑ l, (u l / |u j|) * x i l) = (∑ l, u l * x i l) / |u j| := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hsum]
      exact div_nonneg (hS i hi) hpos.le
  · rintro ⟨j, v, hv, hS⟩
    have hvj2 : v j ^ 2 = 1 := by
      rcases hv with h1 | h1 <;> simp [h1]
    have hsum_pos : 0 < ∑ l : Fin (k + 1), v l ^ 2 := by
      have hle : v j ^ 2 ≤ ∑ l : Fin (k + 1), v l ^ 2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg (v l)) (Finset.mem_univ j)
      linarith
    set r := Real.sqrt (∑ l : Fin (k + 1), v l ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    refine ⟨fun l => v l / r, ?_, ?_⟩
    · have hr2 : r ^ 2 = ∑ l : Fin (k + 1), v l ^ 2 := Real.sq_sqrt hsum_pos.le
      simp_rw [div_pow, ← Finset.sum_div, hr2]
      exact div_self hsum_pos.ne'
    · intro i hi
      have hsum : (∑ l, (v l / r) * x i l) = (∑ l, v l * x i l) / r := by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hsum]
      exact div_nonneg (hS i hi) hr_pos.le
