import OMAStatements.S_mo_294898

open Configuration OMA.S_mo_294898

-- The squared norm counts the points of a line, and the dot product counts common points.
theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L instMem instP instL instPlane instDec
  let d : ℝ := (ProjectivePlane.order P L : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hweight : (1 / Real.sqrt d) ^ 2 = 1 / d := by
    rw [div_pow, one_pow, Real.sq_sqrt hd.le]
  have hnorm (l : L) : ∑ p, vec P L l p ^ 2 = 1 := by
    -- The line cardinality calculation is adapted from `incidence_bound` in proofs/mo-203533.lean.
    have hcard : (Finset.univ.filter (fun p : P => p ∈ l)).card =
        ProjectivePlane.order P L + 1 := by
      calc
        _ = pointCount P l := by
          rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ = _ := ProjectivePlane.pointCount_eq P l
    calc
      (∑ p, vec P L l p ^ 2) = ∑ p, if p ∈ l then 1 / d else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p ∈ l
        · simpa only [vec, if_pos hp] using hweight
        · simp [vec, hp]
      _ = 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        change d * (1 / d) = 1
        exact mul_one_div_cancel hd.ne'
  have hinner (l l' : L) (hne : l ≠ l') :
      ∑ p, vec P L l p * vec P L l' p = 1 / d := by
    -- The sum over the unique intersection is adapted from `incidence_bound` in proofs/mo-203533.lean.
    obtain ⟨c, hc, hunique⟩ := HasPoints.existsUnique_point P L l l' hne
    rw [Finset.sum_eq_single c]
    · simpa only [vec, if_pos hc.1, if_pos hc.2, ← pow_two] using hweight
    · intro p _ hpc
      by_cases hp : p ∈ l
      · have hp' : p ∉ l' := fun hp' => hpc (hunique p ⟨hp, hp'⟩)
        simp [vec, hp']
      · simp [vec, hp]
    · simp
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, hnorm, hinner⟩
  intro l l' heq
  by_contra hne
  have h := hinner l l' hne
  rw [← heq] at h
  simp_rw [← pow_two] at h
  rw [hnorm] at h
  have horder := ProjectivePlane.one_lt_order P L
  have hd' : (1 : ℝ) < d := by
    have : (1 : ℝ) < (ProjectivePlane.order P L : ℝ) := by exact_mod_cast horder
    dsimp [d]
    linarith
  exact (ne_of_lt (div_lt_one hd |>.mpr hd')) h.symm
