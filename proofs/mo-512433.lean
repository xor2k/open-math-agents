import OMAStatements.S_mo_512433

/- Compact unit tangent bundle argument for Question 1. Continuous vertical curvature positive on the zero set of a nonnegative pullback becomes uniformly positive after adding a single multiple of the pullback. Construction of the metric is outside the lemma. -/
open OMA.S_mo_512433

theorem OMA.solution : type_of% @OMA.S_mo_512433.main := by
  intro X _ _ a b ha hb hn hv
  by_cases h : Set.Nonempty {x | a x ≤ 0}
  · obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn
      ⟨h.choose, Set.mem_univ _⟩ ha.continuousOn
    obtain ⟨y, hy, ly⟩ := (isClosed_le ha continuous_const).isCompact.exists_isMinOn h hb.continuousOn
    have pos : 0 < b y := (hn y).lt_of_ne (fun e => (not_lt_of_ge hy) (hv y e.symm))
    let C := (1 + |a x|) / b y
    have cp : 0 < C := by unfold C; positivity
    obtain ⟨z, _, lz⟩ := isCompact_univ.exists_isMinOn
      ⟨x, Set.mem_univ _⟩ (ha.add ((continuous_const (y := C)).mul hb)).continuousOn
    refine ⟨C, a z + C * b z, cp, ?_, fun w => lz (Set.mem_univ w)⟩
    by_cases hz : a z ≤ 0
    · have eq : C * b y = 1 + |a x| := div_mul_cancel₀ _ pos.ne'
      have le : a x ≤ a z := hx (Set.mem_univ z)
      have lb : b y ≤ b z := ly hz
      nlinarith [neg_le_abs (a x)]
    · exact add_pos_of_pos_of_nonneg (lt_of_not_ge hz) (mul_nonneg cp.le (hn z))
  · cases isEmpty_or_nonempty X with
    | inl he => exact ⟨1, 1, one_pos, one_pos, fun x => isEmptyElim x⟩
    | inr he =>
      obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn ⟨he.some, Set.mem_univ _⟩ ha.continuousOn
      exact ⟨1, a x, one_pos, lt_of_not_ge (fun e => h ⟨x,e⟩), fun w =>
        le_add_of_le_of_nonneg (hx (Set.mem_univ w)) (mul_nonneg zero_le_one (hn w))⟩
