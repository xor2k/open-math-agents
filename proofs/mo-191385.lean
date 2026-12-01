import OMAStatements.S_mo_191385

theorem OMA.solution : type_of% @OMA.S_mo_191385.main := by
  intro K _ _ _
  constructor
  · intro hArch x
    refine ⟨?_, ?_⟩
    · rintro y ⟨q, rfl, hqx⟩
      exact hqx
    · intro b hb
      by_contra! hbx
      obtain ⟨q, hbq, hqx⟩ := exists_rat_btwn hbx
      exact (not_lt_of_ge (hb ⟨q, rfl, hqx.le⟩)) hbq
  · intro hLUB
    apply archimedean_iff_nat_lt.mpr
    intro x
    have hx : x < x + 1 := lt_add_of_pos_right x zero_lt_one
    obtain ⟨_, ⟨q, rfl, _⟩, hxq⟩ := (lt_isLUB_iff (hLUB (x + 1))).mp hx
    obtain ⟨n, hqn⟩ := exists_nat_gt q
    have hqnK : (q : K) < n := by
      simpa only [Rat.cast_natCast] using (Rat.cast_lt (K := K)).mpr hqn
    exact ⟨n, hxq.trans hqnK⟩
