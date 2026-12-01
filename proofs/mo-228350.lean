import OMAStatements.S_mo_228350

open Set

theorem OMA.solution : type_of% @OMA.S_mo_228350.main := by
  refine ⟨fun a b f => ∃ k, EqOn f (fun _ => k) (Icc a b),
    fun a b f => (b - a) * max (f a) 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b f g hab hfg
    constructor
    · constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, hfg.symm.trans hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, hfg.trans hk⟩
    · change (b - a) * max (f a) 0 = (b - a) * max (g a) 0
      rw [hfg (left_mem_Icc.mpr hab)]
  · intro a b k _ hk
    exact ⟨⟨k, fun _ _ => rfl⟩, congrArg ((b - a) * ·) (max_eq_left hk)⟩
  · rintro a a' b' b f haa' _ hb'b ⟨k, hk⟩
    exact ⟨k, hk.mono (Icc_subset_Icc haa' hb'b)⟩
  · intro a b f g hab _ _ hfg
    exact mul_le_mul_of_nonneg_left (max_le_max (hfg a (left_mem_Icc.mpr hab)) le_rfl)
      (sub_nonneg.mpr hab)
  · rintro a b c f hab hbc ⟨k, hk⟩
    have hfa : f a = k := hk (left_mem_Icc.mpr (hab.trans hbc))
    have hfb : f b = k := hk ⟨hab, hbc⟩
    change (c - a) * max (f a) 0 = (b - a) * max (f a) 0 + (c - b) * max (f b) 0
    rw [hfa, hfb]
    ring
  · refine ⟨0, 1, fun _ => 1, fun _ => -1, by norm_num,
      ⟨1, fun _ _ => rfl⟩, ⟨-1, fun _ _ => rfl⟩, ⟨1 + (-1), fun _ _ => rfl⟩, ?_⟩
    norm_num [Pi.add_apply, max_def]
