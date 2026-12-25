import OMAStatements.S_mo_354764

open OMA.S_mo_354764

theorem OMA.solution : type_of% @OMA.S_mo_354764.main := by
  intro V W T _ _ _ _ _ _ p q A B hp hq
  constructor
  · intro h
    refine ⟨p '' A, ⟨?_, ?_⟩, ?_⟩
    · ext v
      obtain ⟨w, hw⟩ := hq (p v)
      constructor
      · rintro ⟨u, hu, he⟩
        exact (h v w hw.symm).mpr ((h u w (he.trans hw.symm)).mp hu)
      · exact fun hv => ⟨v, hv, rfl⟩
    · ext w
      constructor
      · rintro ⟨v, hv, he⟩
        exact (h v w he).mp hv
      · intro hw
        obtain ⟨v, hv⟩ := hp (q w)
        exact ⟨v, (h v w hv).mpr hw, hv⟩
    · rintro S ⟨hs, _⟩
      rw [← hs]
      ext t
      constructor
      · intro ht
        obtain ⟨v, rfl⟩ := hp t
        exact ⟨v, ht, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact hv
  · rintro ⟨S, ⟨rfl, rfl⟩, _⟩ v w he
    simp only [Set.mem_preimage, he]
