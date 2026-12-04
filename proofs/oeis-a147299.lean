import OMAStatements.S_oeis_a147299

open OMA.S_oeis_a147299

theorem OMA.solution : type_of% @OMA.S_oeis_a147299.main := by
  intro n hn
  have hne : (Finset.Ioo 0 n).Nonempty := by
    refine ⟨1, Finset.mem_Ioo.mpr ⟨by decide, ?_⟩⟩
    omega
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup (Finset.Ioo 0 n) hne (radAt n)
  change IsGreatest (radAt n '' Set.Ioo 0 n) ((Finset.Ioo 0 n).sup (radAt n))
  refine ⟨⟨m, Finset.mem_Ioo.mp hm, heq.symm⟩, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact Finset.le_sup (f := radAt n) (Finset.mem_Ioo.mpr hk)
