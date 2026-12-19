import OMAStatements.S_mo_218156

open OMA.S_mo_218156

theorem OMA.solution : type_of% @OMA.S_mo_218156.main := by
  rintro ⟨W, _, hW⟩
  have hc : NPComplete cnfSAT :=
    ⟨⟨id, ⟨Turing.idComputableInPolyTime id⟩, fun _ => Iff.rfl⟩, fun _ h => h⟩
  have he : [] ∈ cnfSAT :=
    ⟨[], rfl, fun _ => false, by simp⟩
  obtain ⟨f, ⟨_, _, himage⟩, _, hlt⟩ := hW cnfSAT hc
  rw [← himage] at he
  obtain ⟨w, hw, hfw⟩ := he
  have h := hlt w hw
  rw [hfw] at h
  exact False.elim (Nat.not_lt_zero _ h)
