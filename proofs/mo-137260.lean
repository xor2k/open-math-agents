import OMAStatements.S_mo_137260

open OMA.S_mo_137260

theorem OMA.solution : type_of% @OMA.S_mo_137260.main := by
  intro R M _ _ _ v hv h
  have mem (r : R) : r ∈ Module.annihilator R (Submodule.span R ({v} : Set M)) ↔ r • v = 0 := by
    rw [Module.mem_annihilator]
    constructor
    · exact fun f => f ⟨v, Submodule.subset_span (by simp)⟩ |> congrArg Subtype.val
    · intro hr x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
      apply Subtype.ext
      change r • x.val = (0 : M)
      rw [← ha, smul_comm, hr, smul_zero]
  constructor
  · intro he
    exact hv (by simpa using (mem 1).mp (by rw [he]; trivial))
  · intro a b hab
    rw [mem, mul_smul] at hab
    rw [mem, mem]
    by_cases hb : b • v = 0
    · exact Or.inr hb
    · exact Or.inl (h _ hb (fun r hr => by rw [smul_comm, hr, smul_zero]) a hab)
