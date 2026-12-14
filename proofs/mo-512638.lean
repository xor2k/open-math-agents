import OMAStatements.S_mo_512638

theorem OMA.solution : type_of% @OMA.S_mo_512638.main := by
  intro A P hne _ hpd
  let f : P → A := fun s => (hne s s.2).some
  have hf : ∀ s : P, f s ∈ (s : Set A) := fun s => (hne s s.2).some_mem
  refine ⟨f, ?_, hf⟩
  intro s t hst
  refine Subtype.ext (hpd.elim_set s.2 t.2 (f s) (hf s) ?_)
  rw [hst]
  exact hf t
