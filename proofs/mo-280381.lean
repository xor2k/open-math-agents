import OMAStatements.S_mo_280381

open OMA.S_mo_280381

/-- Jason Starr's negative section on the first Hirzebruch surface has bidegree
`(0, 1)`. Its multiples have only one Cox monomial in each degree. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280381.main) := by
  intro h
  have hMon : Nonempty (Mon 1 0 1) := ⟨⟨(0, 0, 1, 0), by simp⟩⟩
  obtain ⟨m, hm⟩ := h 1 0 1 hMon Nat.zero_lt_one
  rw [Nat.mul_zero, Nat.mul_one] at hm
  let : Unique (Mon 1 0 m) :=
    { default := ⟨(0, 0, m, 0), by simp⟩
      uniq := by
        rintro ⟨⟨i, j, k, l⟩, hbase, hfiber⟩
        change i + j + 1 * l = 0 at hbase
        change k + l = m at hfiber
        obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = m ∧ l = 0 := by omega
        rfl }
  rw [Module.finrank_finsupp_self, Fintype.card_unique] at hm
  exact (Nat.lt_irrefl 1) hm
