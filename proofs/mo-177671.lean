import OMAStatements.S_mo_177671

open OMA.S_mo_177671

private theorem ctClause_cases {G : Type} [Group G] (v : ℕ → G) :
    ((∃ e ∈ ctClause.equations, e.Holds v) ∨
      (∃ e ∈ ctClause.inequalities, ¬ e.Holds v)) ↔
    (v 0 = 1 ∨ v 1 * v 2 = v 2 * v 1) ∨
      (v 0 * v 1 ≠ v 1 * v 0 ∨ v 0 * v 2 ≠ v 2 * v 0) := by
  simp [ctClause, Equation.Holds, Term.eval]

theorem OMA.solution : type_of% @OMA.S_mo_177671.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ¬ (2 ≤ 1)
    decide
  · intro G _
    constructor
    · intro hm x hx y z hxy hxz
      let v : ℕ → G := fun n => if n = 0 then x else if n = 1 then y else z
      have hv : (x = 1 ∨ y * z = z * y) ∨
          (x * y ≠ y * x ∨ x * z ≠ z * x) := by
        simpa [v] using (ctClause_cases v).mp (hm v)
      rcases hv with (h | h) | (h | h)
      · exact (hx h).elim
      · exact h
      · exact (h hxy).elim
      · exact (h hxz).elim
    · intro ht v
      apply (ctClause_cases v).mpr
      by_cases hx : v 0 = 1
      · exact Or.inl (Or.inl hx)
      by_cases hxy : v 0 * v 1 = v 1 * v 0
      · by_cases hxz : v 0 * v 2 = v 2 * v 0
        · exact Or.inl (Or.inr (ht (v 0) hx (v 1) (v 2) hxy hxz))
        · exact Or.inr (Or.inr hxz)
      · exact Or.inr (Or.inl hxy)
  · intro G _ ha x hx y z hxy hxz
    exact ha y z
  · intro G H _ _ _ _
    constructor
    · intro ht
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      obtain ⟨h, hh⟩ := exists_ne (1 : H)
      have hg' : ((g, 1) : G × H) ≠ 1 := fun e => hg (congrArg Prod.fst e)
      have hh' : ((1, h) : G × H) ≠ 1 := fun e => hh (congrArg Prod.snd e)
      constructor
      · intro y z
        have hc (a : G) : ((1, h) : G × H) * (a, 1) = (a, 1) * (1, h) := by
          apply Prod.ext <;> simp
        exact congrArg Prod.fst (ht (1, h) hh' (y, 1) (z, 1) (hc y) (hc z))
      · intro y z
        have hc (a : H) : ((g, 1) : G × H) * (1, a) = (1, a) * (g, 1) := by
          apply Prod.ext <;> simp
        exact congrArg Prod.snd (ht (g, 1) hg' (1, y) (1, z) (hc y) (hc z))
    · rintro ⟨hG, hH⟩ x hx y z hxy hxz
      exact Prod.ext (hG y.1 z.1) (hH y.2 z.2)
