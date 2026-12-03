import OMAStatements.S_arxiv_1807_09640

open OMA.S_arxiv_1807_09640

lemma OMA.exists_complex_sq (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := by
  obtain ⟨z, hz⟩ := Complex.isSquare w
  exact ⟨z, by simpa only [pow_two] using hz.symm⟩

lemma OMA.baseChange_on_squares (x y : ℂ) :
    baseChange (x ^ 2 + y ^ 2, x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2) ^ 2 / 8) =
      restrictedQuotient (x, y) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  all_goals dsimp [baseChange, restrictedQuotient] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  constructor
  · rintro ⟨s, t⟩
    refine Prod.ext rfl ?_
    change t - s ^ 2 / 8 + s ^ 2 / 8 = t
    ring
  · apply le_antisymm
    · rintro _ ⟨⟨s, t⟩, rfl⟩
      obtain ⟨d, hd⟩ := OMA.exists_complex_sq (s ^ 2 - 4 * (t + s ^ 2 / 8))
      let a := (s + d) / 2
      let b := (s - d) / 2
      have hsum : a + b = s := by
        dsimp [a, b]
        ring
      have hprod : a * b - (a + b) ^ 2 / 8 = t := by
        rw [hsum]
        calc
          a * b - s ^ 2 / 8 = (s ^ 2 - d ^ 2) / 4 - s ^ 2 / 8 := by
            dsimp [a, b]
            ring
          _ = t := by rw [hd]; ring
      obtain ⟨x, hx⟩ := OMA.exists_complex_sq a
      obtain ⟨y, hy⟩ := OMA.exists_complex_sq b
      refine ⟨(x, y), ?_⟩
      rw [← OMA.baseChange_on_squares x y, hx, hy, hprod, hsum]
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      exact ⟨_, OMA.baseChange_on_squares x y⟩
