import OMAStatements.S_mo_369601

open OMA.S_mo_369601

private abbrev P := Equiv.Perm (Fin 4)
private abbrev A := MonoidAlgebra ℚ P

private def row : Fin 4 → Fin 4 := ![0, 1, 1, 3]
private def col : Fin 4 → Fin 4 := ![0, 0, 2, 2]

private def s : P := Equiv.swap 1 2
private def t : P := Equiv.swap 0 1
private def u : P := Equiv.swap 2 3

private lemma eq_perm_iff (g h : P) :
    g = h ↔ g 0 = h 0 ∧ g 1 = h 1 ∧ g 2 = h 2 ∧ g 3 = h 3 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    apply Equiv.ext
    intro i
    fin_cases i <;> assumption

private lemma row_zero (i : Fin 4) : row i = row 0 ↔ i = 0 := by
  fin_cases i <;> decide

private lemma row_three (i : Fin 4) : row i = row 3 ↔ i = 3 := by
  fin_cases i <;> decide

private lemma row_middle (i : Fin 4) (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    row i = row j ↔ i = 1 ∨ i = 2 := by
  rcases hj with rfl | rfl <;> fin_cases i <;> decide

private lemma col_left (i : Fin 4) (j : Fin 4) (hj : j = 0 ∨ j = 1) :
    col i = col j ↔ i = 0 ∨ i = 1 := by
  rcases hj with rfl | rfl <;> fin_cases i <;> decide

private lemma col_right (i : Fin 4) (j : Fin 4) (hj : j = 2 ∨ j = 3) :
    col i = col j ↔ i = 2 ∨ i = 3 := by
  rcases hj with rfl | rfl <;> fin_cases i <;> decide

private lemma row_stabilizer (g : P) :
    (∀ i, row (g i) = row i) ↔ g = 1 ∨ g = s := by
  constructor
  · intro h
    have h0 := (row_zero (g 0)).mp (h 0)
    have h3 := (row_three (g 3)).mp (h 3)
    have h1 := (row_middle (g 1) 1 (Or.inl rfl)).mp (h 1)
    have h2 := (row_middle (g 2) 2 (Or.inr rfl)).mp (h 2)
    have hn : g 1 ≠ g 2 := g.injective.ne (by decide)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hn (h1.trans h2.symm)).elim
    · exact Or.inl ((eq_perm_iff _ _).mpr ⟨h0, h1, h2, h3⟩)
    · exact Or.inr ((eq_perm_iff _ _).mpr ⟨h0, h1, h2, h3⟩)
    · exact (hn (h1.trans h2.symm)).elim
  · rintro (rfl | rfl) <;> intro i <;> fin_cases i <;> decide

private lemma col_stabilizer (g : P) :
    (∀ i, col (g i) = col i) ↔ g = 1 ∨ g = t ∨ g = u ∨ g = t * u := by
  constructor
  · intro h
    have h0 := (col_left (g 0) 0 (Or.inl rfl)).mp (h 0)
    have h1 := (col_left (g 1) 1 (Or.inr rfl)).mp (h 1)
    have h2 := (col_right (g 2) 2 (Or.inl rfl)).mp (h 2)
    have h3 := (col_right (g 3) 3 (Or.inr rfl)).mp (h 3)
    have hn₁ : g 0 ≠ g 1 := g.injective.ne (by decide)
    have hn₂ : g 2 ≠ g 3 := g.injective.ne (by decide)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      first
      | exact (hn₁ (h0.trans h1.symm)).elim
      | exact (hn₂ (h2.trans h3.symm)).elim
      | exact Or.inl ((eq_perm_iff _ _).mpr ⟨h0, h1, h2, h3⟩)
      | exact Or.inr (Or.inr (Or.inl ((eq_perm_iff _ _).mpr ⟨h0, h1, h2, h3⟩)))
      | exact Or.inr (Or.inl ((eq_perm_iff _ _).mpr ⟨h0, h1, h2, h3⟩))
      | exact Or.inr (Or.inr (Or.inr ((eq_perm_iff _ _).mpr ⟨h0, h1, h2, h3⟩)))
  · rintro (rfl | rfl | rfl | rfl) <;> intro i <;> fin_cases i <;> decide

private lemma row_filter :
    Finset.univ.filter (fun g : P => ∀ i, row (g i) = row i) = {1, s} := by
  ext g
  simp [row_stabilizer]

private lemma col_filter :
    Finset.univ.filter (fun g : P => ∀ i, col (g i) = col i) = {1, t, u, t * u} := by
  ext g
  simp [col_stabilizer]

private noncomputable abbrev term (g : P) (r : ℚ) : A := MonoidAlgebra.single g r

private lemma young_expand :
    young row col =
      (term 1 1 + term s 1) *
        (term 1 1 + (term t (-1) + (term u (-1) + term (t * u) 1))) := by
  have hs : (1 : P) ≠ s := by decide
  have h1t : (1 : P) ≠ t := by decide
  have h1u : (1 : P) ≠ u := by decide
  have h1tu : (1 : P) ≠ t * u := by decide
  have htu : t ≠ u := by decide
  have httu : t ≠ t * u := by decide
  have hutu : u ≠ t * u := by decide
  have ht : (Equiv.Perm.sign t : ℚ) = -1 := by
    rw [t, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    norm_num
  have hu : (Equiv.Perm.sign u : ℚ) = -1 := by
    rw [u, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    norm_num
  unfold young
  rw [row_filter, col_filter]
  simp [Finset.sum_insert, hs, h1t, h1u, h1tu, htu, httu, hutu, ht, hu]

private lemma term_apply (g h : P) (r : ℚ) :
    (term g r).coeff h =
      if g 0 = h 0 ∧ g 1 = h 1 ∧ g 2 = h 2 ∧ g 3 = h 3 then r else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_perm_iff]

private def p : P := (t * u) * s

private lemma young_at : (young row col).coeff p = 0 := by
  rw [young_expand]
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, Finsupp.add_apply, term_apply]
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma young_square_at : (young row col * young row col).coeff p = 1 := by
  rw [young_expand]
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, Finsupp.add_apply, term_apply]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369601.main) := by
  intro h
  have transverse : ∀ i j, row i = row j → col i = col j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨c, hc⟩ := h 4 (by decide) row col transverse
  have he := congrArg (fun f : A => f.coeff p) hc
  change (young row col * young row col).coeff p = (c • young row col).coeff p at he
  rw [young_square_at, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, young_at, smul_zero] at he
  norm_num at he
