import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843

private lemma applyInstruction_eq (σ : ℤ → ℤ) (p : ℤ × Instruction) (v : ℤ) :
    applyInstruction σ p v = σ v +
      (if p = (v - 1, .right) then (1 : ℤ) else 0) +
      (if p = (v + 1, .left) then (1 : ℤ) else 0) -
      (if p = (v, .left) then (1 : ℤ) else 0) -
      (if p = (v, .right) then (1 : ℤ) else 0) := by
  rcases p with ⟨x, i⟩
  cases i <;> simp [applyInstruction] <;> split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [evolve]
  | cons p ps ih =>
    rw [evolve, ih (applyInstruction σ p), applyInstruction_eq]
    simp only [List.count_cons, beq_iff_eq, eq_comm (a := p)]
    push_cast
    omega
