import OMAStatements.S_mo_356819

private lemma upper_pow_entries (p k : ℕ) (a b c : ZMod p) :
    (OMA.S_mo_356819.upper p a b c ^ k) 0 0 = a ^ k ∧
    (OMA.S_mo_356819.upper p a b c ^ k) 1 0 = 0 ∧
    (OMA.S_mo_356819.upper p a b c ^ k) 1 1 = b ^ k ∧
    (a - b) * (OMA.S_mo_356819.upper p a b c ^ k) 0 1 = c * (a ^ k - b ^ k) := by
  induction k with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rcases ih with ⟨h00, h10, h11, h01⟩
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    have hM00 : OMA.S_mo_356819.upper p a b c 0 0 = a := rfl
    have hM01 : OMA.S_mo_356819.upper p a b c 0 1 = c := rfl
    have hM10 : OMA.S_mo_356819.upper p a b c 1 0 = 0 := rfl
    have hM11 : OMA.S_mo_356819.upper p a b c 1 1 = b := rfl
    rw [hM00, hM01, hM10, hM11, h00, h10, h11]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · calc
        (a - b) * (a ^ k * c + (OMA.S_mo_356819.upper p a b c ^ k) 0 1 * b)
            = (a - b) * a ^ k * c + ((a - b) * (OMA.S_mo_356819.upper p a b c ^ k) 0 1) * b := by ring
        _ = (a - b) * a ^ k * c + (c * (a ^ k - b ^ k)) * b := by rw [h01]
        _ = c * (a ^ (k + 1) - b ^ (k + 1)) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  have h := upper_pow_entries p k a b c
  exact ⟨h.1, h.2.2.2⟩
