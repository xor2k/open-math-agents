import OMAStatements.S_mo_28358

open OMA.S_mo_28358

theorem OMA.solution : type_of% @OMA.S_mo_28358.main := by
  intro n hn V hV
  unfold IsSignedTournament at hV
  obtain ⟨hdiag, hoff, _⟩ := hV
  let A := V.map (fun x : ℤ => (x : ZMod 2))
  let J : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of (fun _ _ => 1)
  have hA : A = 1 + J := by
    apply Matrix.ext
    intro i j
    simp only [A, J, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst j
      rw [hdiag i, Matrix.one_apply_eq] <;> decide
    · rw [Matrix.one_apply_ne hij, zero_add]
      rcases hoff i j hij with h | h <;> rw [h] <;> decide
  have hJadd : J + J = 0 := by
    apply Matrix.ext
    intro i j
    simp only [J, Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply] <;> decide
  have hJmul : J * J = 0 := by
    apply Matrix.ext
    intro i j
    simpa only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] using
      (Even.natCast_zmod_two hn)
  have hSquare : A * A = 1 := by
    rw [hA]
    simp only [add_mul, mul_add, one_mul, mul_one, hJmul, add_zero, add_assoc, hJadd]
  have hdet : A.det * A.det = 1 := by
    rw [← Matrix.det_mul, hSquare, Matrix.det_one]
  apply ZMod.intCast_eq_one_iff_odd.mp
  rw [Int.cast_det]
  change A.det = 1
  simpa only [ZMod.neg_eq_self_mod_two, or_self] using (mul_self_eq_one_iff.mp hdet)
