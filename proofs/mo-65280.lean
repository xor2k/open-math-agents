import OMAStatements.S_mo_65280

private lemma dihedral_eq_one_of_cube_eq_one (g : DihedralGroup 0) (hg : g ^ 3 = 1) :
    g = 1 := by
  cases g with
  | r i =>
    rw [DihedralGroup.r_pow, ← DihedralGroup.r_zero] at hg
    have hi := DihedralGroup.r.inj hg
    have hi0 : i = 0 := (mul_eq_zero.mp hi).resolve_right (by decide)
    exact congrArg DihedralGroup.r hi0
  | sr i =>
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two,
      DihedralGroup.sr_mul_self, one_mul] at hg
    exact hg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by
  rintro ⟨π, _, _, s, hs⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hσ : σ ^ 3 = 1 := by
    ext i
    fin_cases i <;> decide
  have hsσ : s σ = 1 := by
    apply dihedral_eq_one_of_cube_eq_one
    rw [← map_pow, hσ, map_one]
  have h := DFunLike.congr_fun hs σ
  change π (s σ) = σ at h
  rw [hsσ, map_one] at h
  have hne : σ 0 ≠ 0 := by decide
  exact hne (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h.symm)
