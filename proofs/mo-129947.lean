import OMAStatements.S_mo_129947

theorem OMA.solution : type_of% @OMA.S_mo_129947.main := by
  intro N
  refine ⟨?_, MonoidHom.normal_ker _⟩
  apply Set.ext
  intro A
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff]
  change (∀ i j, (A i j : ZMod N) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) ↔
    ∀ i j, (N : ℤ) ∣ (A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
  simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero, Matrix.one_apply, apply_ite]
