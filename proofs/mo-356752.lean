import OMAStatements.S_mo_356752

private lemma commutator_sub_smul_one (X Y : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    (X - a • 1) * (Y - b • 1) - (Y - b • 1) * (X - a • 1) = X * Y - Y * X := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, mul_comm b a]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_356752.main := by
  intro Cx Cy dC ax ay da omega degL degV hL hV Ax Ay FA Bx By FB
  refine ⟨?_, ?_⟩
  · dsimp only [FA, Ax, Ay]
    rw [commutator_sub_smul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Matrix.trace_sub, Matrix.trace_mul_comm Cx Cy,
      sub_self, add_zero, smul_eq_mul]
    ring
  · have hFB : FB = FA - (((degL : ℂ) * omega) • 1) + (((degV : ℂ) / 2 * omega) • 1) := by
      dsimp only [FB, FA, Bx, By, Ax, Ay]
      have hHalf : ((degV : ℂ) * omega) / 2 = (degV : ℂ) / 2 * omega := by ring
      simp only [commutator_sub_smul_one, hL, hV, hHalf]
      abel
    refine ⟨hFB, fun s => ?_⟩
    simp only [hFB, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
