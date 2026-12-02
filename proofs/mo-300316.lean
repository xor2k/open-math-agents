import OMAStatements.S_mo_300316

open OMA.S_mo_300316

theorem OMA.solution : type_of% @OMA.S_mo_300316.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _
    constructor
    · have hsize : (n : ℂ) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      simp only [sprod, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one, smul_eq_mul]
      rw [Matrix.trace_mul_comm Y X]
      field_simp [hsize]
      ring
    · unfold sprod
      rw [add_comm (X * Y), Matrix.trace_mul_comm Y X]
  · intro X Y Z
    have htrace :
        Matrix.trace ((Z * X - X * Z) * Y) + Matrix.trace (X * (Z * Y - Y * Z)) = 0 := by
      simp only [sub_mul, mul_sub, Matrix.trace_sub, ← mul_assoc]
      rw [Matrix.trace_mul_cycle X Y Z]
      ring
    unfold sprod
    rw [sub_add_sub_comm, ← add_smul, ← mul_add, htrace, mul_zero, zero_smul, sub_zero]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    noncomm_ring
  · let i : Fin (n + 1) := ⟨0, by omega⟩
    let j : Fin (n + 1) := ⟨1, by omega⟩
    let k : Fin (n + 1) := ⟨2, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
    have hik : i ≠ k := by simp [i, k, Fin.ext_iff]
    refine ⟨Matrix.single i j 1, Matrix.single j k 1,
      Matrix.trace_single_eq_of_ne i j 1 hij, Matrix.trace_single_eq_of_ne j k 1 hjk, ?_⟩
    have hprod :
        sprod (Matrix.single i j 1) (Matrix.single j k 1) = Matrix.single i k 1 := by
      simp [sprod, hik, Ne.symm hik]
    rw [hprod]
    intro h
    have hentry := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => M i k) h
    simp at hentry
