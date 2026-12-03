import OMAStatements.S_mo_144206

open OMA.S_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have hmul (x : A) : eps * x = TrivSqZeroExt.inr x.fst := by
    apply TrivSqZeroExt.ext
    · simp [eps]
    · simp [eps, op_smul_eq_smul, smul_eq_mul]
  have hnil : eps * eps = 0 := by
    calc
      eps * eps = TrivSqZeroExt.inr eps.fst := hmul eps
      _ = 0 := by simp [eps]
  have hfst (x : A) (hx : eps * x = 0) : x.fst = 0 := by
    rw [hmul] at hx
    exact congrArg (fun z : A => z.snd) hx
  refine ⟨?_, hnil, ?_, ?_⟩
  · intro h
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg (fun z : A => z.snd) h)
  · intro x
    constructor
    · intro hx
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [hmul]
      apply TrivSqZeroExt.ext
      · simpa only [TrivSqZeroExt.fst_inr] using (hfst x hx).symm
      · rfl
    · rintro ⟨y, hy⟩
      rw [← hy, ← mul_assoc, hnil, zero_mul]
  · intro x hx h
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (hx.symm.trans (hfst x h))
