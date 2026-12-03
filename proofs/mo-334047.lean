import OMAStatements.S_mo_334047

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  have mulVec_eq_sum (x : Fin (n + 1) → K) :
      (Matrix.of (fun i j : Fin (n + 1) => (1 : K) ^ (i.val * j.val))).mulVec x =
        fun _ => ∑ j, x j := by
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, one_pow, one_mul]
  constructor
  · intro x
    exact ⟨∑ j, x j, mulVec_eq_sum x⟩
  · intro c
    refine ⟨Pi.single (0 : Fin (n + 1)) c, ?_⟩
    rw [mulVec_eq_sum, Fintype.sum_pi_single']
