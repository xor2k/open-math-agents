import OMAStatements.S_mo_57701

open ExteriorAlgebra OMA.S_mo_57701

theorem OMA.solution : type_of% @OMA.S_mo_57701.main := by
  intro R M _ _ _
  have swap (x y : M) : ι R x * ι R y = -(ι R y * ι R x) :=
    eq_neg_iff_add_eq_zero.mpr (ι_add_mul_swap x y)
  have cons (x : M) (xs : List M) :
      wedgeList R (x :: xs) = ι R x * wedgeList R xs := by
    simp [wedgeList]
  have slide (x : M) (ys : List M) :
      ι R x * wedgeList R ys =
        (-1 : R) ^ ys.length • (wedgeList R ys * ι R x) := by
    induction ys with
    | nil => simp [wedgeList]
    | cons y ys ih =>
      rw [cons, ← mul_assoc, swap, neg_mul, mul_assoc, ih, mul_smul_comm,
        List.length_cons, pow_succ', mul_smul, neg_one_smul, mul_assoc]
  refine ⟨swap, ?_⟩
  intro xs ys
  induction xs with
  | nil => simp [wedgeList]
  | cons x xs ih =>
    rw [cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, slide, smul_mul_assoc,
      mul_assoc, List.length_cons, Nat.succ_mul, pow_add, mul_smul]
