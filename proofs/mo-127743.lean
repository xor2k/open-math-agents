import OMAStatements.S_mo_127743

open OMA.S_mo_127743

theorem OMA.solution : type_of% @OMA.S_mo_127743.main := by
  intro U A B C M N
  refine ⟨?_, ?_, ?_⟩
  · intro z _ i j
    simpa using (hasDerivAt_const z ((1 : Mat) i j))
  · intro hM hN z hz i j
    have productRule :
        HasDerivAt (fun t => (N t * M t) i j)
          (((C z * N z - N z * B z) * M z +
            N z * (B z * M z - M z * A z)) i j) z := by
      simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          (hN z hz i k).fun_mul (hM z hz k j))
    have derivative :
        (C z * N z - N z * B z) * M z + N z * (B z * M z - M z * A z) =
          C z * (N z * M z) - (N z * M z) * A z := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [derivative] at productRule
    exact productRule
  · intro hM y hy z hz i
    have productRule :
        HasDerivAt (fun t => (M t).mulVec (y t) i)
          (((B z * M z - M z * A z).mulVec (y z) +
            (M z).mulVec ((A z).mulVec (y z))) i) z := by
      simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          (hM z hz i k).fun_mul (hy z hz k))
    have derivative :
        (B z * M z - M z * A z).mulVec (y z) + (M z).mulVec ((A z).mulVec (y z)) =
          (B z).mulVec ((M z).mulVec (y z)) := by
      simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]
    rw [derivative] at productRule
    exact productRule
