import OMAStatements.S_mo_401265

open scoped LaurentSeries

/-- A derivation in characteristic `p` kills the `p`-th power of the adjoined
root, while the first Hasse derivative sends the Laurent parameter to one. -/
theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _ K x
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) x) hp.out.pos
  refine ⟨a, ha, ?_⟩
  intro L
  rintro ⟨D, hD⟩
  let b : L := ⟨a, IntermediateField.subset_adjoin K {a} (by simp)⟩
  have hb : b ^ p = algebraMap K L x := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    exact ha
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hpL : (p : L) = 0 := CharP.cast_eq_zero L p
  have hzero : D (b ^ p) = 0 := by
    simp only [Derivation.leibniz_pow, nsmul_eq_mul, hpL, zero_mul]
  have hx : LaurentSeries.hasseDeriv k 1 x = 1 := by
    simp [x, LaurentSeries.hasseDeriv_single]
  have hone : D (b ^ p) = 1 := by
    rw [hb, hD, hx, map_one]
  exact zero_ne_one (hzero.symm.trans hone)
