import OMAStatements.S_mo_167379

open Matrix

section

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

-- Adapted from `splitStep` in proofs/mo-307460.lean.
private theorem split_range (f : V →ₗ[ℝ] W) :
    ∃ e : (LinearMap.ker f × LinearMap.range f) ≃ₗ[ℝ] V,
      ∀ p, f (e p) = (p.2 : W) := by
  let K := LinearMap.ker f
  obtain ⟨C, hC⟩ := K.exists_isCompl
  let q := K.quotientEquivOfIsCompl C hC
  let e := ((LinearEquiv.refl ℝ K).prodCongr (f.quotKerEquivRange.symm.trans q)).trans
    (K.prodEquivOfIsCompl C hC)
  refine ⟨e, ?_⟩
  rintro ⟨k, y⟩
  let c := q (f.quotKerEquivRange.symm y)
  change f ((k : V) + (c : V)) = (y : W)
  rw [map_add, show f (k : V) = 0 from k.property, zero_add]
  have hc : (Submodule.Quotient.mk (c : V) : V ⧸ K) = f.quotKerEquivRange.symm y :=
    Submodule.mk_quotientEquivOfIsCompl_apply hC _
  rw [← f.quotKerEquivRange_apply_mk (c : V), hc, LinearEquiv.apply_symm_apply]

private theorem exists_equiv_of_range_eq [FiniteDimensional ℝ V] (f g : V →ₗ[ℝ] W)
    (h : LinearMap.range f = LinearMap.range g) :
    ∃ e : V ≃ₗ[ℝ] V, ∀ x, g (e x) = f x := by
  obtain ⟨ef, hf⟩ := split_range f
  obtain ⟨eg, hg⟩ := split_range g
  have hk : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (LinearMap.ker g) := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    rw [h] at hf
    omega
  let ek := LinearEquiv.ofFinrankEq (LinearMap.ker f) (LinearMap.ker g) hk
  let er := LinearEquiv.ofEq _ _ h
  refine ⟨ef.symm.trans ((ek.prodCongr er).trans eg), fun x => ?_⟩
  let p := ef.symm x
  calc
    g (eg ((ek.prodCongr er) p)) = (p.2 : W) := hg _
    _ = f x := by rw [← hf p, show ef p = x from ef.apply_symm_apply x]

end

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  constructor
  · rintro ⟨P, hP, hedge⟩
    refine ⟨(P * M).row, hedge, ?_⟩
    rw [← range_vecMulLinear, ← range_vecMulLinear]
    change LinearMap.range (P * M).toLinearMapRight' = LinearMap.range M.toLinearMapRight'
    rw [Matrix.toLinearMapRight'_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr hP)
  · rintro ⟨rows, hedge, hspan⟩
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of rows
    have hrange : LinearMap.range A.vecMulLinear = LinearMap.range M.vecMulLinear := by
      rw [range_vecMulLinear, range_vecMulLinear, show A.row = rows from rfl]
      exact hspan
    obtain ⟨e, he⟩ := exists_equiv_of_range_eq A.vecMulLinear M.vecMulLinear hrange
    let P := e.toLinearMap.toMatrixRight'
    have hP : P.vecMulLinear = e.toLinearMap :=
      LinearMap.toMatrixRight'.symm_apply_apply e.toLinearMap
    have hPM : P * M = A := by
      apply Matrix.toLinearMapRight'.injective
      rw [Matrix.toLinearMapRight'_mul]
      change M.vecMulLinear.comp P.vecMulLinear = A.vecMulLinear
      rw [hP]
      exact LinearMap.ext he
    have hunit : IsUnit P := by
      apply Matrix.vecMul_surjective_iff_isUnit.mp
      change Function.Surjective P.vecMulLinear
      rw [hP]
      exact e.surjective
    exact ⟨P, hunit, by simpa [hPM, A] using hedge⟩
