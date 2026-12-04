import OMAStatements.S_mo_309658
open OMA.S_mo_309658

lemma oma_prod_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p q : Submodule ℝ V) (hpq : IsCompl p q) (x : p) (y : q) :
    p.prodEquivOfIsCompl q hpq (x, y) = (x : V) + (y : V) := by
  change (p.prodEquivOfIsCompl q hpq).toLinearMap (x, y) = _
  rw [Submodule.coe_prodEquivOfIsCompl]
  rfl

noncomputable def oma_domain {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] V) (p : Submodule ℝ V) (hp : IsCompl f.ker p) :
    (f.range × f.ker) ≃ₗ[ℝ] V :=
  (LinearEquiv.prodCongr
    (f.quotKerEquivRange.symm.trans (f.ker.quotientEquivOfIsCompl p hp))
    (LinearEquiv.refl ℝ f.ker)).trans (p.prodEquivOfIsCompl f.ker hp.symm)

lemma oma_domain_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] V) (p : Submodule ℝ V) (hp : IsCompl f.ker p)
    (r : f.range) (z : f.ker) :
    f (oma_domain f p hp (r, z)) = (r : V) := by
  let e := f.ker.quotientEquivOfIsCompl p hp
  let y : p := e (f.quotKerEquivRange.symm r)
  change f (p.prodEquivOfIsCompl f.ker hp.symm (y, z)) = _
  rw [oma_prod_apply, map_add, LinearMap.mem_ker.mp z.property, add_zero]
  have hy : e.symm y = f.quotKerEquivRange.symm r := e.symm_apply_apply _
  rw [Submodule.quotientEquivOfIsCompl_symm_apply] at hy
  rw [← f.quotKerEquivRange_apply_mk, hy, LinearEquiv.apply_symm_apply]

lemma oma_equiv_of_range_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (f g : V →ₗ[ℝ] V)
    (h : Module.finrank ℝ f.range = Module.finrank ℝ g.range) :
    ∃ a b : V ≃ₗ[ℝ] V, ∀ x, g (b x) = a (f x) := by
  obtain ⟨p, hp⟩ := f.ker.exists_isCompl
  obtain ⟨q, hq⟩ := g.ker.exists_isCompl
  obtain ⟨s, hs⟩ := f.range.exists_isCompl
  obtain ⟨t, ht⟩ := g.range.exists_isCompl
  have hk : Module.finrank ℝ f.ker = Module.finrank ℝ g.ker := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    omega
  have hc : Module.finrank ℝ s = Module.finrank ℝ t := by
    have hf := Submodule.finrank_add_eq_of_isCompl hs
    have hg := Submodule.finrank_add_eq_of_isCompl ht
    omega
  let er : f.range ≃ₗ[ℝ] g.range := LinearEquiv.ofFinrankEq _ _ h
  let ek : f.ker ≃ₗ[ℝ] g.ker := LinearEquiv.ofFinrankEq _ _ hk
  let ec : s ≃ₗ[ℝ] t := LinearEquiv.ofFinrankEq _ _ hc
  let df := oma_domain f p hp
  let dg := oma_domain g q hq
  let cf := f.range.prodEquivOfIsCompl s hs
  let cg := g.range.prodEquivOfIsCompl t ht
  let a := (cf.symm.trans (LinearEquiv.prodCongr er ec)).trans cg
  let b := (df.symm.trans (LinearEquiv.prodCongr er ek)).trans dg
  have ha (r : f.range) : a (r : V) = (er r : V) := by
    have hf : cf (r, 0) = (r : V) := by
      change f.range.prodEquivOfIsCompl s hs (r, 0) = _
      rw [oma_prod_apply]
      simp
    rw [← hf]
    change cg (LinearEquiv.prodCongr er ec (cf.symm (cf (r, 0)))) = _
    rw [cf.symm_apply_apply]
    change g.range.prodEquivOfIsCompl t ht (er r, ec 0) = _
    rw [map_zero, oma_prod_apply]
    simp
  refine ⟨a, b, ?_⟩
  intro x
  obtain ⟨⟨r, z⟩, rfl⟩ := df.surjective x
  change g (dg (LinearEquiv.prodCongr er ek (df.symm (df (r, z))))) = a (f (df (r, z)))
  rw [df.symm_apply_apply]
  change g (oma_domain g q hq (er r, ek z)) = a (f (oma_domain f p hp (r, z)))
  rw [oma_domain_apply, oma_domain_apply, ha]

noncomputable def oma_matrix_unit {d : ℕ} (a : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    Matrix.GeneralLinearGroup (Fin d) ℝ :=
  Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom (LinearMap.GeneralLinearGroup.ofLinearEquiv a)

lemma oma_toLin_unit {d : ℕ} (a : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    Matrix.toLin' (oma_matrix_unit a : Matrix (Fin d) (Fin d) ℝ) = a.toLinearMap := by
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' a.toLinearMap) = a.toLinearMap
  rw [← LinearMap.toMatrixAlgEquiv'_symm, AlgEquiv.symm_apply_apply]

theorem OMA.solution : type_of% @OMA.S_mo_309658.main := by
  intro d k C C' _ _
  constructor
  · rintro ⟨A, B, rfl⟩
    let a : Matrix (Fin d) (Fin d) ℝ := A
    let ai : Matrix (Fin d) (Fin d) ℝ := (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ)
    let b : Matrix (Fin d) (Fin d) ℝ := B
    let bi : Matrix (Fin d) (Fin d) ℝ := (B⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ)
    change C.rank = (a * C * bi).rank
    have ha : ai * a = 1 := A.inv_val
    have hb : bi * b = 1 := B.inv_val
    have hc : ai * (a * C * bi) * b = C := by
      rw [← mul_assoc ai (a * C), ← mul_assoc ai a, ha, one_mul, mul_assoc C, hb, mul_one]
    apply le_antisymm
    · calc
        C.rank = (ai * (a * C * bi) * b).rank := congrArg Matrix.rank hc.symm
        _ ≤ (ai * (a * C * bi)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (a * C * bi).rank := Matrix.rank_mul_le_right _ _
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · intro h
    obtain ⟨a, b, hab⟩ := oma_equiv_of_range_finrank (Matrix.toLin' C) (Matrix.toLin' C') (by
      exact h)
    refine ⟨oma_matrix_unit a, (oma_matrix_unit b.symm)⁻¹, ?_⟩
    rw [inv_inv]
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, oma_toLin_unit, oma_toLin_unit]
    apply LinearMap.ext
    intro x
    have hx := hab (b.symm x)
    rw [b.apply_symm_apply] at hx
    exact hx
