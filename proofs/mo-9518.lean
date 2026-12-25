import OMAStatements.S_mo_9518

open OMA.S_mo_9518

namespace F243b

/-- A real endomorphism commuting with a complex structure has nonnegative determinant. -/
lemma det_nonneg_of_commute {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (J A : E →ₗ[ℝ] E) (hJ : J * J = -1) (hA : ∀ x, A (J x) = J (A x)) :
    0 ≤ LinearMap.det A := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ E := Complex.liftAux J hJ
  letI : Module ℂ E := Module.compHom E φ.toRingHom
  have hsm : ∀ (z : ℂ) (x : E), z • x = z.re • x + z.im • J x := by
    intro z x
    change φ z x = _
    simp [φ, Complex.liftAux_apply]
  haveI : IsScalarTower ℝ ℂ E := ⟨fun r z x => by
    rw [hsm, hsm]
    simp [smul_add, mul_smul]⟩
  haveI : FiniteDimensional ℂ E := Module.Finite.right ℝ ℂ E
  let A2 : E →ₗ[ℂ] E :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := fun z x => by
        simp only [RingHom.id_apply]
        rw [hsm, hsm, map_add, map_smul, map_smul, hA] }
  have h1 : A2.restrictScalars ℝ = A := by
    ext x; rfl
  have h2 := LinearMap.det_restrictScalars (R := ℝ) (S := ℂ) (f := A2)
  rw [h1] at h2
  rw [h2, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

end F243b

open F243b

theorem OMA.solution : type_of% @OMA.S_mo_9518.main := by
  intro E _ _ _ J v p hJ hdJ hdv
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    unfold bracket lieJ
    rw [fderiv_clm_apply hdJ hw]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
    abel
  · intro hv hL
    have hcomm : (fderiv ℝ v p).comp (J p) = (J p).comp (fderiv ℝ v p) := by
      unfold lieJ at hL
      rw [hv, map_zero, zero_sub] at hL
      have := eq_neg_of_add_eq_zero_right hL
      rw [neg_neg] at this
      exact this.symm
    have hJ2 : ((J p : E →ₗ[ℝ] E)) * (J p : E →ₗ[ℝ] E) = -1 := by
      ext x
      have := congrArg (fun f : E →L[ℝ] E => f x) (hJ p)
      simpa using this
    have hA : ∀ x, (fderiv ℝ v p : E →ₗ[ℝ] E) ((J p : E →ₗ[ℝ] E) x)
        = (J p : E →ₗ[ℝ] E) ((fderiv ℝ v p : E →ₗ[ℝ] E) x) := by
      intro x
      have := congrArg (fun f : E →L[ℝ] E => f x) hcomm
      simpa using this
    have hdet := det_nonneg_of_commute (J p : E →ₗ[ℝ] E) (fderiv ℝ v p : E →ₗ[ℝ] E) hJ2 hA
    refine ⟨hcomm, hdet, fun hinj => lt_of_le_of_ne hdet fun h0 => ?_⟩
    have hk := LinearMap.bot_lt_ker_of_det_eq_zero h0.symm
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp (bot_lt_iff_ne_bot.mp hk)
    exact hu0 (hinj u (by simpa using hu))
  · intro J0 u hu hL x
    have h := hL x
    unfold lieJ at h ⊢
    have hd : fderiv ℝ (fun y => J0 (u y)) x = J0.comp (fderiv ℝ u x) :=
      (J0.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    have hc : fderiv ℝ (fun _ : E => J0) x = 0 := by
      simp
    rw [hc] at h ⊢
    rw [hd]
    simp only [ContinuousLinearMap.zero_apply, zero_sub] at h ⊢
    have h2 : J0.comp (fderiv ℝ u x) = (fderiv ℝ u x).comp J0 := by
      have := eq_neg_of_add_eq_zero_right h
      rw [neg_neg] at this
      exact this
    ext y
    have h3 := congrArg (fun f : E →L[ℝ] E => J0 (f y)) h2
    simp only [ContinuousLinearMap.comp_apply] at h3
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
    rw [h3]
    abel
