import OMAStatements.S_mo_330131
open OMA.S_mo_330131
open UpperHalfPlane
open scoped MatrixGroups
open Filter Set Polynomial
open scoped Topology Manifold CongruenceSubgroup

namespace OMA.Mo330131

private lemma analytic_j (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    AnalyticAt ℂ (fun w => jInvariant (ofComplex w)) z := by
  have holo {f : ℍ → ℂ} (hf : MDiff f) :
      AnalyticAt ℂ (f ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  exact ((holo (ModularFormClass.holo ModularForm.E₄)).pow 3).div
    (holo (ModularFormClass.holo CuspForm.discriminant))
    (ModularForm.discriminant_ne_zero _)

private lemma invariant_j (γ : SL(2, ℤ)) (τ : ℍ) :
    jInvariant (γ • τ) = jInvariant τ := by
  let A := Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hA : A ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range := ⟨γ, rfl⟩
  have he := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hA τ
  have hd := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hA τ
  change ModularForm.discriminant (A • τ) =
    denom A τ ^ (12 : ℤ) * ModularForm.discriminant τ at hd
  change jInvariant (A • τ) = jInvariant τ
  rw [jInvariant, jInvariant, he, hd]
  simp only [zpow_ofNat, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero A τ))

private lemma modular_j_sq : IsModularFunction 1 (fun τ => jInvariant τ ^ 2) := by
  refine ⟨fun z hz => ((analytic_j z hz).pow 2).meromorphicNFAt,
    fun γ _ τ => by simp only [invariant_j], fun γ => ?_⟩
  simp only [invariant_j]
  have he := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hd := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
    one_pos one_mem_strictPeriods_SL
  refine (((he.meromorphicAt.fun_pow 3).fun_div hd.meromorphicAt).fun_pow 2).congr ?_
  have hne : ∀ᶠ q : ℂ in 𝓝[≠] (0 : ℂ), q ≠ 0 :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [hne] with q hq
  simp only [Nat.cast_one, cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq,
    Function.comp_apply, jInvariant, CuspForm.coe_discriminant]

private lemma tendsto_E_four :
    Tendsto (fun τ : ℍ => ModularForm.E₄ τ) atImInfty (𝓝 1) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
    one_pos one_mem_strictPeriods_SL
  have hv : cuspFunction 1 ModularForm.E₄ 0 = 1 := by
    simpa [qExpansion_coeff] using
      (EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by decide))
  have ht := ha.continuousAt.tendsto.comp (qParam_tendsto_atImInfty (h := 1) one_pos)
  rw [hv] at ht
  convert ht using 1
  funext τ
  exact (SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ
    one_mem_strictPeriods_SL one_ne_zero).symm

private lemma nonconstant_j_sq :
    ∃ τ₁ τ₂ : ℍ, jInvariant τ₁ ^ 2 ≠ jInvariant τ₂ ^ 2 := by
  by_contra! h
  let τ₀ : ℍ := ⟨Complex.I, by simp⟩
  let c := jInvariant τ₀ ^ 2
  have he : Tendsto (fun τ : ℍ => ModularForm.E₄ τ ^ 3) atImInfty (𝓝 1) := by
    simpa only [one_pow] using tendsto_E_four.pow 3
  have hd : Tendsto ModularForm.discriminant atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have heq : (fun τ : ℍ => (ModularForm.E₄ τ ^ 3) ^ 2) =
      fun τ => c * ModularForm.discriminant τ ^ 2 := by
    funext τ
    have hh := h τ τ₀
    change jInvariant τ ^ 2 = c at hh
    rwa [jInvariant, div_pow, div_eq_iff (pow_ne_zero _ (ModularForm.discriminant_ne_zero τ))] at hh
  have h₁ : Tendsto (fun τ : ℍ => (ModularForm.E₄ τ ^ 3) ^ 2) atImInfty (𝓝 1) := by
    simpa only [one_pow] using he.pow 2
  rw [heq] at h₁
  have h₀ : Tendsto (fun τ : ℍ => c * ModularForm.discriminant τ ^ 2) atImInfty (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul (hd.pow 2)
  exact one_ne_zero (tendsto_nhds_unique h₁ h₀)

private lemma preconnected_upper : IsPreconnected upperHalfPlaneSet := by
  refine Convex.isPreconnected (show Convex ℝ upperHalfPlaneSet from ?_)
  intro x hx y hy a b ha hb hab
  change 0 < x.im at hx
  change 0 < y.im at hy
  change 0 < (a • x + b • y).im
  rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
  have hpos : 0 < a ∨ 0 < b := by
    by_contra! h
    linarith [h.1, h.2]
  rcases hpos with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h hy)

private lemma polynomial_zero (R : Polynomial ℂ) (U : Set ℂ)
    (ho : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ upperHalfPlaneSet)
    (hz : ∀ z ∈ U, R.eval (jInvariant (ofComplex z)) = 0) : R = 0 := by
  by_contra hR
  let g : ℂ → ℂ := fun z => jInvariant (ofComplex z)
  have hg : AnalyticOnNhd ℂ g upperHalfPlaneSet := analytic_j
  have hp : AnalyticOnNhd ℂ (fun z => R.eval (g z)) upperHalfPlaneSet := by
    intro z hz
    have han : AnalyticAt ℂ (fun w : ℂ => R.eval w) (g z) :=
      R.differentiable.differentiableOn.analyticAt (univ_mem : Set.univ ∈ 𝓝 (g z))
    exact han.comp (hg z hz)
  obtain ⟨z, hzU⟩ := hne
  have hall : Set.EqOn (fun z => R.eval (g z)) (fun _ => 0) upperHalfPlaneSet :=
    hp.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      preconnected_upper (hsub hzU) (eventually_of_mem (ho.mem_nhds hzU) hz)
  have hfin := Polynomial.finite_setOfPred_isRoot hR
  obtain ⟨τ₁, τ₂, hne⟩ := nonconstant_j_sq
  apply hne
  congr 1
  have hconst := preconnected_upper.constant_of_mapsTo hfin.isDiscrete hg.continuousOn
    (show Set.MapsTo g upperHalfPlaneSet {x | R.IsRoot x} from hall)
    (show (τ₁ : ℂ) ∈ upperHalfPlaneSet from τ₁.im_pos)
    (show (τ₂ : ℂ) ∈ upperHalfPlaneSet from τ₂.im_pos)
  simpa [g, ofComplex_apply] using hconst

private lemma not_rational_j_sq :
    ¬ IsRationallyExpressible jInvariant (fun τ => jInvariant τ ^ 2) := by
  rintro ⟨P, Q, hQ, U, ho, hne, hsub, heq⟩
  let S : Polynomial ℂ := X ^ 2
  have hS : S.natDegree = 2 := by simp [S]
  have hzero : (X * Q.comp S - P.comp S) = 0 := by
    apply polynomial_zero _ U ho hne hsub
    intro z hz
    simpa [S, sub_eq_zero, mul_comm] using heq z hz
  have hcomp : Q.comp S ≠ 0 := by
    intro h
    have hd := congrArg natDegree h
    rw [natDegree_comp, hS, natDegree_zero] at hd
    have hc : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [hc, C_comp] at h
    exact hQ (hc.trans h)
  have hd := congrArg natDegree (sub_eq_zero.mp hzero)
  rw [natDegree_mul X_ne_zero hcomp, natDegree_X, natDegree_comp, natDegree_comp, hS] at hd
  omega

end OMA.Mo330131

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330131.main) := by
  intro h
  exact OMA.Mo330131.not_rational_j_sq
    (h 1 Nat.zero_lt_one _ OMA.Mo330131.modular_j_sq OMA.Mo330131.nonconstant_j_sq)
