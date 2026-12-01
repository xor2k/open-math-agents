import OMAStatements.S_mo_321684

open OMA.S_mo_321684

private noncomputable def reciprocalShear (x : U) : V ≃ₗ[ℂ] V :=
  LinearEquiv.transvection
    (f := LinearMap.snd ℂ ℂ ℂ) (v := ((x : ℂ)⁻¹, 0)) rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321684.main) := by
  intro splits
  have invContinuous : Continuous (fun p : U × V => (p.1.val : ℂ)⁻¹) :=
    (continuous_subtype_val.comp continuous_fst).inv₀ fun p => p.1.property
  have firstContinuous : Continuous (fun p : U × V => p.2.1) := by fun_prop
  have secondContinuous : Continuous (fun p : U × V => p.2.2) := by fun_prop
  have forward : Continuous (fun p : U × V => reciprocalShear p.1 p.2) := by
    change Continuous (fun p : U × V =>
      (p.2.1 + p.2.2 * (p.1.val : ℂ)⁻¹, p.2.2 + p.2.2 * 0))
    exact (firstContinuous.add (secondContinuous.mul invContinuous)).prodMk (by fun_prop)
  have backward : Continuous (fun p : U × V => (reciprocalShear p.1).symm p.2) := by
    change Continuous (fun p : U × V =>
      (p.2.1 + p.2.2 * (-(p.1.val : ℂ)⁻¹), p.2.2 + p.2.2 * (-0)))
    exact (firstContinuous.add (secondContinuous.mul invContinuous.neg)).prodMk (by fun_prop)
  have fixes : ∀ (x : U) (z : ℂ), reciprocalShear x (z, 0) = (z, 0) := by
    intro x z
    change (z + 0 * (x : ℂ)⁻¹, (0 : ℂ) + 0 * 0) = (z, 0)
    simp
  have projects : ∀ (x : U) (v : V), (reciprocalShear x v).2 = v.2 := by
    intro x v
    change v.2 + v.2 * 0 = v.2
    simp
  obtain ⟨a, b, ha, hb, hright, hglue⟩ :=
    splits reciprocalShear forward backward fixes projects
  let g : ℂ → ℂ := fun x => x * ((b x 1).1 - (a x 1).1)
  have atOne : Continuous (fun x : ℂ => (x, (1 : ℂ))) := by fun_prop
  have hg : Continuous g := continuous_id.mul ((hb.comp atOne).fst.sub (ha.comp atOne).fst)
  have hgOne : ∀ x ∈ ({0}ᶜ : Set ℂ), g x = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have he := congrArg Prod.fst (hglue ⟨x, hx0⟩ 1)
    change (a x 1).1 + (a x 1).2 * x⁻¹ = (b x 1).1 at he
    rw [(hright x 1).1, one_mul] at he
    have hdiff : (b x 1).1 - (a x 1).1 = x⁻¹ := by
      rw [← he, add_sub_cancel_left]
    change x * ((b x 1).1 - (a x 1).1) = 1
    rw [hdiff, mul_inv_cancel₀ hx0]
  have hzero : g 0 = 1 :=
    hg.continuousWithinAt.eq_const_of_mem_closure
      (dense_compl_singleton (0 : ℂ) 0) hgOne
  simp [g] at hzero
