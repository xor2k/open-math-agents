import OMAStatements.S_mo_309273

open Polynomial
open scoped IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_309273.main := by
  intro F Ω _ _ _ _ _
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ F := NumberField.isAlgebraic F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  have root_mem (f : K →ₐ[ℚ] Ω) (x : K) : f x ∈ (minpoly ℚ x).rootSet Ω := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)),
      aeval_algHom_apply, minpoly.aeval, map_zero]
  refine ⟨⟨IsAlgClosed.lift⟩, ?_, ?_⟩
  · intro f g
    have hg (x : K) : g x ∈ f.range := by
      have hs : ((minpoly ℚ x).map (algebraMap ℚ K)).Splits := IsAlgClosed.splits _
      have hx := root_mem g x
      rw [← hs.image_rootSet f] at hx
      obtain ⟨y, _, hy⟩ := hx
      exact ⟨y, hy⟩
    let e := AlgEquiv.ofInjectiveField f
    let h : K →ₐ[ℚ] K := e.symm.toAlgHom.comp (g.codRestrict f.range hg)
    let σ := AlgEquiv.ofBijective h (Algebra.IsAlgebraic.algHom_bijective h)
    have hσ : f.comp σ.toAlgHom = g := by
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply (g.codRestrict f.range hg x))
    refine ⟨σ, hσ, ?_⟩
    intro τ hτ
    ext x
    apply f.injective
    exact DFunLike.congr_fun (hτ.trans hσ.symm) x
  · intro x
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      exact root_mem f x
    · intro hy
      have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      let r : {y : Ω // y ∈ (minpoly ℚ x).aroots Ω} :=
        ⟨y, mem_aroots.mpr (mem_rootSet.mp hy)⟩
      let f : ℚ⟮x⟯ →ₐ[ℚ] Ω := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm r
      obtain ⟨g, hg⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K) f
      exact ⟨g, (DFunLike.congr_fun hg (IntermediateField.AdjoinSimple.gen ℚ x)).trans
        (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx r)⟩
