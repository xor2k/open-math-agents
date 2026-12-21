import OMAStatements.S_mo_395553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395553.main := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ I J e1 e2
    constructor
    · intro h
      have hIJ : I ≤ J := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h x hx)
      let φ : (A ⧸ I) →ₗ[R] (A ⧸ J) := (Ideal.Quotient.factorₐ R hIJ).toLinearMap
      have hφs : Function.Surjective φ := by
        intro y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk I a, rfl⟩
      let f : (Fin d → R) →ₗ[R] (Fin d → R) :=
        e2.toLinearMap ∘ₗ φ ∘ₗ e1.symm.toLinearMap
      have hfs : Function.Surjective f := by
        simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe]
        exact e2.surjective.comp (hφs.comp e1.symm.surjective)
      have hfi := OrzechProperty.injective_of_surjective_endomorphism f hfs
      have hφi : Function.Injective φ := by
        intro a b hab
        have : f (e1 a) = f (e1 b) := by
          simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
            LinearEquiv.symm_apply_apply, hab]
        exact e1.injective (hfi this)
      apply le_antisymm hIJ
      intro x hx
      have : φ (Ideal.Quotient.mk I x) = φ 0 := by
        rw [map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hφi this)
    · rintro rfl x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro A _ g f hg
    refine ⟨fun x y => ?_, fun z => ?_⟩
    · constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, hg _ _ (by rw [mul_sub, hc]; ring)⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [← mul_sub, hc]; ring⟩
    · constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, by simp⟩
      · rintro ⟨x, c, hc⟩
        exact ⟨x + f * c, by linear_combination hc⟩
  · intro B _ r hr
    have key : ∀ roots : Fin d → B, OMA.S_mo_395553.pushClass r roots =
        ∑ t ∈ Finset.univ.powersetCard (d-r), ∏ i ∈ t, roots i := by
      intro roots
      unfold OMA.S_mo_395553.pushClass
      rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hr)]
      simp
    exact ⟨key, fun l diag => key _⟩
