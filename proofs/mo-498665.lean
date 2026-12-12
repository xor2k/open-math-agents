import OMAStatements.S_mo_498665

open OMA.S_mo_498665

theorem OMA.solution : type_of% @OMA.S_mo_498665.main := by
  intro k _ C _
  constructor
  · intro x y f g
    rw [← sub_eq_zero]
    simp only [univTrace, LinearMap.comp_apply, ← map_sub]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨x, y, f, g, rfl⟩
  · intro M _ _ τ hτ
    let Ψ : BarZero C →ₗ[k] M := DirectSum.toModule k C.Obj M τ
    have hker : barBoundary C ≤ LinearMap.ker Ψ := by
      rw [barBoundary, Submodule.span_le]
      rintro v ⟨x, y, f, g, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Ψ,
        barZeroIncl, DirectSum.toModule_lof]
      exact sub_eq_zero.mpr (hτ x y f g)
    let Φ := (barBoundary C).liftQ Ψ hker
    have hΦ : ∀ x, Φ.comp (univTrace C x) = τ x := by
      intro x
      rw [univTrace, ← LinearMap.comp_assoc, show Φ.comp (barBoundary C).mkQ = Ψ from
        Submodule.liftQ_mkQ _ _ _]
      ext a
      simp only [LinearMap.comp_apply, Ψ, barZeroIncl, DirectSum.toModule_lof]
    refine ⟨Φ, hΦ, ?_⟩
    intro Φ' hΦ'
    apply Submodule.linearMap_qext
    apply DirectSum.linearMap_ext
    intro x
    exact (hΦ' x).trans (hΦ x).symm
