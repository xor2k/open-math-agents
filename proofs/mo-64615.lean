import OMAStatements.S_mo_64615

namespace DualAction

variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]

private noncomputable def dual (e : K ≃* K) (h : Continuous e) (hi : Continuous e.symm) :
    MulAut (ContinuousMonoidHom K Circle) where
  toFun χ := χ.comp { e.toMonoidHom with continuous_toFun := h }
  invFun χ := χ.comp { e.symm.toMonoidHom with continuous_toFun := hi }
  left_inv χ := by
    apply ContinuousMonoidHom.ext
    intro k
    exact congrArg χ (e.apply_symm_apply k)
  right_inv χ := by
    apply ContinuousMonoidHom.ext
    intro k
    exact congrArg χ (e.symm_apply_apply k)
  map_mul' _ _ := rfl

end DualAction

theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ α β F hα hαi hβ hβi hF hFi
  refine ⟨DualAction.dual α hα hαi, DualAction.dual β hβ hβi,
    DualAction.dual F hF hFi, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro h χ
  exact ContinuousMonoidHom.ext fun k => congrArg χ (h k)
