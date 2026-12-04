import OMAStatements.S_mo_349006

open OMA.S_mo_349006

theorem OMA.solution : type_of% @OMA.S_mo_349006.main := by
  intro M Γ J A S F _ _ _ _ _ _ _ _ j sym d e h P
  constructor
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨fun x => (q x).comp (e x).symm.toLinearMap, ?_⟩
      intro u x
      change P u x = q x ((e x).symm (e x (j u x)))
      rw [LinearEquiv.symm_apply_apply]
      exact hq u x
    · rintro ⟨Q, hQ⟩
      exact ⟨fun x => (Q x).comp (e x).toLinearMap, hQ⟩
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨fun x => ((q x).comp (e x).symm.toLinearMap).comp (sym x), ?_⟩
      intro u x
      have hx : sym x (d x (j u x)) = e x (j u x) :=
        DFunLike.congr_fun (h x) (j u x)
      change P u x = q x ((e x).symm (sym x (d x (j u x))))
      rw [hx, LinearEquiv.symm_apply_apply]
      exact hq u x
    · rintro ⟨T, hT⟩
      exact ⟨fun x => (T x).comp (d x), hT⟩
