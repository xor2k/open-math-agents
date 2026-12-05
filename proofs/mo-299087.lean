import OMAStatements.S_mo_299087

open OMA.S_mo_299087

theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by
  have zero_mem_disk : (0 : ℂ) ∈ disk := Metric.mem_ball_self zero_lt_one
  let form : V [⋀^Fin 2]→L[ℂ] ℂ :=
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight
        (ContinuousAlternatingMap.ofSubsingleton ℂ V ℂ (0 : Fin 1)
          (ContinuousLinearMap.snd ℂ ℂ ℂ)))
  have form_apply (v w : V) : form ![v, w] = v.1 * w.2 - v.2 * w.1 := by
    dsimp only [form]
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    change (1 : ℤ) • (v.1 * w.2) + (-1 : ℤ) • (w.1 * v.2) = _
    simp [sub_eq_add_neg, mul_comm]
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨(0, 0), zero_mem_disk, zero_mem_disk⟩,
    fun _ => form, fun _ => form_apply, differentiable_const form, ?_, ?_, ?_,
    hasFDerivAt_prodMk_right, fun _ => (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt, ?_, ?_⟩
  · intro p
    rw [extDeriv, fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      map_zero]
  · intro p v hv
    have hfst : v.1 = 0 := by simpa [form_apply] using hv (0, 1)
    have hsnd : v.2 = 0 := by simpa [form_apply] using hv (1, 0)
    exact Prod.ext hfst hsnd
  · intro a ha
    ext p
    constructor
    · rintro ⟨hp, hpa⟩
      exact ⟨p.2, hp.2, Prod.ext hpa.symm rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨ha, hz⟩, rfl⟩
  · intro p hp v
    constructor
    · intro hv
      simpa [form_apply] using hv (0, 1) rfl
    · intro hv w hw
      simp [form_apply, hv, hw]
  · intro f hf hRange z
    -- As in mo-449640, Liouville's theorem gives constancy from boundedness.
    have hDisk : Bornology.IsBounded disk := Metric.isBounded_ball
    exact hf.apply_eq_apply_of_bounded ((hDisk.prod hDisk).subset hRange) z 0
