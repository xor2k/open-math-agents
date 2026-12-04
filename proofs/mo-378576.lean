import OMAStatements.S_mo_378576

open OMA.S_mo_378576

theorem OMA.solution : type_of% @OMA.S_mo_378576.main := by
  constructor
  · let actionMap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun q => (translate q.1 q.2, q.2)
    let recover : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
      fun q => (q.1.1 - q.2.1, q.2)
    have hAction : Continuous actionMap := by
      change Continuous (fun q : ℝ × (ℝ × ℝ) => ((q.1 + q.2.1, q.2.2), q.2))
      fun_prop
    have hRecover : Continuous recover := by
      dsimp [recover]
      fun_prop
    have hLeft : Function.LeftInverse recover actionMap := by
      rintro ⟨t, p⟩
      change (t + p.1 - p.1, p) = (t, p)
      rw [add_sub_cancel_right]
    exact (hLeft.isClosedEmbedding hRecover hAction).isProperMap
  refine ⟨fun p => Real.exp (-p.1), ?_, ?_, ?_⟩
  · exact Real.continuous_exp.comp continuous_fst.neg
  · intro p
    exact Real.exp_pos _
  rintro ⟨f, _, hInvariant, hMorse, hBound⟩
  have hf : f = 0 := by
    funext p
    change f p = 0
    by_contra hp
    have hAbs : 0 < |f p| := abs_pos.mpr hp
    let t : ℝ := -Real.log (|f p|) - p.1
    have h := hBound (translate t p)
    rw [hInvariant t p] at h
    change |f p| < Real.exp (-(t + p.1)) at h
    have ht : t + p.1 = -Real.log (|f p|) := sub_add_cancel _ _
    rw [ht, neg_neg, Real.exp_log hAbs] at h
    exact (lt_irrefl _) h
  have hDeriv : fderiv ℝ f = 0 := by
    simp [hf]
  have hCritical : fderiv ℝ f (0, 0) = 0 := by
    simp [hDeriv]
  have hVertical : (1 : ℝ) = 0 :=
    (hMorse (0, 0) hCritical (0, 1)).mp (by
      intro w
      simp [hDeriv])
  exact one_ne_zero hVertical
