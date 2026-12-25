import OMAStatements.S_mo_146209

theorem OMA.solution : type_of% @OMA.S_mo_146209.main := by
  intro E F _ _ _ _ _ f hf hinj himm
  let H : ℝ → E → F := fun t x => if t = 0 then fderiv ℝ f 0 x else t⁻¹ • (f (t • x) - f 0)
  have mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E) 1, t • x ∈ Metric.ball (0 : E) 1 := by
    intro t ht x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) ht.2) hx
  have diff : ∀ y ∈ Metric.ball (0 : E) 1, HasFDerivAt f (fderiv ℝ f y) y := by
    intro y hy
    have h1 := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    exact h1.hasFDerivAt
  have dcont : ContinuousOn (fderiv ℝ f) (Metric.ball (0 : E) 1) :=
    hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by exact_mod_cast le_top)
  have dcont2 : ContinuousOn (fun p : ℝ × E => fderiv ℝ f (p.1 • p.2))
      (Set.Icc 0 1 ×ˢ Metric.ball 0 1) :=
    dcont.comp (continuous_fst.smul continuous_snd).continuousOn
      (fun p hp => mem p.1 hp.1 p.2 hp.2)
  have integral : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E) 1,
      H t x = ∫ s in (0 : ℝ)..1, fderiv ℝ f ((s * t) • x) x := by
    intro t ht x hx
    have m : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (s * t) • x ∈ Metric.ball (0 : E) 1 := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      refine mem _ ⟨mul_nonneg hs.1 ht.1, ?_⟩ x hx
      exact mul_le_one₀ hs.2 ht.1 ht.2
    by_cases h0 : t = 0
    · simp [H, h0]
    · have der : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => t⁻¹ • f ((s * t) • x)) (fderiv ℝ f ((s * t) • x) x) s := by
        intro s hs
        have inner : HasDerivAt (fun s : ℝ => (s * t) • x) (t • x) s := by
          have := ((hasDerivAt_id s).mul_const t).smul_const x
          simpa using this
        have := ((diff _ (m s hs)).comp_hasDerivAt s inner).const_smul t⁻¹
        rw [map_smul, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
        exact this
      have ic : ContinuousOn (fun s : ℝ => fderiv ℝ f ((s * t) • x) x) (Set.uIcc (0 : ℝ) 1) := by
        have c : ContinuousOn (fun s : ℝ => fderiv ℝ f ((s * t) • x)) (Set.uIcc (0 : ℝ) 1) :=
          dcont.comp ((continuous_id.mul continuous_const).smul continuous_const).continuousOn m
        exact c.clm_apply continuousOn_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der ic.intervalIntegrable]
      simp [H, h0, smul_sub]
  have cont : ContinuousOn (fun p : ℝ × E => H p.1 p.2) (Set.Icc 0 1 ×ˢ Metric.ball 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    let K : Set (ℝ × E) := Set.Icc 0 1 ×ˢ Metric.ball 0 1
    let c : ℝ → ℝ := fun s => (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
    have cc : Continuous c := continuous_subtype_val.comp continuous_projIcc
    let G : K → ℝ → F := fun p s => fderiv ℝ f ((c s * p.1.1) • p.1.2) p.1.2
    have gm : ∀ q : K × ℝ, (c q.2 * q.1.1.1) • q.1.1.2 ∈ Metric.ball (0 : E) 1 := by
      intro q
      have hs : c q.2 ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one q.2).2
      have ht := q.1.2.1
      exact mem _ ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩ _ q.1.2.2
    have gc : Continuous (Function.uncurry G) := by
      have x2 : Continuous (fun q : K × ℝ => q.1.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      have x1 : Continuous (fun q : K × ℝ => q.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      have a : Continuous (fun q : K × ℝ => (c q.2 * q.1.1.1) • q.1.1.2) :=
        ((cc.comp continuous_snd).mul x1).smul x2
      exact (dcont.comp_continuous a gm).clm_apply x2
    have ic := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) gc 0 1
    refine ic.congr (fun p => ?_)
    change _ = H p.1.1 p.1.2
    rw [integral p.1.1 p.2.1 p.1.2 p.2.2]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [G, c, Set.projIcc_of_mem zero_le_one hs]
  have der : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E) 1,
      HasFDerivAt (H t) (fderiv ℝ f (t • x)) x := by
    intro t ht x hx
    by_cases h0 : t = 0
    · have e : H t = fun y => fderiv ℝ f 0 y := by funext y; simp [H, h0]
      rw [e, h0, zero_smul]
      exact (fderiv ℝ f 0).hasFDerivAt
    · have e : H t = fun y => t⁻¹ • (f (t • y) - f 0) := by funext y; simp [H, h0]
      rw [e]
      have inner : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul t
      have := (((diff _ (mem t ht x hx)).comp x inner).sub_const (f 0)).const_smul t⁻¹
      refine this.congr_fderiv ?_
      ext v
      simp [smul_smul, inv_mul_cancel₀ h0]
  have zmem : (0 : E) ∈ Metric.ball (0 : E) 1 := Metric.mem_ball_self one_pos
  refine ⟨H, fun x => by simp [H], fun x => by simp [H], cont, dcont2, fun t ht => ?_⟩
  refine ⟨?_, ?_, ?_, der t ht⟩
  · by_cases h0 : t = 0 <;> simp [H, h0]
  · by_cases h0 : t = 0
    · have e : H t = fun y => fderiv ℝ f 0 y := by funext y; simp [H, h0]
      rw [e]
      exact (fderiv ℝ f 0).contDiff.contDiffOn
    · have e : H t = fun y => t⁻¹ • (f (t • y) - f 0) := by funext y; simp [H, h0]
      rw [e]
      have c : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => f (t • y)) (Metric.ball 0 1) :=
        hf.comp (contDiff_id.const_smul t).contDiffOn (fun y hy => mem t ht y hy)
      exact (c.sub contDiffOn_const).const_smul t⁻¹
  · intro x hx y hy hxy
    by_cases h0 : t = 0
    · simp only [H, h0, if_true] at hxy
      exact himm 0 zmem hxy
    · simp only [H, h0, if_false] at hxy
      have h1 := smul_right_injective F (inv_ne_zero h0) hxy
      have h2 := hinj (mem t ht x hx) (mem t ht y hy) (sub_left_inj.1 h1)
      exact smul_right_injective E h0 h2
