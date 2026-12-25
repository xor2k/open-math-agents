import OMAStatements.S_mo_108498

open scoped Manifold ContDiff

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)
private abbrev T2 : Type := Circle × Circle
private abbrev T4 : Type := T2 × T2
private abbrev E2 : Type := E1 × E1
private abbrev E4 : Type := E2 × E2
private noncomputable abbrev I2 : ModelWithCorners ℝ E2 E2 := (𝓡 1).prod (𝓡 1)
private noncomputable abbrev I4 : ModelWithCorners ℝ E4 E4 := I2.prod I2

private noncomputable def invMap (p : T4) : T4 :=
  ((p.1.1 * Circle.exp ((1 / 2 : ℝ) * (p.2.1 : ℂ).im), p.1.2), (-p.2.1, p.2.2))

private lemma invMap_involutive (p : T4) : invMap (invMap p) = p := by
  rcases p with ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
  simp only [invMap, Circle.coe_neg, Complex.neg_im, mul_neg, neg_neg, mul_assoc]
  rw [← Circle.exp_add]
  simp

private lemma invMap_ne (p : T4) : invMap p ≠ p := by
  intro h
  have hy : -p.2.1 = p.2.1 := congrArg (fun q : T4 => q.2.1) h
  have hcoe : (-(p.2.1 : ℂ)) = (p.2.1 : ℂ) := by
    have := congrArg (Subtype.val : Circle → ℂ) hy
    simpa only [Circle.coe_neg] using this
  have h0 : (p.2.1 : ℂ) = 0 := by linear_combination -hcoe / 2
  have hnorm : ‖(p.2.1 : ℂ)‖ = 1 := Circle.norm_coe p.2.1
  simp [h0] at hnorm

private noncomputable def invAction : MulAction (Multiplicative (ZMod 2)) T4 where
  smul a p := if a = 1 then p else invMap p
  one_smul p := by change (if (1 : Multiplicative (ZMod 2)) = 1 then p else invMap p) = p; simp
  mul_smul a b p := by
    change (if a * b = 1 then p else invMap p) =
      if a = 1 then (if b = 1 then p else invMap p)
      else invMap (if b = 1 then p else invMap p)
    have hcases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
      decide
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · simp
    · simp
    · simp
    · have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      simp [hne, hmul, invMap_involutive]

private lemma circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma circle_exp_half_ne_one : Circle.exp (1 / 2 : ℝ) ≠ 1 := by
  intro h
  have hcoe : Complex.exp (((1 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    have := congrArg (Subtype.val : Circle → ℂ) h
    simpa [Circle.coe_exp] using this
  have him := congrArg Complex.im hcoe
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hpos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

private lemma circle_connectedSpace : ConnectedSpace Circle := by
  have hsurj : Function.Surjective Circle.exp := by
    intro z
    refine ⟨Complex.arg (z : ℂ), ?_⟩
    apply Subtype.ext
    change Complex.exp ((Complex.arg (z : ℂ) : ℂ) * Complex.I) = (z : ℂ)
    have hnorm := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe z] at hnorm
    simpa using hnorm
  have hrange : Set.range Circle.exp = Set.univ := hsurj.range_eq
  have hconn : IsConnected (Set.univ : Set Circle) := by
    rw [← hrange]
    exact isConnected_range (contMDiff_circleExp (m := ω)).continuous
  exact connectedSpace_iff_univ.mpr hconn

private noncomputable def circleI : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

theorem OMA.solution : type_of% @OMA.S_mo_108498.main := by
  have : ConnectedSpace Circle := circle_connectedSpace
  have hfact : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let cs2 : ChartedSpace E2 T2 := inferInstanceAs (ChartedSpace (ModelProd E1 E1) T2)
  letI : ChartedSpace E2 T2 := cs2
  let cs4 : ChartedSpace E4 T4 := inferInstanceAs (ChartedSpace (ModelProd E2 E2) T4)
  letI : ChartedSpace E4 T4 := cs4
  have hman2 : IsManifold I2 ω T2 :=
    IsManifold.prod (I := 𝓡 1) (I' := 𝓡 1) (M := Circle) (M' := Circle) (n := ω)
  have hman4 : IsManifold I4 ω T4 :=
    IsManifold.prod (I := I2) (I' := I2) (M := T2) (M' := T2) (n := ω)
  have hI2 : I2 = modelWithCornersSelf ℝ E2 := by
    apply ModelWithCorners.ext
    · funext x; rfl
    · funext x; rfl
    · rw [I2.source_eq, (modelWithCornersSelf ℝ E2).source_eq]
    · rw [ModelWithCorners.target_eq, ModelWithCorners.target_eq]
      exact (Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩).trans
        (Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩).symm
  have hI4 : I4 = modelWithCornersSelf ℝ E4 := by
    apply ModelWithCorners.ext
    · funext x; rfl
    · funext x; rfl
    · rw [I4.source_eq, (modelWithCornersSelf ℝ E4).source_eq]
    · rw [ModelWithCorners.target_eq, ModelWithCorners.target_eq]
      exact (Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩).trans
        (Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩).symm
  have h_inv_smooth : ContMDiff I4 I4 ω invMap := by
    have hIm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ω (fun z : ℂ => z.im) :=
      Complex.imCLM.contDiff.contMDiff
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun y : Circle => (y : ℂ)) :=
      contMDiff_coe_sphere
    have h_y1 : ContMDiff I4 (𝓡 1) ω (fun p : T4 => p.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    have h_y2 : ContMDiff I4 (𝓡 1) ω (fun p : T4 => p.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    have h_x1 : ContMDiff I4 (𝓡 1) ω (fun p : T4 => p.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    have h_x2 : ContMDiff I4 (𝓡 1) ω (fun p : T4 => p.1.2) :=
      contMDiff_snd.comp contMDiff_fst
    have h_arg : ContMDiff I4 𝓘(ℝ, ℝ) ω
        (fun p : T4 => (1 / 2 : ℝ) * (p.2.1 : ℂ).im) :=
      ((contDiff_const.mul contDiff_id).contMDiff).comp (hIm.comp (hcoe.comp h_y1))
    have h_exp : ContMDiff I4 (𝓡 1) ω
        (fun p : T4 => Circle.exp ((1 / 2 : ℝ) * (p.2.1 : ℂ).im)) :=
      contMDiff_circleExp.comp h_arg
    have h_neg : ContMDiff (𝓡 1) (𝓡 1) ω (fun y : Circle => -y) := by
      apply ContMDiff.codRestrict_sphere
      have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω ((fun z : ℂ => -z) ∘ (fun y : Circle => (y : ℂ))) :=
        contDiff_neg.contMDiff.comp hcoe
      simpa only [Circle.coe_neg, Function.comp_def] using hc
    exact ((h_x1.mul h_exp).prodMk h_x2).prodMk ((h_neg.comp h_y1).prodMk h_y2)
  refine ⟨T4, T2, E4, E2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    cs4, cs2, hI4 ▸ hman4, hI2 ▸ hman2,
    Prod.fst, (fun y => (y, (1, 1))), invAction, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Module.finrank ℝ ((E1 × E1) × (E1 × E1)) = 4
    simp [E1, Module.finrank_prod]
  · change Module.finrank ℝ (E1 × E1) = 2
    simp [E1, Module.finrank_prod]
  · rw [← hI4, ← hI2]
    exact contMDiff_fst
  · exact Prod.fst_surjective
  · intro y
    have heq : (Prod.fst : T4 → T2) ⁻¹' {y} = (fun z : T2 => (y, z)) '' Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro hp; exact ⟨p.2, by ext <;> simp [hp]⟩
      · rintro ⟨z, rfl⟩; rfl
    rw [heq]
    exact isConnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn
  · rw [← hI4, ← hI2]
    exact contMDiff_id.prodMk contMDiff_const
  · intro y; rfl
  · intro a ha x
    change (if a = 1 then x else invMap x) ≠ x
    simp [ha, invMap_ne x]
  · intro a
    rw [← hI4]
    change ContMDiff I4 I4 ω (fun x : T4 => if a = 1 then x else invMap x)
    by_cases ha : a = 1
    · simp only [ha, ↓reduceIte]
      exact contMDiff_id
    · simp only [ha, ↓reduceIte]
      exact h_inv_smooth
  · intro a
    by_cases ha : a = 1
    · refine ⟨ContinuousMap.id T4, ?_, ⟨ContinuousMap.Homotopy.refl _⟩⟩
      intro x
      change x = if a = 1 then x else invMap x
      simp [ha]
    · have hcont : Continuous invMap := by
        have hExpC : Continuous Circle.exp := (contMDiff_circleExp (m := ω)).continuous
        have hx1 : Continuous (fun p : T4 => p.1.1) := continuous_fst.comp continuous_fst
        have hx2 : Continuous (fun p : T4 => p.1.2) := continuous_snd.comp continuous_fst
        have hy1 : Continuous (fun p : T4 => p.2.1) := continuous_fst.comp continuous_snd
        have hy2 : Continuous (fun p : T4 => p.2.2) := continuous_snd.comp continuous_snd
        have him : Continuous (fun p : T4 => (p.2.1 : ℂ).im) :=
          Complex.continuous_im.comp (continuous_subtype_val.comp hy1)
        exact ((hx1.mul (hExpC.comp (continuous_const.mul him))).prodMk hx2).prodMk
          ((hy1.neg).prodMk hy2)
      refine ⟨⟨invMap, hcont⟩, ?_, ?_⟩
      · intro x
        change invMap x = if a = 1 then x else invMap x
        simp [ha]
      · refine ⟨{
          toFun := fun tp =>
            ((tp.2.1.1 * Circle.exp (((tp.1 : ℝ) / 2) * (tp.2.2.1 : ℂ).im), tp.2.1.2),
             (tp.2.2.1 * Circle.exp ((tp.1 : ℝ) * Real.pi), tp.2.2.2))
          continuous_toFun := by
            have hExpC : Continuous Circle.exp := (contMDiff_circleExp (m := ω)).continuous
            have ht : Continuous (fun tp : unitInterval × T4 => (tp.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have hx1 : Continuous (fun tp : unitInterval × T4 => tp.2.1.1) :=
              continuous_fst.comp (continuous_fst.comp continuous_snd)
            have hx2 : Continuous (fun tp : unitInterval × T4 => tp.2.1.2) :=
              continuous_snd.comp (continuous_fst.comp continuous_snd)
            have hy1 : Continuous (fun tp : unitInterval × T4 => tp.2.2.1) :=
              continuous_fst.comp (continuous_snd.comp continuous_snd)
            have hy2 : Continuous (fun tp : unitInterval × T4 => tp.2.2.2) :=
              continuous_snd.comp (continuous_snd.comp continuous_snd)
            have him : Continuous (fun tp : unitInterval × T4 => (tp.2.2.1 : ℂ).im) :=
              Complex.continuous_im.comp (continuous_subtype_val.comp hy1)
            exact ((hx1.mul (hExpC.comp ((ht.div_const 2).mul him))).prodMk hx2).prodMk
              ((hy1.mul (hExpC.comp (ht.mul continuous_const))).prodMk hy2)
          map_zero_left := by
            intro p
            simp
          map_one_left := by
            intro p
            simp [invMap, circle_exp_pi]
        }⟩
  · refine ⟨Multiplicative.ofAdd (1 : ZMod 2),
      ((1, 1), (1, 1)), ((1, 1), (circleI, 1)), rfl, ?_⟩
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    intro heq
    have h1 := congrArg Prod.fst heq
    change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then ((1, 1), (1, 1))
      else invMap ((1, 1), (1, 1))).1.1 =
      (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then ((1, 1), (circleI, 1))
      else invMap ((1, 1), (circleI, 1))).1.1 at h1
    simp only [hne, ↓reduceIte, invMap, circleI, Circle.coe_one, Complex.one_im, mul_zero,
      Circle.exp_zero, mul_one, one_mul, Complex.I_im] at h1
    exact circle_exp_half_ne_one h1.symm
  · rintro ⟨instN, hEq⟩
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    let p : T4 := ((1, 1), (1, 1))
    let q : T4 := ((1, 1), (circleI, 1))
    have hfpq : (Prod.fst : T4 → T2) p = (Prod.fst : T4 → T2) q := rfl
    have heq : (invAction.smul (Multiplicative.ofAdd (1 : ZMod 2)) p).1 =
        (invAction.smul (Multiplicative.ofAdd (1 : ZMod 2)) q).1 := by
      have hp := hEq (Multiplicative.ofAdd (1 : ZMod 2)) p
      have hq := hEq (Multiplicative.ofAdd (1 : ZMod 2)) q
      change (invAction.smul (Multiplicative.ofAdd (1 : ZMod 2)) p).1 =
        instN.smul (Multiplicative.ofAdd (1 : ZMod 2)) p.1 at hp
      change (invAction.smul (Multiplicative.ofAdd (1 : ZMod 2)) q).1 =
        instN.smul (Multiplicative.ofAdd (1 : ZMod 2)) q.1 at hq
      exact hp.trans ((congrArg (instN.smul (Multiplicative.ofAdd (1 : ZMod 2))) hfpq).trans hq.symm)
    have h1 := congrArg Prod.fst heq
    change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then p else invMap p).1.1 =
      (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then q else invMap q).1.1 at h1
    simp only [hne, ↓reduceIte, invMap, p, q, circleI, Circle.coe_one, Complex.one_im, mul_zero,
      Circle.exp_zero, mul_one, one_mul, Complex.I_im] at h1
    exact circle_exp_half_ne_one h1.symm
