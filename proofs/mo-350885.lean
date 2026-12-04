import OMAStatements.S_mo_350885
open OMA.S_mo_350885
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350885.main) := by
  intro h
  let forward (p : Plane) : Plane := (p.1, Real.exp p.1 * p.2)
  let inverse (p : Plane) : Plane := (p.1, Real.exp (-p.1) * p.2)
  let homeomorph : Plane ≃ₜ Plane :=
    { toEquiv :=
        { toFun := forward
          invFun := inverse
          left_inv := by
            intro p
            apply Prod.ext
            · rfl
            · change Real.exp (-p.1) * (Real.exp p.1 * p.2) = p.2
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          right_inv := by
            intro p
            apply Prod.ext
            · rfl
            · change Real.exp p.1 * (Real.exp (-p.1) * p.2) = p.2
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] }
      continuous_toFun := by dsimp [forward]; fun_prop
      continuous_invFun := by dsimp [inverse]; fun_prop }
  let e := homeomorph.toOpenPartialHomeomorph
  let b : Plane → ℝ := fun _ => 1
  let c : Plane → ℝ := fun p => Real.exp p.1
  have he : (e : Plane → Plane) = forward := rfl
  have hei : (e.symm : Plane → Plane) = inverse := rfl
  have hs : e.source = Set.univ := rfl
  have he_smooth : ContDiffOn ℝ ∞ e e.source := by
    rw [he]
    apply ContDiff.contDiffOn
    unfold forward
    fun_prop
  have hei_smooth : ContDiffOn ℝ ∞ e.symm e.target := by
    rw [hei]
    apply ContDiff.contDiffOn
    unfold inverse
    fun_prop
  have hb : ContDiffOn ℝ ∞ b e.source := by
    dsimp [b]
    exact contDiff_const.contDiffOn
  have hc : ContDiffOn ℝ ∞ c e.target := by
    apply ContDiff.contDiffOn
    dsimp [c]
    fun_prop
  have hforward (p : Plane) : HasFDerivAt forward _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).exp.mul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have harea (p : Plane) : c (e p) = areaFactor (fderiv ℝ e p) * b p := by
    rw [he]
    change Real.exp p.1 = areaFactor (fderiv ℝ forward p) * 1
    rw [(hforward p).fderiv]
    simp [areaFactor]
  have hp : (0 : Plane) ∈ e.source := by simp [hs]
  have heq := h e b c he_smooth hei_smooth hb hc (fun p _ => harea p) 0 hp
  have hval := congrArg (fun L : Plane →L[ℝ] ℝ => L (1, 0)) heq
  have hcderiv (q : Plane) := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).exp
  change _ = _ at hval
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at hval
  rw [show fderiv ℝ c (e 0) = _ from (hcderiv (e 0)).fderiv, he] at hval
  rw [(hforward 0).fderiv] at hval
  norm_num [b, forward, areaFactor, Real.exp_zero] at hval
