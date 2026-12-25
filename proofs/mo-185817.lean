import OMAStatements.S_mo_185817

open OMA.S_mo_185817

noncomputable def halfTurn (q : unitInterval × Conf2) : ℂ × ℂ :=
  ((q.2.1.1 + q.2.1.2) / 2 + Complex.exp (Real.pi * Complex.I * (q.1 : ℝ)) * (q.2.1.2 - q.2.1.1) / 2,
   (q.2.1.1 + q.2.1.2) / 2 - Complex.exp (Real.pi * Complex.I * (q.1 : ℝ)) * (q.2.1.2 - q.2.1.1) / 2)

theorem halfTurn_ne (q : unitInterval × Conf2) : (halfTurn q).1 ≠ (halfTurn q).2 := by
  intro h
  have hd : q.2.1.2 - q.2.1.1 ≠ 0 := sub_ne_zero.2 q.2.2.symm
  have h2 : Complex.exp (Real.pi * Complex.I * (q.1 : ℝ)) * (q.2.1.2 - q.2.1.1) = 0 := by
    simp only [halfTurn] at h
    linear_combination h
  exact mul_ne_zero (Complex.exp_ne_zero _) hd h2

theorem part_homotopy : ContinuousMap.Homotopic swapC (ContinuousMap.id Conf2) := by
  refine ⟨{ toFun := fun q => ⟨halfTurn q, halfTurn_ne q⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    unfold halfTurn
    fun_prop
  · intro p
    apply Subtype.ext
    simp only [halfTurn, swapC, ContinuousMap.coe_mk, Set.Icc.coe_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]
    ext <;> simp <;> ring
  · intro p
    apply Subtype.ext
    simp only [halfTurn, ContinuousMap.id_apply, Set.Icc.coe_one, Complex.ofReal_one, mul_one]
    rw [Complex.exp_pi_mul_I]
    ext <;> simp <;> ring

theorem part_rot (s : ℝ) : rot (s + 1 / 2) = ((rot s).2, (rot s).1) := by
  have e : Complex.exp (2 * Real.pi * Complex.I * ((s + 1 / 2 : ℝ) : ℂ))
      = - Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) := by
    have : (2 * Real.pi * Complex.I * ((s + 1 / 2 : ℝ) : ℂ))
        = 2 * Real.pi * Complex.I * (s : ℂ) + Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  simp only [rot, e]
  ext <;> simp <;> ring

/-- The difference map to the punctured plane. -/
def diffMap : C(Conf2, {z : ℂ // z ≠ 0}) :=
  ⟨fun p => ⟨p.1.2 - p.1.1, sub_ne_zero.2 p.2.symm⟩,
    (continuous_subtype_val.snd.sub continuous_subtype_val.fst).subtype_mk _⟩

theorem part_twist : ¬ fullTwist.Homotopic (Path.refl base) := by
  intro h
  have hm := h.map diffMap
  have hrel : ContinuousMap.HomotopicRel (fullTwist.map diffMap.continuous).toContinuousMap
      ((Path.refl base).map diffMap.continuous).toContinuousMap {0, 1} := ⟨hm.some⟩
  have cov := Complex.isCoveringMap_exp
  have h0 : (fullTwist.map diffMap.continuous).toContinuousMap 0
      = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    simp [diffMap, base]
  have h1 : ((Path.refl base).map diffMap.continuous).toContinuousMap 0
      = (⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    simp [diffMap, base]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 h0 h1
  have L0 : (fun t : unitInterval => (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)))
      = cov.liftPath (fullTwist.map diffMap.continuous).toContinuousMap 0 h0 := by
    rw [cov.eq_liftPath_iff]
    refine ⟨by fun_prop, ?_, by simp⟩
    funext t
    apply Subtype.ext
    simp only [Function.comp_apply]
    change Complex.exp _ = (rot t).2 - (rot t).1
    simp only [rot]
    ring
  have L1 : (fun _ : unitInterval => (0 : ℂ))
      = cov.liftPath ((Path.refl base).map diffMap.continuous).toContinuousMap 0 h1 := by
    rw [cov.eq_liftPath_iff]
    refine ⟨continuous_const, ?_, rfl⟩
    funext t
    apply Subtype.ext
    change Complex.exp 0 = ((diffMap ((Path.refl base) t)) : ℂ)
    rw [Path.refl_apply]
    simp [diffMap, base]
  have k0 := congrFun L0 1
  have k1 := congrFun L1 1
  simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one] at k0
  rw [← k0, ← k1] at key
  exact Complex.two_pi_I_ne_zero key

theorem part_real : ¬ ContinuousMap.Homotopic swapR (ContinuousMap.id ConfR) := by
  rintro ⟨H⟩
  let b0 : ConfR := ⟨(0, 1), by norm_num⟩
  let g : unitInterval → ℝ := fun t => (H (t, b0)).1.2 - (H (t, b0)).1.1
  have hg : Continuous g := by
    have hc : Continuous fun t : unitInterval => (H (t, b0)).1 :=
      continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    exact hc.snd.sub hc.fst
  have g0 : g 0 = -1 := by
    simp only [g, ContinuousMap.Homotopy.apply_zero]
    simp [swapR, b0]
  have g1 : g 1 = 1 := by
    simp only [g, ContinuousMap.Homotopy.apply_one]
    simp [b0]
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [g0, g1]; constructor <;> norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hg hmem
  exact (H (t, b0)).2 (sub_eq_zero.1 ht).symm

theorem OMA.solution : type_of% @OMA.S_mo_185817.main :=
  ⟨part_homotopy, part_rot, part_twist, part_real⟩
