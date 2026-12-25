import OMAStatements.S_mo_81597

open OMA.S_mo_81597

namespace OMA.P81597

theorem split3 (T : ℝ × ℝ × ℝ →L[ℝ] ℝ) (x y c : ℝ) :
    T (x, y, c) = x * T (1, 0, 0) + y * T (0, 1, 0) + c * T (0, 0, 1) := by
  have h : ((x, y, c) : ℝ × ℝ × ℝ) =
      x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

theorem split2 (T : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    T (x, y) = x * T (1, 0) + y * T (0, 1) := by
  have h : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem hasFDerivAt_graph (p : ℝ × ℝ → ℝ) (hp : Differentiable ℝ p) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => (z.1, z.2, p z))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z))) z := by
  first
  | exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hp z).hasFDerivAt)
  | exact hasFDerivAt_fst.prod (hasFDerivAt_snd.prod (hp z).hasFDerivAt)

theorem partA1 (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (hL : Differentiable ℝ L)
    (hLq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p) (z : ℝ × ℝ) :
    fderiv ℝ (hilbA L p) z (0, 1) - fderiv ℝ (hilbB L p) z (1, 0) =
      fderiv ℝ L (z.1, z.2, p z) (0, 1, 0) - fderiv ℝ (Lq L) (z.1, z.2, p z) (1, 0, 0)
      - p z * fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 1, 0)
      - fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 0, 1) * fderiv ℝ p z (1, p z) := by
  have hg := hasFDerivAt_graph p hp z
  have hB : HasFDerivAt (hilbB L p) ((fderiv ℝ (Lq L) (z.1, z.2, p z)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z)))) z :=
    (hLq (z.1, z.2, p z)).hasFDerivAt.comp z hg
  have hB2 : HasFDerivAt (fun z : ℝ × ℝ => Lq L (z.1, z.2, p z))
      ((fderiv ℝ (Lq L) (z.1, z.2, p z)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z)))) z := hB
  have hL2 : HasFDerivAt (fun z : ℝ × ℝ => L (z.1, z.2, p z))
      ((fderiv ℝ L (z.1, z.2, p z)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z)))) z :=
    (hL (z.1, z.2, p z)).hasFDerivAt.comp z hg
  have hA : HasFDerivAt (hilbA L p)
      ((fderiv ℝ L (z.1, z.2, p z)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z))) -
        (p z • (fderiv ℝ (Lq L) (z.1, z.2, p z)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z))) +
          Lq L (z.1, z.2, p z) • fderiv ℝ p z)) z :=
    hL2.sub ((hp z).hasFDerivAt.mul hB2)
  have eB : fderiv ℝ (hilbB L p) z (1, 0) =
      fderiv ℝ (Lq L) (z.1, z.2, p z) (1, 0, fderiv ℝ p z (1, 0)) := by
    rw [hB.fderiv]; rfl
  have eA : fderiv ℝ (hilbA L p) z (0, 1) =
      fderiv ℝ L (z.1, z.2, p z) (0, 1, fderiv ℝ p z (0, 1)) -
        (p z * fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 1, fderiv ℝ p z (0, 1)) +
          Lq L (z.1, z.2, p z) * fderiv ℝ p z (0, 1)) := by
    rw [hA.fderiv]; rfl
  have e1 := split3 (fderiv ℝ L (z.1, z.2, p z)) 0 1 (fderiv ℝ p z (0, 1))
  have e2 := split3 (fderiv ℝ (Lq L) (z.1, z.2, p z)) 0 1 (fderiv ℝ p z (0, 1))
  have e3 := split3 (fderiv ℝ (Lq L) (z.1, z.2, p z)) 1 0 (fderiv ℝ p z (1, 0))
  have e4 := split2 (fderiv ℝ p z) 1 (p z)
  have hdef : Lq L (z.1, z.2, p z) = fderiv ℝ L (z.1, z.2, p z) (0, 0, 1) := rfl
  rw [eA, eB, e1, e2, e3, e4, hdef]
  ring

theorem partA2 (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ)
    (hLq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p) (u : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (p (x, u x)) x) (x : ℝ) :
    HasDerivAt (fun t => Lq L (t, u t, p (t, u t)))
      (fderiv ℝ (Lq L) (x, u x, p (x, u x)) (1, 0, 0)
        + p (x, u x) * fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 1, 0)
        + fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 0, 1) * fderiv ℝ p (x, u x) (1, p (x, u x)))
      x := by
  have hz : HasDerivAt (fun t => (t, u t)) ((1 : ℝ), p (x, u x)) x := by
    first
    | exact (hasDerivAt_id' x).prodMk (hu x)
    | exact (hasDerivAt_id' x).prod (hu x)
  have hpz : HasDerivAt (fun t => p (t, u t)) (fderiv ℝ p (x, u x) (1, p (x, u x))) x :=
    (hp (x, u x)).hasFDerivAt.comp_hasDerivAt x hz
  have hw : HasDerivAt (fun t => (t, u t, p (t, u t)))
      ((1 : ℝ), p (x, u x), fderiv ℝ p (x, u x) (1, p (x, u x))) x := by
    first
    | exact (hasDerivAt_id' x).prodMk ((hu x).prodMk hpz)
    | exact (hasDerivAt_id' x).prod ((hu x).prod hpz)
  have h := (hLq (x, u x, p (x, u x))).hasFDerivAt.comp_hasDerivAt x hw
  refine h.congr_deriv ?_
  rw [split3]
  ring

theorem partA3 (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (hL : Differentiable ℝ L)
    (hLq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p)
    (H : ∀ z : ℝ × ℝ, ∃ u : ℝ → ℝ, u z.1 = z.2 ∧ ∀ x, HasDerivAt u (p (x, u x)) x) :
    (∀ z : ℝ × ℝ, fderiv ℝ (hilbA L p) z (0, 1) = fderiv ℝ (hilbB L p) z (1, 0)) ↔
      ∀ u : ℝ → ℝ, (∀ x, HasDerivAt u (p (x, u x)) x) → ∀ x,
        HasDerivAt (fun t => Lq L (t, u t, p (t, u t)))
          (fderiv ℝ L (x, u x, p (x, u x)) (0, 1, 0)) x := by
  constructor
  · intro hc u hu x
    have h1 := partA1 L p hL hLq hp (x, u x)
    rw [hc (x, u x), sub_self] at h1
    refine (partA2 L p hLq hp u hu x).congr_deriv ?_
    linear_combination h1
  · intro hE z
    obtain ⟨x0, y0⟩ := z
    obtain ⟨u, hz, hu⟩ := H (x0, y0)
    simp only at hz
    subst hz
    have h1 := partA1 L p hL hLq hp (x0, u x0)
    have h2 := (partA2 L p hLq hp u hu x0).unique (hE u hu x0)
    simp only at h1
    linear_combination h1 - h2

theorem curve_deriv (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (S : ℝ × ℝ → ℝ)
    (hS : ∀ z : ℝ × ℝ, HasFDerivAt S (hilbA L p z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        hilbB L p z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (w w' : ℝ → ℝ) (hw : ∀ x, HasDerivAt w (w' x) x) (x : ℝ) :
    HasDerivAt (fun t => S (t, w t))
      (hilbA L p (x, w x) + hilbB L p (x, w x) * w' x) x := by
  have hz : HasDerivAt (fun t => (t, w t)) ((1 : ℝ), w' x) x := by
    first
    | exact (hasDerivAt_id' x).prodMk (hw x)
    | exact (hasDerivAt_id' x).prod (hw x)
  have h := (hS (x, w x)).comp_hasDerivAt x hz
  refine h.congr_deriv ?_
  simp

theorem partB (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (S : ℝ × ℝ → ℝ)
    (hLc : Continuous L) (hpc : Continuous p)
    (hS : ∀ z : ℝ × ℝ, HasFDerivAt S (hilbA L p z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        hilbB L p z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (hE : ∀ x y q : ℝ, 0 ≤ excess L x y (p (x, y)) q)
    (u v v' : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hu : ∀ x, HasDerivAt u (p (x, u x)) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : Continuous v') (ha : v a = u a) (hb : v b = u b) :
    ∫ x in a..b, L (x, u x, p (x, u x)) ≤ ∫ x in a..b, L (x, v x, v' x) := by
  have uc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have vc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have du := curve_deriv L p S hS u (fun x => p (x, u x)) hu
  have dv := curve_deriv L p S hS v v' hv
  have cu : Continuous fun t => S (t, u t) :=
    continuous_iff_continuousAt.2 fun x => (du x).continuousAt
  have cv : Continuous fun t => S (t, v t) :=
    continuous_iff_continuousAt.2 fun x => (dv x).continuousAt
  have iu : Continuous fun x => L (x, u x, p (x, u x)) :=
    hLc.comp (continuous_id.prodMk (uc.prodMk (hpc.comp (continuous_id.prodMk uc))))
  have iv : Continuous fun x => L (x, v x, v' x) :=
    hLc.comp (continuous_id.prodMk (vc.prodMk hv'))
  have I1 : ∫ x in a..b, L (x, u x, p (x, u x)) ≤ S (b, u b) - S (a, u a) :=
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab cu.continuousOn
      (fun x _ => (du x).hasDerivWithinAt) iu.integrableOn_Icc
      (fun x _ => le_of_eq (by simp only [hilbA, hilbB]; ring))
  have I2 : S (b, v b) - S (a, v a) ≤ ∫ x in a..b, L (x, v x, v' x) :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab cv.continuousOn
      (fun x _ => (dv x).hasDerivWithinAt) iv.integrableOn_Icc
      (fun x _ => by
        have := hE x (v x) (v' x)
        simp only [excess] at this
        simp only [hilbA, hilbB]
        linarith)
  rw [ha, hb] at I2
  linarith

end OMA.P81597

theorem OMA.solution : type_of% @OMA.S_mo_81597.main :=
  ⟨OMA.P81597.partA1, OMA.P81597.partA3, OMA.P81597.partB⟩
