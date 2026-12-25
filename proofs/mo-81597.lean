import OMAStatements.S_mo_81597
import Mathlib

open OMA.S_mo_81597

private lemma hasFDerivAt_g (p : ℝ × ℝ → ℝ) (hp : Differentiable ℝ p) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => (w.1, w.2, p w))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z))) z :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hp z).hasFDerivAt)

private lemma fderiv_triple_decomp (f : ℝ × ℝ × ℝ →L[ℝ] ℝ) (a b c : ℝ) :
    f (a, b, c) = a * f (1, 0, 0) + b * f (0, 1, 0) + c * f (0, 0, 1) := by
  have h : (a, b, c) = a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      b • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma fderiv_pair_decomp (f : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    f (a, b) = a * f (1, 0) + b * f (0, 1) := by
  have h : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma part1 (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ)
    (hL : Differentiable ℝ L) (hLq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p)
    (z : ℝ × ℝ) :
    fderiv ℝ (hilbA L p) z (0, 1) - fderiv ℝ (hilbB L p) z (1, 0) =
      fderiv ℝ L (z.1, z.2, p z) (0, 1, 0) - fderiv ℝ (Lq L) (z.1, z.2, p z) (1, 0, 0)
      - p z * fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 1, 0)
      - fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 0, 1) * fderiv ℝ p z (1, p z) := by
  have hg := hasFDerivAt_g p hp z
  have hcompL : HasFDerivAt (fun w : ℝ × ℝ => L (w.1, w.2, p w))
      ((fderiv ℝ L (z.1, z.2, p z)).comp _) z := (hL _).hasFDerivAt.comp z hg
  have hcompLq : HasFDerivAt (hilbB L p)
      ((fderiv ℝ (Lq L) (z.1, z.2, p z)).comp _) z := (hLq _).hasFDerivAt.comp z hg
  have hA : HasFDerivAt (hilbA L p) _ z := hcompL.sub ((hp z).hasFDerivAt.mul hcompLq)
  rw [hA.fderiv, hcompLq.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [fderiv_triple_decomp (fderiv ℝ L (z.1, z.2, p z)) 0 1 (fderiv ℝ p z (0, 1)),
    fderiv_triple_decomp (fderiv ℝ (Lq L) (z.1, z.2, p z)) 0 1 (fderiv ℝ p z (0, 1)),
    fderiv_triple_decomp (fderiv ℝ (Lq L) (z.1, z.2, p z)) 1 0 (fderiv ℝ p z (1, 0)),
    fderiv_pair_decomp (fderiv ℝ p z) 1 (p z)]
  unfold Lq
  ring

private lemma hasDerivAt_Lq_along (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ)
    (hLq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p)
    (u : ℝ → ℝ) (x : ℝ) (hu : HasDerivAt u (p (x, u x)) x) :
    HasDerivAt (fun t => Lq L (t, u t, p (t, u t)))
      (fderiv ℝ (Lq L) (x, u x, p (x, u x)) (1, 0, 0)
        + p (x, u x) * fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 1, 0)
        + fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 0, 1) * fderiv ℝ p (x, u x) (1, p (x, u x))) x := by
  have hz : HasDerivAt (fun t => (t, u t)) (1, p (x, u x)) x :=
    (hasDerivAt_id x).prodMk hu
  have hg := hasFDerivAt_g p hp (x, u x)
  have hB := (hLq (x, u x, p (x, u x))).hasFDerivAt.comp (x, u x) hg
  have hcomp := hB.comp_hasDerivAt x hz
  have hval : ((fderiv ℝ (Lq L) (x, u x, p (x, u x))).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p (x, u x))))) (1, p (x, u x)) =
      fderiv ℝ (Lq L) (x, u x, p (x, u x)) (1, 0, 0)
        + p (x, u x) * fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 1, 0)
        + fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 0, 1) * fderiv ℝ p (x, u x) (1, p (x, u x)) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [fderiv_triple_decomp (fderiv ℝ (Lq L) (x, u x, p (x, u x))) 1 (p (x, u x))
      (fderiv ℝ p (x, u x) (1, p (x, u x)))]
    ring
  rw [← hval]
  exact hcomp

theorem OMA.solution : type_of% @OMA.S_mo_81597.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro L p hL hLq hp hflow
    constructor
    · intro hcurl u hu x
      have hp1 := part1 L p hL hLq hp (x, u x)
      rw [hcurl (x, u x), sub_self] at hp1
      have hval : fderiv ℝ (Lq L) (x, u x, p (x, u x)) (1, 0, 0)
          + p (x, u x) * fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 1, 0)
          + fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 0, 1) * fderiv ℝ p (x, u x) (1, p (x, u x)) =
          fderiv ℝ L (x, u x, p (x, u x)) (0, 1, 0) := by linarith
      rw [← hval]
      exact hasDerivAt_Lq_along L p hLq hp u x (hu x)
    · intro hEL z
      obtain ⟨u, hux, hu⟩ := hflow z
      have h1 := hasDerivAt_Lq_along L p hLq hp u z.1 (hu z.1)
      have h2 := hEL u hu z.1
      have heq := h1.unique h2
      rw [hux] at heq
      have hp1 := part1 L p hL hLq hp z
      linarith
  · intro L p S hL hp hS hexcess u v v' a b hab hu hv hv' hva hvb
    have hderiv_comp : ∀ (w w' : ℝ → ℝ) (x : ℝ), HasDerivAt w (w' x) x →
        HasDerivAt (fun t => S (t, w t)) (hilbA L p (x, w x) + w' x * hilbB L p (x, w x)) x := by
      intro w w' x hw
      have hz : HasDerivAt (fun t => (t, w t)) (1, w' x) x := (hasDerivAt_id x).prodMk hw
      have h := (hS (x, w x)).comp_hasDerivAt x hz
      rw [show hilbA L p (x, w x) + w' x * hilbB L p (x, w x) =
          (hilbA L p (x, w x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            hilbB L p (x, w x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, w' x) by
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]; ring]
      exact h
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
    have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
    have hint_u : ∫ x in a..b, L (x, u x, p (x, u x)) = S (b, u b) - S (a, u a) := by
      have hd : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun t => S (t, u t)) (L (x, u x, p (x, u x))) x := by
        intro x _
        have h := hderiv_comp u (fun t => p (t, u t)) x (hu x)
        convert h using 1
        unfold hilbA hilbB; ring
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_
      exact (hL.comp (continuous_id.prodMk (hu_cont.prodMk (hp.comp (continuous_id.prodMk hu_cont))))).intervalIntegrable a b
    have hg_cont : Continuous (fun x => L (x, v x, v' x)) :=
      hL.comp (continuous_id.prodMk (hv_cont.prodMk hv'))
    let G : ℝ → ℝ := fun t => (∫ x in a..t, L (x, v x, v' x)) - S (t, v t)
    have hG_deriv : ∀ x : ℝ, HasDerivAt G (excess L x (v x) (p (x, v x)) (v' x)) x := by
      intro x
      have h1 : HasDerivAt (fun t => ∫ y in a..t, L (y, v y, v' y)) (L (x, v x, v' x)) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable a x)
          (hg_cont.stronglyMeasurableAtFilter _ _)
          hg_cont.continuousAt
      have h2 := hderiv_comp v v' x (hv x)
      rw [show excess L x (v x) (p (x, v x)) (v' x) =
          L (x, v x, v' x) - (hilbA L p (x, v x) + v' x * hilbB L p (x, v x)) by
        unfold excess hilbA hilbB; ring]
      exact h1.sub h2
    have hG_mono : MonotoneOn G (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (continuous_iff_continuousAt.mpr fun x => (hG_deriv x).continuousAt).continuousOn
        (fun x _ => (hG_deriv x).differentiableAt.differentiableWithinAt)
        (fun x _ => by rw [(hG_deriv x).deriv]; exact hexcess x (v x) (v' x))
    have hle : G a ≤ G b := hG_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp only [G] at hle
    rw [intervalIntegral.integral_same, zero_sub, hva, hvb] at hle
    linarith
