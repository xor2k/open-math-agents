import OMAStatements.S_mo_154302

open scoped ContDiff Interval Topology
open Complex Metric Set
noncomputable section

namespace OMA.Mo154302Aux
open OMA.S_mo_154302

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def pack : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private theorem pack_parts (p : ℝ × ℝ) :
    (pack p).re = p.1 ∧ (pack p).im = p.2 := by
  have h := Complex.equivRealProdCLM.apply_symm_apply p
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem pack_zero (p : ℝ × ℝ) : pack p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply Prod.ext
    · simpa [h] using (pack_parts p).1.symm
    · simpa [h] using (pack_parts p).2.symm
  · rintro rfl
    exact map_zero pack

private theorem cr_im {J : Space E → Space E →L[ℝ] Space E}
    {F : Space E → ℂ} {z : Space E} (h : DifferentiableAt ℝ F z) (hc : CR J F z) :
    HasFDerivAt (fun w => (F w).im) (form J (fun w => (F w).re) z) z := by
  have hre : HasFDerivAt (fun w => (F w).re)
      (Complex.reCLM.comp (fderiv ℝ F z)) z := Complex.reCLM.hasFDerivAt.comp z h.hasFDerivAt
  have him := Complex.imCLM.hasFDerivAt.comp z h.hasFDerivAt
  apply him.congr_fderiv
  unfold form
  rw [hre.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg Complex.im (hc v)
  simp [Complex.mul_im] at hv
  simpa using eq_neg_of_add_eq_zero_left hv

private theorem radial_eq {J : Space E → Space E →L[ℝ] Space E}
    {u V : Space E → ℝ} {r : ℝ} {z : Space E} (hz : z ∈ ball 0 r)
    (hs : ∀ w ∈ ball (0 : Space E) r, ContDiffAt ℝ ∞ V w)
    (hd : ∀ w ∈ ball (0 : Space E) r, HasFDerivAt V (form J u w) w) :
    radial J u z = V z - V 0 := by
  have hseg (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : t • z ∈ ball 0 r := by
    rw [uIcc_of_le zero_le_one, mem_Icc] at ht
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt
      (by simpa [mem_ball, dist_zero_right] using hz)
  have hc : ContinuousOn (fun t : ℝ => fderiv ℝ V (t • z) z) (uIcc 0 1) := by
    intro t ht
    have hh : ContDiffAt ℝ 0 (fderiv ℝ V) (t • z) :=
      (hs _ (hseg t ht)).fderiv_right (by simp)
    have hp : ContinuousAt (fun t : ℝ => t • z) t :=
      (continuous_id.smul (continuous_const (y := z))).continuousAt
    have hh' : ContinuousAt (fun t : ℝ => fderiv ℝ V (t • z)) t :=
      hh.continuousAt.comp (f := fun t : ℝ => t • z) hp
    exact (hh'.clm_apply continuousAt_const).continuousWithinAt
  calc
    radial J u z = ∫ t : ℝ in 0..1, fderiv ℝ V (t • z) z := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg (fun L : Space E →L[ℝ] ℝ => L z) (hd _ (hseg t ht)).fderiv.symm
    _ = V z - V 0 := by
      simpa only [one_smul, zero_smul] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => V (t • z))
          (fun t ht => by
            simpa only [one_smul, Function.comp_apply, Function.comp_def, id_eq] using ((hs _ (hseg t ht)).differentiableAt
              (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z))
          hc.intervalIntegrable)

private theorem cr_pack {J : Space E → Space E →L[ℝ] Space E}
    {u V : Space E → ℝ} {z : Space E}
    (hu : DifferentiableAt ℝ u z) (hv : HasFDerivAt V (form J u z) z)
    (hj : ∀ v, J z (J z v) = -v) :
    CR J (fun w => pack (u w, V w)) z := by
  unfold CR
  have h : HasFDerivAt (fun w => pack (u w, V w))
      (pack.comp ((fderiv ℝ u z).prod (form J u z))) z :=
    pack.hasFDerivAt.comp z (hu.hasFDerivAt.prodMk hv)
  rw [h.fderiv]
  intro v
  apply Complex.ext
  · change (pack (fderiv ℝ u z v, form J u z v) +
      I * pack (fderiv ℝ u z (J z v), form J u z (J z v))).re = _
    simp [Complex.mul_re, (pack_parts _).1, (pack_parts _).2, form, hj]
  · change (pack (fderiv ℝ u z v, form J u z v) +
      I * pack (fderiv ℝ u z (J z v), form J u z (J z v))).im = _
    simp [Complex.mul_im, (pack_parts _).1, (pack_parts _).2, form]

private def xcoord : Space E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))

private def normal : Space E →L[ℝ] Space E :=
  (0 : Space E →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E (ℝ × ℝ))

private theorem normal_apply (v : Space E) : normal v = (0, v.2) := rfl
private theorem xcoord_apply (v : Space E) : xcoord v = v.2.1 := rfl

private theorem x_normal {A : Space E →L[ℝ] Space E}
    (hA : ∀ v, divisor v → divisor (A v)) (v : Space E) :
    xcoord (A (normal v)) = xcoord (A v) := by
  have ht : divisor (v - normal v) := by simp [divisor, normal_apply]
  have h := congrArg Prod.fst (hA _ ht)
  change xcoord (A (v - normal v)) = 0 at h
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

private theorem weak_eq (J : Space E → Space E →L[ℝ] Space E) (R : ℝ) (hR : 0 < R)
    (hJ : ∀ z ∈ ball (0 : Space E) R, ContDiffAt ℝ ∞ J z ∧
        (∀ v, J z (J z v) = -v) ∧ (divisor z → ∀ v, divisor v → divisor (J z v))) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∃ F : Space E → ℂ, ∀ z ∈ ball (0 : Space E) r,
      ContDiffAt ℝ ∞ F z ∧ (F z = 0 ↔ divisor z) ∧
      (divisor z → CR J F z ∧ fderiv ℝ F z (0, 1, 0) ≠ 0) := by
  let e : Space E := (0, 0, 1)
  let a : Space E := (0, 1, 0)
  let b : Space E → ℝ := fun z => xcoord (J z e)
  have h0 := hJ 0 (mem_ball_self hR)
  have hb : b 0 ≠ 0 := by
    intro hb
    have hx (v : Space E) : xcoord (J 0 v) = xcoord v * xcoord (J 0 a) := by
      rw [← x_normal (h0.2.2 (by simp [divisor])) v]
      have hv : normal v = xcoord v • a + v.2.2 • e := by
        rcases v with ⟨v, s, t⟩
        simp [normal_apply, xcoord_apply, a, e]
      simp [hv, show xcoord (J 0 e) = 0 from hb]
    have hh := hx (J 0 a)
    rw [h0.2.1, map_neg] at hh
    have ha : xcoord a = 1 := rfl
    rw [ha] at hh
    nlinarith [sq_nonneg (xcoord (J 0 a))]
  have hc : ContinuousAt b 0 :=
    xcoord.continuous.continuousAt.comp (h0.1.continuousAt.clm_apply continuousAt_const)
  have hne : {z | b z ≠ 0} ∈ 𝓝 (0 : Space E) :=
    hc (isOpen_compl_singleton.mem_nhds hb)
  obtain ⟨s, hs, hsb⟩ := Metric.mem_nhds_iff.mp hne
  let V : Space E → ℝ := fun w => -xcoord (J w (normal w))
  refine ⟨min R s, lt_min hR hs, min_le_left .., fun w => pack (xcoord w, V w), ?_⟩
  intro z hz
  have hj := hJ z (ball_subset_ball (min_le_left ..) hz)
  have hsV : ContDiffAt ℝ ∞ V z :=
    (xcoord.contDiff.contDiffAt.comp z (hj.1.clm_apply normal.contDiff.contDiffAt)).neg
  refine ⟨pack.contDiff.contDiffAt.comp z (xcoord.contDiff.contDiffAt.prodMk hsV), ?_, ?_⟩
  · rw [pack_zero]
    constructor
    · intro h
      have hx : xcoord z = 0 := congrArg Prod.fst h
      have hy : V z = 0 := congrArg Prod.snd h
      have hn : normal z = z.2.2 • e := by
        have hx' : z.2.1 = 0 := hx
        simpa [normal_apply, e] using (Prod.ext hx' rfl : z.2 = (0, z.2.2))
      have hby : z.2.2 * b z = 0 := by
        simpa [V, hn, b] using hy
      have hbz : b z ≠ 0 := hsb (ball_subset_ball (min_le_right ..) hz)
      exact Prod.ext hx ((mul_eq_zero.mp hby).resolve_right hbz)
    · intro h
      have hn : normal z = 0 := by simp [normal_apply, show z.2 = 0 from h]
      have hx : xcoord z = 0 := congrArg Prod.fst h
      exact Prod.ext hx (by simp [V, hn])
  · intro hzD
    have hn : normal z = 0 := by simp [normal_apply, show z.2 = 0 from hzD]
    have hv : HasFDerivAt V (form J xcoord z) z := by
      have hh := (xcoord.hasFDerivAt.comp z
        ((hj.1.differentiableAt (by simp)).hasFDerivAt.clm_apply normal.hasFDerivAt)).neg
      apply hh.congr_fderiv
      rw [form, ((xcoord (E := E)).hasFDerivAt (x := z)).fderiv]
      apply ContinuousLinearMap.ext
      intro v
      simpa [hn] using x_normal (hj.2.2 hzD) v
    refine ⟨cr_pack (xcoord (E := E)).differentiableAt hv hj.2.1, ?_⟩
    have h : HasFDerivAt (fun w => pack (xcoord w, V w))
        (pack.comp (xcoord.prod (form J xcoord z))) z :=
      pack.hasFDerivAt.comp z (xcoord.hasFDerivAt.prodMk hv)
    rw [h.fderiv]
    intro he
    have he' : pack (xcoord a, form J xcoord z a) = 0 := he
    have he'' := congrArg Complex.re he'
    rw [Complex.zero_re, (pack_parts _).1] at he''
    exact one_ne_zero he''

end OMA.Mo154302Aux

open OMA.S_mo_154302 OMA.Mo154302Aux

theorem OMA.solution : type_of% @OMA.S_mo_154302.main := by
  intro E _ _ _ J R hR hJ
  refine ⟨?_, weak_eq J R hR hJ⟩
  constructor
  · rintro ⟨r, hr, hrR, F, hF⟩
    let u : Space E → ℝ := fun z => (F z).re
    let V : Space E → ℝ := fun z => (F z).im
    have hs (z) (hz : z ∈ ball (0 : Space E) r) : ContDiffAt ℝ ∞ V z :=
      Complex.imCLM.contDiff.contDiffAt.comp z (hF z hz).1
    have hd (z) (hz : z ∈ ball (0 : Space E) r) : HasFDerivAt V (form J u z) z :=
      cr_im ((hF z hz).1.differentiableAt (by simp)) (hF z hz).2.2
    have hV0 : V 0 = 0 := by
      have hh := (hF 0 (mem_ball_self hr)).2.1.mpr (by simp [divisor])
      simp [V, hh]
    have heq (z) (hz : z ∈ ball (0 : Space E) r) : radial J u z = V z := by
      simpa [hV0] using radial_eq hz hs hd
    refine ⟨r, hr, hrR, u, fun z hz => ?_⟩
    have he : radial J u =ᶠ[𝓝 z] V :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun w hw => heq w hw)
    refine ⟨Complex.reCLM.contDiff.contDiffAt.comp z (hF z hz).1,
      (hs z hz).congr_of_eventuallyEq he, (hd z hz).congr_of_eventuallyEq he, ?_⟩
    rw [heq z hz, ← (hF z hz).2.1]
    exact ⟨fun h => Complex.ext h.1 h.2, fun h => by simp [u, V, h]⟩
  · rintro ⟨r, hr, hrR, u, hu⟩
    refine ⟨r, hr, hrR, fun z => pack (u z, radial J u z), fun z hz => ?_⟩
    obtain ⟨hs, ht, hd, he⟩ := hu z hz
    refine ⟨pack.contDiff.contDiffAt.comp z (hs.prodMk ht), ?_,
      cr_pack (hs.differentiableAt (by simp)) hd (hJ z (ball_subset_ball hrR hz)).2.1⟩
    rw [pack_zero, ← he]
    exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
