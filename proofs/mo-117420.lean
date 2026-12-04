import OMAStatements.S_mo_117420
open OMA.S_mo_117420
open Set

namespace OrbitCounterexample

def U : Set ℂ := {z | z ≠ 0}

noncomputable def density (z : ℂ) : ℝ := (Complex.normSq z)⁻¹

noncomputable def rotate (t : ℝ) (z : ℂ) : ℂ := Complex.exp ((t : ℂ) * Complex.I) * z

noncomputable def moment (z : ℂ) : ℝ := (-1 / 2) * Real.log (Complex.normSq z)

lemma openU : IsOpen U := isClosed_singleton.isOpen_compl

lemma smoothNormSq : ContDiff ℝ ⊤ (fun z : ℂ => Complex.normSq z) := by
  simp only [Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))

lemma smoothDensity : ContDiffOn ℝ ⊤ density U := by
  exact smoothNormSq.contDiffOn.inv (fun z hz => (Complex.normSq_pos.mpr hz).ne')

lemma circleAction : IsCircleAction U rotate := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [rotate]
  · intro s t z hz
    simp [rotate, add_mul, Complex.exp_add, mul_assoc]
  · intro z hz
    simp [rotate]
  · intro t z hz
    exact mul_ne_zero (Complex.exp_ne_zero _) hz
  · unfold rotate
    exact (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).mul
      contDiff_snd |>.contDiffOn

lemma smoothMoment : ContDiffOn ℝ ⊤ moment U := by
  exact contDiffOn_const.mul (smoothNormSq.contDiffOn.log
    (fun z hz => (Complex.normSq_pos.mpr hz).ne'))

lemma momentFormula (z : ℂ) : moment z = -Real.log ‖z‖ := by
  rw [moment, Complex.normSq_eq_norm_sq, Real.log_pow]
  push_cast
  ring

lemma properMoment (K : Set ℝ) (hK : IsCompact K) :
    IsCompact {z | z ∈ U ∧ moment z ∈ K} := by
  let F : ℝ × ℂ → ℂ := fun q => (Real.exp (-q.1) : ℂ) * q.2
  have hc : Continuous F := by
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.neg)).mul
      continuous_snd
  have heq : F '' (K ×ˢ Metric.sphere (0 : ℂ) 1) = {z | z ∈ U ∧ moment z ∈ K} := by
    ext z
    constructor
    · rintro ⟨⟨m, w⟩, ⟨hm, hw⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hn : ‖F (m, w)‖ = Real.exp (-m) := by
        change ‖(Real.exp (-m) : ℂ) * w‖ = _
        rw [norm_mul, hw', mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
      refine ⟨?_, ?_⟩
      · change F (m, w) ≠ 0
        intro h
        rw [h, norm_zero] at hn
        exact (Real.exp_pos _).ne' hn.symm
      · rwa [momentFormula, hn, Real.log_exp, neg_neg]
    · rintro ⟨hz, hm⟩
      have hz' : z ≠ 0 := hz
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz'
      have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      refine ⟨(moment z, z / (‖z‖ : ℂ)), ⟨hm, ?_⟩, ?_⟩
      · simp [Complex.norm_real, hp.ne']
      · change (Real.exp (-moment z) : ℂ) * (z / (‖z‖ : ℂ)) = z
        rw [momentFormula, neg_neg, Real.exp_log hp]
        field_simp
  rw [← heq]
  exact (hK.prod (isCompact_sphere _ _)).image hc

lemma hamiltonian : IsHamiltonianProper U density rotate moment := by
  refine ⟨smoothMoment, ?_, properMoment⟩
  intro z hz v
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have hsq := (hr.mul hr).add (hi.mul hi)
  have hlog := (Real.hasDerivAt_log (Complex.normSq_pos.mpr hz).ne').hasFDerivAt.comp z hsq
  have hm := hlog.const_mul (-1 / 2)
  have hmoment := congrArg (fun D : ℂ →L[ℝ] ℝ => D v) hm.fderiv
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
  have hrotation : deriv (fun t : ℝ => rotate t z) 0 = Complex.I * z := by
    simpa [rotate] using (ht.cexp.mul_const z).deriv
  rw [hrotation]
  rw [show (fderiv ℝ moment z) v = _ from hmoment]
  simp [density, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

lemma constantLift {g : unitInterval → ℝ} (hg : Continuous g) {c : Circle}
    (hc : ∀ s, Circle.exp (g s) = c) : ∀ s, g s = g 0 := by
  have he : g = fun _ => g 0 := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq hg continuous_const ?_ 0 rfl
    funext s
    exact (hc s).trans (hc 0).symm
  intro s
  exact congrFun he s

lemma notContractible : ¬ LoopContractible U rotate 1 := by
  rintro ⟨H, hH, hn, h0, h1, hb⟩
  let J := fun q : unitInterval × unitInterval => H (q.1.val, q.2.val)
  have hc : Continuous J := by
    exact hH.comp_continuous
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun q => ⟨q.1.property, q.2.property⟩)
  have hJ (q : unitInterval × unitInterval) : J q ≠ 0 :=
    hn (show (q.1.val, q.2.val) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨q.1.property, q.2.property⟩)
  let N := fun q : unitInterval × unitInterval => J q / (‖J q‖ : ℂ)
  have hN (q : unitInterval × unitInterval) : N q ∈ Metric.sphere (0 : ℂ) 1 := by
    have hp : 0 < ‖J q‖ := norm_pos_iff.mpr (hJ q)
    simp [N, Complex.norm_real, hp.ne']
  let G : C(unitInterval × unitInterval, Circle) :=
    ⟨fun q => ⟨N q, hN q⟩, (hc.div₀ (Complex.continuous_ofReal.comp hc.norm)
      (fun q => by
        change (‖J q‖ : ℂ) ≠ 0
        exact_mod_cast norm_ne_zero_iff.mpr (hJ q))).subtype_mk hN⟩
  let angle : C(unitInterval, ℝ) :=
    ⟨fun s => 2 * Real.pi * s.val, continuous_const.mul continuous_subtype_val⟩
  have normalize (q : unitInterval × unitInterval) (w : Circle) (hw : J q = (w : ℂ)) :
      G q = w := by
    apply Circle.coe_injective
    change J q / (‖J q‖ : ℂ) = (w : ℂ)
    simp [hw, Circle.norm_coe]
  have hG0 (s : unitInterval) : G (0, s) = Circle.exp (angle s) := by
    apply normalize
    simpa [J, angle, rotate, Circle.coe_exp] using h0 s.val s.property
  have hG1 (s : unitInterval) : G (1, s) = 1 := by
    apply normalize
    simpa [J, Circle.coe_one] using h1 s.val s.property
  have hGb0 (t : unitInterval) : G (t, 0) = 1 := by
    apply normalize
    simpa [J, Circle.coe_one] using (hb t.val t.property).1
  have hGb1 (t : unitInterval) : G (t, 1) = 1 := by
    apply normalize
    simpa [J, Circle.coe_one] using (hb t.val t.property).2
  let L := Circle.isCoveringMap_exp.liftHomotopy G angle hG0
  have hL (q : unitInterval × unitInterval) : Circle.exp (L q) = G q :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G angle hG0) q
  have hL0 (s : unitInterval) : L (0, s) = angle s :=
    Circle.isCoveringMap_exp.liftHomotopy_zero G angle hG0 s
  have hleft : L (1, 0) = L (0, 0) :=
    constantLift (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => (hL (t, 0)).trans (hGb0 t)) 1
  have hright : L (1, 1) = L (0, 1) :=
    constantLift (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t => (hL (t, 1)).trans (hGb1 t)) 1
  have htop : L (1, 1) = L (1, 0) :=
    constantLift (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s => (hL (1, s)).trans (hG1 s)) 1
  have he : angle 1 = angle 0 :=
    (hL0 1).symm.trans (hright.symm.trans (htop.trans (hleft.trans (hL0 0))))
  simp [angle, Real.pi_ne_zero] at he

end OrbitCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117420.main) := by
  intro h
  open OrbitCounterexample in
  exact notContractible (h U openU density smoothDensity
    (fun z hz => inv_pos.mpr (Complex.normSq_pos.mpr hz))
    rotate circleAction moment hamiltonian 1 (by exact one_ne_zero))
