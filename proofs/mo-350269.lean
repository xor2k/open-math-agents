import OMAStatements.S_mo_350269
open OMA.S_mo_350269
open MeasureTheory Set

private lemma mo350269_zero_regular {n : ℕ} : Regular (fun (_ : E n) (_ : ℝ) => 0) := by
  refine ⟨continuous_const, ?_⟩
  intro T hT
  exact ⟨0, fun x t ht => by simp⟩

private lemma mo350269_zero_heat {n : ℕ} {s c : ℝ} {D : Set (E n)} :
    Heat s c D (fun _ _ => 0) := by
  intro x hx t ht
  have h : integrand s (fun (_ : E n) => 0) x = 0 := by
    ext z
    simp [integrand]
  rw [h]
  simpa using (hasDerivAt_const t (0 : ℝ))

private lemma mo350269_localize {n : ℕ} {D : Set (E n)} (hD : IsOpen D)
    {g h : E n → ℝ} (hg : ContinuousOn g D) (hh : ContinuousOn h D)
    (htest : ∀ f, Test D f →
      IntegrableOn (fun z => g z * f z) D ∧ IntegrableOn (fun z => h z * f z) D ∧
        (∫ z in D, g z * f z) ≤ ∫ z in D, h z * f z)
    {y : E n} (hy : y ∈ D) : g y ≤ h y := by
  by_contra! hlt
  let U := D ∩ (fun z => g z - h z) ⁻¹' Ioi (0 : ℝ)
  have hyD := hD.mem_nhds hy
  have hU : U ∈ nhds y :=
    Filter.inter_mem hyD
      (((hg.sub hh) y hy).continuousAt hyD (Ioi_mem_nhds (sub_pos.mpr hlt)))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hK : Metric.closedBall y r ⊆ U := by
    intro z hz
    exact hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrR))
  let f : E n → ℝ := fun z => max (r - dist z y) 0
  have hfcont : Continuous f :=
    (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
  have hfnonneg (z : E n) : 0 ≤ f z := le_max_right _ _
  have hfzero (z : E n) (hz : z ∉ Metric.closedBall y r) : f z = 0 := by
    have hz' : ¬ dist z y ≤ r := fun hz' => hz (Metric.mem_closedBall.mpr hz')
    exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hz'))
  have hf : Test D f :=
    ⟨hfcont, hfnonneg, Metric.closedBall y r, isCompact_closedBall y r,
      fun z hz => (hK hz).1, hfzero⟩
  obtain ⟨ig, ih, hle⟩ := htest f hf
  let F : E n → ℝ := fun z => g z * f z - h z * f z
  have iF : IntegrableOn F D := ig.sub ih
  have hF (z : E n) (hz : z ∈ Metric.closedBall y r) : 0 < g z - h z :=
    (hK hz).2
  have hFnonneg (z : E n) : 0 ≤ F z := by
    change 0 ≤ g z * f z - h z * f z
    rw [← sub_mul]
    by_cases hz : z ∈ Metric.closedBall y r
    · exact mul_nonneg (hF z hz).le (hfnonneg z)
    · rw [hfzero z hz, mul_zero]
  have hFpos (z : E n) (hz : z ∈ Metric.ball y r) : 0 < F z := by
    change 0 < g z * f z - h z * f z
    rw [← sub_mul]
    exact mul_pos (hF z (Metric.ball_subset_closedBall hz))
      ((sub_pos.mpr (Metric.mem_ball.mp hz)).trans_le (le_max_left _ _))
  have hvol : 0 < volume (Metric.ball y r) := by
    first
    | exact Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self hr⟩
    | exact measure_ball_pos volume y hr
    | exact?
  have hsub : Metric.ball y r ⊆ Function.support F :=
    fun z hz => ne_of_gt (hFpos z hz)
  have hvol' : 0 < (volume.restrict D) (Function.support F) := by
    calc
      0 < volume (Metric.ball y r) := hvol
      _ = (volume.restrict D) (Metric.ball y r) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          inter_eq_left.mpr (fun z hz => (hK (Metric.ball_subset_closedBall hz)).1)]
      _ ≤ (volume.restrict D) (Function.support F) := measure_mono hsub
  have hpos : 0 < ∫ z in D, F z :=
    (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hFnonneg) iF).2 hvol'
  change 0 < ∫ z in D, (g z * f z - h z * f z) at hpos
  rw [integral_sub ig ih] at hpos
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_350269.main := by
  intro n hn D hD hbounded s c hs hs' hc cmpD cmpU k hk hex x hx y hy t ht
  obtain ⟨hkc, hfreec⟩ := hk x hx t ht
  have hb (f : E n → ℝ) (hf : Test D f) :
      IntegrableOn (fun z => k x z t * f z) D ∧
      IntegrableOn (fun z => free s x z t * f z) D ∧
      0 ≤ (∫ z in D, k x z t * f z) ∧
      (∫ z in D, k x z t * f z) ≤ ∫ z in D, free s x z t * f z := by
    obtain ⟨u, v, ru, rv, hu, hv, hinit, hout, hint, hvint⟩ := hex f hf
    have hupos : 0 ≤ u x t :=
      cmpD (fun _ _ => 0) u mo350269_zero_regular ru mo350269_zero_heat hu
        (fun z => (hinit z).1.symm ▸ hf.2.1 z)
        (fun z hz a ha => (hout z hz a ha).ge) x hx t ht
    have hvpos (z : E n) (a : ℝ) (ha : 0 < a) : 0 ≤ v z a :=
      cmpU (fun _ _ => 0) v mo350269_zero_regular rv mo350269_zero_heat hv
        (fun w => (hinit w).2.symm ▸ hf.2.1 w)
        (fun w hw => (hw (mem_univ w)).elim) z (mem_univ z) a ha
    have huv : u x t ≤ v x t :=
      cmpD u v ru rv hu (fun z _ => hv z (mem_univ z))
        (fun z => ((hinit z).1.trans (hinit z).2.symm).le)
        (fun z hz a ha => (hout z hz a ha).trans_le (hvpos z a ha)) x hx t ht
    obtain ⟨ik, iFree, huEq⟩ := hint x hx t ht
    exact ⟨ik, iFree, huEq ▸ hupos, huEq ▸ hvint x hx t ht ▸ huv⟩
  constructor
  · apply mo350269_localize hD (g := fun _ => 0) continuousOn_const hkc _ hy
    intro f hf
    obtain ⟨ik, _, hpos, _⟩ := hb f hf
    simpa using And.intro ik hpos
  · apply mo350269_localize hD hkc hfreec _ hy
    intro f hf
    obtain ⟨ik, iFree, _, hle⟩ := hb f hf
    exact ⟨ik, iFree, hle⟩
