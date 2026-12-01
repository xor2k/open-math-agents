import OMAStatements.S_mo_506700

open Set Metric Filter
open scoped Topology

namespace OMA.S_mo_506700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lax–Milgram and the Riesz representation identify a coercive form with
an isomorphism onto the continuous dual. -/
private theorem coercive_isInvertible [CompleteSpace H]
    {B : H →L[ℝ] H →L[ℝ] ℝ} {c : ℝ}
    (hc : 0 < c) (hB : ∀ v, c * ‖v‖ ^ 2 ≤ B v v) : B.IsInvertible := by
  have hcoercive : IsCoercive B := ⟨c, hc, fun v => by simpa [pow_two, mul_assoc] using hB v⟩
  let e : H ≃L[ℝ] (H →L[ℝ] ℝ) :=
    hcoercive.continuousLinearEquivOfBilin.trans
      (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  have he : (e : H →L[ℝ] H →L[ℝ] ℝ) = B := by
    ext v w
    change InnerProductSpace.toDual ℝ H (hcoercive.continuousLinearEquivOfBilin v) w = B v w
    rw [InnerProductSpace.toDual_apply_apply]
    exact hcoercive.continuousLinearEquivOfBilin_apply v w
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

private theorem diag_pos_of_norm_sub_lt {A B : H →L[ℝ] H →L[ℝ] ℝ} {c : ℝ}
    (hA : ∀ v, c * ‖v‖ ^ 2 ≤ A v v) (hBA : ‖B - A‖ < c)
    {v : H} (hv : v ≠ 0) : 0 < B v v := by
  have hnorm : ‖(B - A) v v‖ ≤ ‖B - A‖ * ‖v‖ ^ 2 := calc
    ‖(B - A) v v‖ ≤ ‖(B - A) v‖ * ‖v‖ := ((B - A) v).le_opNorm v
    _ ≤ (‖B - A‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((B - A).le_opNorm v) (norm_nonneg v)
    _ = ‖B - A‖ * ‖v‖ ^ 2 := by rw [pow_two, mul_assoc]
  have hlt := mul_lt_mul_of_pos_right hBA (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have habs : |B v v - A v v| ≤ ‖B - A‖ * ‖v‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sub_apply] using hnorm
  linarith [hA v, (abs_le.mp habs).1]

/-- The line-segment argument adapted from `localMinOn_of_hessian_lower_bound`
in `Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.H1.lean`
gives strict comparison when the Hessian is positive along the segment. -/
private theorem lt_of_critical_of_pos_hessian {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    {s : Set H} (hs : Convex ℝ s) {a b : H} (ha : a ∈ s) (hb : b ∈ s) (hne : b ≠ a)
    (hzero : fderiv ℝ f a = 0)
    (hpos : ∀ z ∈ s, ∀ v : H, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z v v) :
    f a < f b := by
  let L := AffineMap.lineMap (k := ℝ) a b
  let g (t : ℝ) := fderiv ℝ f (L t) (b - a)
  have h₁ (t : ℝ) : HasDerivAt (f ∘ L) (g t) t :=
    (hf.differentiable (by norm_num) (L t)).hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hG : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h₂ (t : ℝ) : HasDerivAt g (fderiv ℝ (fderiv ℝ f) (L t) (b - a) (b - a)) t := by
    have hd := (hG.differentiable one_ne_zero (L t)).hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
    simpa [g] using hd.clm_apply (hasDerivAt_const t (b - a))
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope (f ∘ L) g zero_lt_one
    (fun t _ => (h₁ t).continuousAt.continuousWithinAt) (fun t _ => h₁ t)
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope g
    (fun u => fderiv ℝ (fderiv ℝ f) (L u) (b - a) (b - a)) ht.1
    (fun u _ => (h₂ u).continuousAt.continuousWithinAt) (fun u _ => h₂ u)
  have hu_mem : L u ∈ s :=
    hs.lineMap_mem ha hb ⟨hu.1.le, (hu.2.trans ht.2).le⟩
  have hsecond := hpos (L u) hu_mem (b - a) (sub_ne_zero.mpr hne)
  have hg₀ : g 0 = 0 := by simp [g, L, hzero]
  rw [hu', hg₀, sub_zero, sub_zero] at hsecond
  have hfirst := (div_pos_iff_of_pos_right ht.1).mp hsecond
  have hdiff : g t = f b - f a := by simpa [L, Function.comp_def] using ht'
  linarith

end OMA.S_mo_506700

open OMA.S_mo_506700 in
theorem OMA.solution : type_of% @OMA.S_mo_506700.main := by
  intro H _ _ _ E x₀ hE hmin
  rintro ⟨c, hc, hcoer⟩
  let i := ContinuousLinearMap.inr ℝ ℝ H
  let F (p : ℝ × H) := E p.1 p.2
  let G (p : ℝ × H) := (fderiv ℝ F p).comp i
  let K (p : ℝ × H) := (fderiv ℝ G p).comp i
  have hi (ε : ℝ) (z : H) : HasFDerivAt (fun w : H => (ε, w)) i z :=
    (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)
  have hG : ContDiff ℝ 1 G :=
    ((ContinuousLinearMap.compL ℝ H (ℝ × H) ℝ).flip i).contDiff.comp
      (hE.fderiv_right (by norm_num))
  have hK : Continuous K :=
    ((ContinuousLinearMap.compL ℝ H (ℝ × H) (H →L[ℝ] ℝ)).flip i).continuous.comp
      (hG.fderiv_right (m := 0) (by norm_num)).continuous
  have hpartial (ε : ℝ) (z : H) : fderiv ℝ (E ε) z = G (ε, z) :=
    ((hE.differentiable (by norm_num) (ε, z)).hasFDerivAt.comp z (hi ε z)).fderiv
  have hK_eq (ε : ℝ) (z : H) : K (ε, z) = fderiv ℝ (fderiv ℝ (E ε)) z := by
    have hd := ((hG.differentiable one_ne_zero (ε, z)).hasFDerivAt.comp z (hi ε z)).fderiv
    change fderiv ℝ (fun w : H => G (ε, w)) z = K (ε, z) at hd
    simpa only [← hpartial] using hd.symm
  have hEslice (ε : ℝ) : ContDiff ℝ 2 (E ε) :=
    hE.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ 2 (fun z : H => (ε, z)))
  have hbase : G (0, x₀) = 0 := (hpartial 0 x₀).symm.trans hmin.fderiv_eq_zero
  have hB : ∀ v, c * ‖v‖ ^ 2 ≤ K (0, x₀) v v := by
    simpa only [hK_eq] using hcoer
  have hinv : (K (0, x₀)).IsInvertible := coercive_isInvertible hc hB
  have hG₀ : ContDiffAt ℝ 1 G (0, x₀) := hG.contDiffAt
  let x := hG₀.implicitFunction one_ne_zero hinv
  have hx₀ : x 0 = x₀ := hG₀.implicitFunction_apply_self one_ne_zero hinv
  have hxsmooth : ContDiffAt ℝ 1 x 0 := hG₀.contDiffAt_implicitFunction one_ne_zero hinv
  have hcrit : ∀ᶠ ε in 𝓝 (0 : ℝ), G (ε, x ε) = 0 := by
    simpa only [hbase] using hG₀.eventually_apply_implicitFunction one_ne_zero hinv
  obtain ⟨r, hr, hball⟩ :=
    (Metric.continuousAt_iff (f := K) (a := ((0 : ℝ), x₀))).mp hK.continuousAt c hc
  have hxball : ∀ᶠ ε in 𝓝 (0 : ℝ), x ε ∈ ball x₀ r :=
    hxsmooth.continuousAt (by rw [hx₀]; exact ball_mem_nhds _ hr)
  have hlocal : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ε ∈ ball 0 r ∧ G (ε, x ε) = 0 ∧ ContDiffAt ℝ 1 x ε ∧ x ε ∈ ball x₀ r := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr, hcrit, hxsmooth.eventually (by simp), hxball]
      with ε hε hzero hs hx
    exact ⟨hε, hzero, hs, hx⟩
  obtain ⟨δ, hδ, hδlocal⟩ := Metric.mem_nhds_iff.mp hlocal
  rw [Real.ball_zero_eq_Ioo] at hδlocal
  refine ⟨δ, r, x, hδ, hr, hx₀, ?_, ?_⟩
  · exact fun ε hε => (hδlocal hε).2.2.1.contDiffWithinAt
  · intro ε hε
    obtain ⟨hεr, hzero, _, hxε⟩ := hδlocal hε
    refine ⟨hxε, fun y hy hyne => ?_⟩
    apply lt_of_critical_of_pos_hessian (hEslice ε) (convex_ball _ _) hxε hy hyne
    · exact (hpartial _ _).trans hzero
    · intro z hz v hv
      have hp : (ε, z) ∈ ball ((0 : ℝ), x₀) r := by
        rw [← ball_prod_same]
        exact ⟨hεr, hz⟩
      rw [← hK_eq]
      apply diag_pos_of_norm_sub_lt hB _ hv
      calc
        ‖K (ε, z) - K (0, x₀)‖ = dist (K (ε, z)) (K (0, x₀)) :=
          (dist_eq_norm (K (ε, z)) (K (0, x₀))).symm
        _ < c := hball hp
