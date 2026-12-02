import OMAStatements.S_mo_405919
import Mathlib

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace OMA.S_mo_405919

private theorem isOpen_square (r : ℝ) : IsOpen (square r) :=
  isOpen_Ioo.prod isOpen_Ioo

private theorem zero_axis {r : ℝ} (hr : 0 < r) : 0 ∈ axisInterval r :=
  ⟨neg_lt_zero.mpr hr, hr⟩

private theorem square_mono {r s : ℝ} (h : r ≤ s) : square r ⊆ square s :=
  prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) (Ioo_subset_Ioo (neg_le_neg h) h)

private theorem eqOn_dy {r : ℝ} {f g : Point → ℝ} (hfg : EqOn f g (square r)) :
    EqOn (dy f) (dy g) (square r) := by
  intro z hz
  exact Filter.EventuallyEq.deriv_eq <| Filter.Eventually.mono
    (isOpen_Ioo.mem_nhds hz.2) (fun t ht => hfg (show (z.1, t) ∈ square r from ⟨hz.1, ht⟩))

private theorem eqOn_dx {r : ℝ} {f g : Point → ℝ} (hfg : EqOn f g (square r)) :
    EqOn (dx f) (dx g) (square r) := by
  intro z hz
  exact Filter.EventuallyEq.deriv_eq <| Filter.Eventually.mono
    (isOpen_Ioo.mem_nhds hz.1) (fun t ht => hfg (show (t, z.2) ∈ square r from ⟨ht, hz.2⟩))

section

universe d u

variable {D : Type d} {E F : Type u} [TopologicalSpace D] [CompactSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def postcomp (f : E → F) (hf : Continuous f) (u : C(D, E)) : C(D, F) :=
  ⟨fun d => f (u d), hf.comp u.continuous⟩

private noncomputable def applyFamily : C(D, E →L[ℝ] F) →L[ℝ] C(D, E) →L[ℝ] C(D, F) := by
  let L : C(D, E →L[ℝ] F) →ₗ[ℝ] C(D, E) →ₗ[ℝ] C(D, F) :=
    { toFun := fun A =>
        { toFun := fun u => ⟨fun d => A d (u d), A.continuous.clm_apply u.continuous⟩
          map_add' := fun u v => by ext d; exact (A d).map_add (u d) (v d)
          map_smul' := fun c u => by ext d; exact (A d).map_smul c (u d) }
      map_add' := fun A B => by ext u d; rfl
      map_smul' := fun c A => by ext u d; rfl }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(D, E →L[ℝ] F)) (F := C(D, E)) (G := C(D, F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 fun A u => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun d => ?_
  change ‖A d (u d)‖ ≤ ‖A‖ * ‖u‖
  exact ((A d).le_opNorm (u d)).trans <|
    mul_le_mul (A.norm_coe_le_norm d) (u.norm_coe_le_norm d)
      (norm_nonneg (u d)) (norm_nonneg A)

/-- The mean-value bound is uniform on the compact range of the arguments. -/
private theorem hasFDerivAt_postcomp {f : E → F} (hf : ContDiff ℝ 1 f) (u : C(D, E)) :
    HasFDerivAt (postcomp f hf.continuous)
      (applyFamily (postcomp (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let R := ‖u‖ + 1
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous
      (hf.continuous_fderiv one_ne_zero).continuousOn) ε hε
  refine Metric.eventually_nhds_iff_ball.mpr ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
  intro v hv
  have huv : ‖v - u‖ < min 1 δ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun d => ?_
  change ‖f (v d) - f (u d) - fderiv ℝ f (u d) (v d - u d)‖ ≤ ε * ‖v - u‖
  have hduv : ‖v d - u d‖ ≤ ‖v - u‖ := (v - u).norm_coe_le_norm d
  let s := Metric.closedBall (u d) ‖v - u‖
  have hs : Convex ℝ s := convex_closedBall _ _
  have hu : u d ∈ s := Metric.mem_closedBall_self (norm_nonneg _)
  have hv' : v d ∈ s := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hduv
  refine (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => ((hf.differentiable one_ne_zero z).hasFDerivAt).hasFDerivWithinAt)
    ?_ hs hu hv').trans (mul_le_mul_of_nonneg_left hduv hε.le)
  intro z hz
  have hz' : ‖z - u d‖ ≤ ‖v - u‖ := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hz
  have huR : u d ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (u.norm_coe_le_norm d).trans (by dsimp [R]; linarith)
  have hzR : z ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖z‖ = ‖(z - u d) + u d‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - u d‖ + ‖u d‖ := norm_add_le _ _
      _ ≤ R := by
        dsimp [R]
        linarith [u.norm_coe_le_norm d, (lt_min_iff.mp huv).1]
  have hdist : dist z (u d) < δ := by
    rw [dist_eq_norm]
    exact hz'.trans_lt (lt_min_iff.mp huv).2
  exact le_of_lt (by simpa [dist_eq_norm] using hcont z hzR (u d) huR hdist)

private theorem contDiff_postcomp {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (postcomp (D := D) f hf.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun u =>
      (hasFDerivAt_postcomp (hf.of_le (by simp)) u).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have H : ContDiff ℝ (n : ℕ∞ω)
        (applyFamily (D := D) (E := E) (F := F) :
          C(D, E →L[ℝ] F) → (C(D, E) →L[ℝ] C(D, F))) :=
      ContinuousLinearMap.contDiff _
    exact ⟨fun u => applyFamily (postcomp (fderiv ℝ f) hfd.continuous u),
      H.comp (ih hfd), fun u => hasFDerivAt_postcomp (hf.of_le (by simp)) u⟩

end

private theorem smooth_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {s : Set E} (hs : IsOpen s) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds h0)
  let χ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupport : tsupport χ ⊆ s :=
    χ.tsupport_eq ▸ (Metric.closedBall_subset_ball (by dsimp [χ]; linarith)).trans hsub
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · by_cases hx : x ∈ s
    · exact (χ.contDiff.contDiffAt).mul (hf.contDiffAt (hs.mem_nhds hx))
    · have hnot : x ∈ (tsupport χ)ᶜ := fun h => hx (hsupport h)
      have hh := (isClosed_tsupport χ).isOpen_compl.mem_nhds hnot
      refine (show ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) x from
        contDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [hh] with y hy
      have hy' : y ∉ Function.support χ := fun h => hy (subset_closure h)
      rw [Function.notMem_support.mp hy', zero_mul]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x = 1 at hx
    rw [hx, one_mul]

/-- A smooth implicit section with the identity as its derivative in the second variable
at the base point. Local uniqueness identifies the smooth sections at nearby points. -/
private theorem smooth_implicit_section {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : E × V → V} (hF : ContDiff ℝ ∞ F) (u₀ : V)
    (h0 : ∀ u : V, F (0, u) = u - u₀) :
    ∃ ψ : E → V, ψ 0 = u₀ ∧ (∀ᶠ z in 𝓝 0, F (z, ψ z) = 0) ∧
      (∀ᶠ v in 𝓝 ((0 : E), u₀), F v = 0 ↔ ψ v.1 = v.2) ∧
      ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ ψ z := by
  let L : (E × V) → V →L[ℝ] V :=
    fun v => fderiv ℝ F v ∘L ContinuousLinearMap.inr ℝ E V
  have hL : Continuous L := by
    exact isBoundedBilinearMap_comp.continuous_left.comp (hF.continuous_fderiv (by simp))
  have hL0 : L (0, u₀) = ContinuousLinearMap.id ℝ V := by
    have H := ((hF.differentiable (by simp) (0, u₀)).hasFDerivAt).comp u₀
      (ContinuousLinearMap.inr ℝ E V).hasFDerivAt
    have he : F ∘ Prod.mk 0 = fun u => u - u₀ := funext h0
    rw [he] at H
    exact H.unique ((hasFDerivAt_id u₀).sub_const u₀)
  have hinv : (L (0, u₀)).IsInvertible := by
    rw [hL0]
    exact ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  have horigin : F (0, u₀) = 0 := by rw [h0, sub_self]
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let hf₀ : ContDiffAt ℝ ∞ F (0, u₀) := hF.contDiffAt
  let ψ := hf₀.implicitFunction hn hinv
  have hψ0 : ψ 0 = u₀ := hf₀.implicitFunction_apply_self hn hinv
  have hψ : ContDiffAt ℝ ∞ ψ 0 := hf₀.contDiffAt_implicitFunction hn hinv
  have heq : ∀ᶠ z in 𝓝 0, F (z, ψ z) = 0 := by
    simpa only [horigin] using hf₀.eventually_apply_implicitFunction hn hinv
  have huniq : ∀ᶠ v in 𝓝 ((0 : E), u₀), F v = 0 ↔ ψ v.1 = v.2 := by
    simpa only [horigin] using hf₀.eventually_apply_eq_iff_implicitFunction hn hinv
  have hinvs : ∀ᶠ v in 𝓝 ((0 : E), u₀), (L v).IsInvertible :=
    hL.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  have hmap : Tendsto (fun z => (z, ψ z)) (𝓝 0) (𝓝 ((0 : E), u₀)) := by
    have H : ContinuousAt (fun z : E => (z, ψ z)) 0 :=
      continuousAt_id.prodMk hψ.continuousAt
    exact hψ0 ▸ H
  refine ⟨ψ, hψ0, heq, huniq, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr heq, hmap.eventually hinvs,
    (hψ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp), heq]
    with z heqz hinvz hψz hFz
  let hnew : ContDiffAt ℝ ∞ F (z, ψ z) := hF.contDiffAt
  have he := hnew.contDiffAt_implicitFunction hn hinvz
  apply he.congr_of_eventuallyEq
  have hev := (continuousAt_id.prodMk hψz.continuousAt).eventually
    (hnew.eventually_apply_eq_iff_implicitFunction hn hinvz)
  filter_upwards [hev, heqz] with w hw hw'
  exact (hw.mp (hw'.trans hFz.symm)).symm

private abbrev Rect := unitInterval × unitInterval
private abbrev Func := C(Rect, ℝ)
private abbrev Fields := (Func × Func) × (Func × Func)

private noncomputable def clip (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one t

private theorem continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)

private def flipRect : C(Rect, Rect) := ⟨Prod.swap, continuous_swap⟩

private def shrinkRect (d : Rect) : C(Rect, Rect) :=
  ⟨fun e => (e.1 * d.1, e.2 * d.2), by
    refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
    · exact (continuous_subtype_val.comp continuous_fst).mul_const d.1.val
    · exact (continuous_subtype_val.comp continuous_snd).mul_const d.2.val⟩

private def scalePoint (z : Point) (d : Rect) : Point :=
  (z.1 * (d.1 : ℝ), z.2 * (d.2 : ℝ))

private theorem scalePoint_shrink (z : Point) (d e : Rect) :
    scalePoint z (shrinkRect d e) = scalePoint (scalePoint z d) e := by
  apply Prod.ext
  · change z.1 * ((e.1 : ℝ) * (d.1 : ℝ)) = z.1 * (d.1 : ℝ) * (e.1 : ℝ)
    ring
  · change z.2 * ((e.2 : ℝ) * (d.2 : ℝ)) = z.2 * (d.2 : ℝ) * (e.2 : ℝ)
    ring

private theorem scalePoint_one (z : Point) : scalePoint z (1, 1) = z := by
  simp [scalePoint]

private theorem norm_scalePoint_le (z : Point) (d : Rect) : ‖scalePoint z d‖ ≤ ‖z‖ := by
  have H (x : ℝ) (s : unitInterval) : ‖x * (s : ℝ)‖ ≤ ‖x‖ := by
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    exact mul_le_of_le_one_right (abs_nonneg _) s.2.2
  rw [Prod.norm_def]
  apply max_le
  · exact (H z.1 d.1).trans (norm_fst_le _)
  · exact (H z.2 d.2).trans (norm_snd_le _)

private noncomputable def scaleCM : Point →L[ℝ] C(Rect, Point) := by
  let L : Point →ₗ[ℝ] C(Rect, Point) :=
    { toFun := fun z => ⟨scalePoint z, by
        unfold scalePoint
        exact ((continuous_subtype_val.comp continuous_fst).const_mul z.1).prodMk
          ((continuous_subtype_val.comp continuous_snd).const_mul z.2)⟩
      map_add' := fun x y => by
        apply ContinuousMap.ext
        intro d
        apply Prod.ext <;> change (_ + _) * _ = _ * _ + _ * _ <;> ring
      map_smul' := fun c x => by
        apply ContinuousMap.ext
        intro d
        apply Prod.ext <;>
          change (c * _) * _ = (RingHom.id ℝ c) * (_ * _) <;>
          rw [RingHom.id_apply] <;> ring }
  exact L.mkContinuous 1 fun z => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 (norm_scalePoint_le z)

private noncomputable def vert (f : Func) (d : Rect) : ℝ :=
  ∫ u in (0 : ℝ)..(d.2 : ℝ), f (d.1, clip u)

private theorem continuous_vert (f : Func) : Continuous (vert f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (d : Rect) (u : ℝ) => f (d.1, clip u))
  · exact f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_clip.comp continuous_snd))
  · exact continuous_subtype_val.comp continuous_snd

private theorem continuous_vert_integrand (f : Func) (d : Rect) :
    Continuous (fun t => f (d.1, clip t)) :=
  f.continuous.comp (continuous_const.prodMk continuous_clip)

private noncomputable def intY : Func →L[ℝ] Func := by
  let L : Func →ₗ[ℝ] Func :=
    { toFun := fun f => ⟨vert f, continuous_vert f⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro d
        exact intervalIntegral.integral_add
          ((continuous_vert_integrand f d).intervalIntegrable _ _)
          ((continuous_vert_integrand g d).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        apply ContinuousMap.ext
        intro d
        exact intervalIntegral.integral_const_mul c _ }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun d => ?_
  change ‖vert f d‖ ≤ ‖f‖
  unfold vert
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t _ => f.norm_coe_le_norm (d.1, clip t))).trans ?_
  rw [sub_zero, abs_of_nonneg d.2.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) d.2.2.2

private noncomputable def intX : Func →L[ℝ] Func :=
  let T := ContinuousMap.compCLM ℝ ℝ flipRect
  T ∘L intY ∘L T

private theorem intY_apply (f : Func) (d : Rect) :
    intY f d = ∫ u in (0 : ℝ)..(d.2 : ℝ), f (d.1, clip u) := rfl

private theorem intX_apply (f : Func) (d : Rect) :
    intX f d = ∫ u in (0 : ℝ)..(d.1 : ℝ), f (clip u, d.2) := rfl

private theorem clip_coe (t : unitInterval) : clip (t : ℝ) = t := projIcc_val _ _

private theorem integral_contract (g : unitInterval → ℝ) (t a : unitInterval) :
    (a : ℝ) * (∫ u in (0 : ℝ)..(t : ℝ), g (clip u * a)) =
      ∫ u in (0 : ℝ)..((t * a : unitInterval) : ℝ), g (clip u) := by
  have he : (∫ u in (0 : ℝ)..(t : ℝ), g (clip u * a)) =
      (∫ u in (0 : ℝ)..(t : ℝ), g (clip (u * (a : ℝ)))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.2.1] at hu
    let u' : unitInterval := ⟨u, hu.1, hu.2.trans t.2.2⟩
    change g (clip (u' : ℝ) * a) = g (clip ((u' * a : unitInterval) : ℝ))
    rw [clip_coe, clip_coe]
  rw [he]
  simpa only [smul_eq_mul, zero_mul, Set.Icc.coe_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (fun u => g (clip u))
      (a := 0) (b := (t : ℝ)) (a : ℝ))

private theorem intY_shrink (f : Func) (d : Rect) :
    (d.2 : ℝ) • intY (f.comp (shrinkRect d)) = (intY f).comp (shrinkRect d) := by
  apply ContinuousMap.ext
  intro e
  change (d.2 : ℝ) * intY (f.comp (shrinkRect d)) e =
    intY f (shrinkRect d e)
  rw [intY_apply, intY_apply]
  exact integral_contract (fun v => f (e.1 * d.1, v)) e.2 d.2

private theorem intX_shrink (f : Func) (d : Rect) :
    (d.1 : ℝ) • intX (f.comp (shrinkRect d)) = (intX f).comp (shrinkRect d) := by
  apply ContinuousMap.ext
  intro e
  change (d.1 : ℝ) * intX (f.comp (shrinkRect d)) e =
    intX f (shrinkRect d e)
  rw [intX_apply, intX_apply]
  exact integral_contract (fun u => f (u, e.2 * d.2)) e.1 d.1

private theorem integral_from_unit (g : ℝ → ℝ) (y : ℝ) :
    y * (∫ u in (0 : ℝ)..1, g (y * (clip u : ℝ))) = ∫ u in (0 : ℝ)..y, g u := by
  have he : (∫ u in (0 : ℝ)..1, g (y * (clip u : ℝ))) =
      ∫ u in (0 : ℝ)..1, g (y * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change g (y * (projIcc 0 1 zero_le_one u : ℝ)) = g (y * u)
    rw [projIcc_of_mem zero_le_one hu]
  rw [he]
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left g (a := 0) (b := 1) y)


private noncomputable def profile (f : Point → ℝ) (hf : Continuous f) (z : Point) : Func :=
  postcomp f hf (scaleCM z)

private theorem profile_zero (f : Point → ℝ) (hf : Continuous f) :
    profile f hf 0 = ContinuousMap.const Rect (f 0) := by
  apply ContinuousMap.ext
  intro d
  change f (scalePoint 0 d) = f 0
  simp [scalePoint]
  rfl

private theorem profile_shrink (f : Point → ℝ) (hf : Continuous f) (z : Point) (d : Rect) :
    profile f hf (scalePoint z d) = (profile f hf z).comp (shrinkRect d) := by
  apply ContinuousMap.ext
  intro e
  change f (scalePoint (scalePoint z d) e) = f (scalePoint z (shrinkRect d e))
  rw [scalePoint_shrink]

private noncomputable def pullFields (d : Rect) (U : Fields) : Fields :=
  let T := shrinkRect d
  ((U.1.1.comp T, U.1.2.comp T), (U.2.1.comp T, U.2.2.comp T))

private noncomputable def initialFields (a₀ b₀ p₀ : ℝ) : Fields :=
  ((ContinuousMap.const Rect a₀, ContinuousMap.const Rect p₀),
    (ContinuousMap.const Rect b₀, 0))

private theorem norm_pullFields_sub_initial (d : Rect) (U : Fields) (a₀ b₀ p₀ : ℝ) :
    ‖pullFields d U - initialFields a₀ b₀ p₀‖ ≤ ‖U - initialFields a₀ b₀ p₀‖ := by
  have H (f : Func) (k : ℝ) :
      ‖f.comp (shrinkRect d) - ContinuousMap.const Rect k‖ ≤
        ‖f - ContinuousMap.const Rect k‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun e => ?_
    exact (f - ContinuousMap.const Rect k).norm_coe_le_norm (shrinkRect d e)
  simp only [pullFields, initialFields, Prod.sub_def, Prod.norm_mk]
  exact max_le_max (max_le_max (H _ _) (H _ _))
    (max_le_max (H _ _) (H _ 0))

private noncomputable def update (a b K : Point → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hK : Continuous K)
    (c : ℝ) (z : Point) (U : Fields) : Fields :=
  let G := profile K hK z * U.1.1 * U.2.1
  ((profile a ha z + z.2 • intY (U.1.2 * U.2.1),
      ContinuousMap.const Rect c + z.2 • intY G),
    (profile b hb z + z.1 • intX (U.2.2 * U.1.1), -(z.1 • intX G)))

private theorem update_zero (a b K : Point → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hK : Continuous K)
    (c : ℝ) (U : Fields) :
    update a b K ha hb hK c 0 U = initialFields (a 0) (b 0) c := by
  simp [update, profile_zero, initialFields]

private theorem update_shrink (a b K : Point → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hK : Continuous K)
    (c : ℝ) (z : Point) (d : Rect) (U : Fields) :
    update a b K ha hb hK c (scalePoint z d) (pullFields d U) =
      pullFields d (update a b K ha hb hK c z U) := by
  simp only [update, pullFields, profile_shrink, ContinuousMap.add_comp,
    ContinuousMap.smul_comp, ContinuousMap.const_comp, ContinuousMap.neg_comp,
    ← intY_shrink, ← intX_shrink, ContinuousMap.mul_comp, smul_smul]
  rfl

private theorem contDiff_update {a b K : Point → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hK : ContDiff ℝ ∞ K) (c : ℝ) :
    ContDiff ℝ ∞ (fun w : Point × Fields =>
      update a b K ha.continuous hb.continuous hK.continuous c w.1 w.2) := by
  have hp (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (profile f hf.continuous) :=
    (contDiff_postcomp hf).comp scaleCM.contDiff
  have hpa := hp a ha
  have hpb := hp b hb
  have hpK := hp K hK
  have hy : ContDiff ℝ ∞ (intY : Func → Func) := intY.contDiff
  have hx : ContDiff ℝ ∞ (intX : Func → Func) := intX.contDiff
  unfold update
  dsimp only
  fun_prop

private def evalFields (d : Rect) (U : Fields) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((U.1.1 d, U.1.2 d), (U.2.1 d, U.2.2 d))

private theorem contDiff_evalFields (d : Rect) : ContDiff ℝ ∞ (evalFields d) := by
  have hd : ContDiff ℝ ∞ (ContinuousMap.evalCLM ℝ (M := ℝ) d : Func → ℝ) :=
    (ContinuousMap.evalCLM ℝ (M := ℝ) d).contDiff
  change ContDiff ℝ ∞
    (fun U : Fields => ((ContinuousMap.evalCLM ℝ d U.1.1, ContinuousMap.evalCLM ℝ d U.1.2),
      (ContinuousMap.evalCLM ℝ d U.2.1, ContinuousMap.evalCLM ℝ d U.2.2)))
  fun_prop

private theorem evalFields_pull (d : Rect) (U : Fields) :
    evalFields (1, 1) (pullFields d U) = evalFields d U := by
  have h : shrinkRect d (1, 1) = d := by
    change ((1 * d.1, 1 * d.2) : Rect) = d
    simp
  change evalFields (shrinkRect d (1, 1)) U = evalFields d U
  rw [h]

private theorem square_eq_ball (h : ℝ) : square h = Metric.ball (0 : Point) h := by
  ext z
  change (z.1 ∈ Ioo (-h) h ∧ z.2 ∈ Ioo (-h) h) ↔ z ∈ Metric.ball (0 : Point) h
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    Real.norm_eq_abs, abs_lt, mem_Ioo]

private theorem endpointY (z : Point) (f : Func) (g : Point → ℝ)
    (hg : ∀ t : unitInterval, f (1, t) = g (z.1, z.2 * (t : ℝ))) :
    z.2 * intY f (1, 1) = ∫ y in (0 : ℝ)..z.2, g (z.1, y) := by
  simp only [intY_apply, Set.Icc.coe_one, hg]
  exact integral_from_unit (fun y => g (z.1, y)) z.2

private theorem endpointX (z : Point) (f : Func) (g : Point → ℝ)
    (hg : ∀ t : unitInterval, f (t, 1) = g (z.1 * (t : ℝ), z.2)) :
    z.1 * intX f (1, 1) = ∫ x in (0 : ℝ)..z.1, g (x, z.2) := by
  simp only [intX_apply, Set.Icc.coe_one, hg]
  exact integral_from_unit (fun x => g (x, z.2)) z.1

private theorem integral_deriv {h y : ℝ} (hh : 0 < h) (hy : y ∈ axisInterval h)
    {f : ℝ → ℝ} (hf : ContinuousOn f (axisInterval h)) :
    HasDerivAt (fun v => ∫ t in (0 : ℝ)..v, f t) (f y) y := by
  have hsub : uIcc 0 y ⊆ axisInterval h :=
    (ordConnected_Ioo (a := -h) (b := h)).uIcc_subset (zero_axis hh) hy
  exact intervalIntegral.integral_hasDerivAt_right (hf.mono hsub |>.intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioo y hy)
    ((hf y hy).continuousAt (isOpen_Ioo.mem_nhds hy))

/-- In the first-order system, the fields are ordered as `((α, p), (β, q))`.
Rescale each rectangle from the origin to `z` onto the unit square. At `z = 0` all
integral terms vanish, so the implicit function theorem supplies smooth families of
profiles. Restricting a profile to a smaller rectangle gives the profile for its corner. -/
private theorem exists_first_order (K : Point → ℝ) (a b : ℝ → ℝ) (c : ℝ)
    (hK : ContDiff ℝ ∞ K) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ∃ (h : ℝ) (α p β q : Point → ℝ), 0 < h ∧
      ContDiffOn ℝ ∞ α (square h) ∧ ContDiffOn ℝ ∞ β (square h) ∧
      (∀ x ∈ axisInterval h, α (x, 0) = a x) ∧
      (∀ y ∈ axisInterval h, β (0, y) = b y) ∧ p 0 = c ∧
      ∀ z ∈ square h, dy α z = p z * β z ∧ dy p z = K z * α z * β z ∧
        dx β z = q z * α z ∧ dx q z = -(K z * α z * β z) := by
  let A : Point → ℝ := fun z => a z.1
  let B : Point → ℝ := fun z => b z.2
  have hA : ContDiff ℝ ∞ A := ha.comp contDiff_fst
  have hB : ContDiff ℝ ∞ B := hb.comp contDiff_snd
  let T := update A B K hA.continuous hB.continuous hK.continuous c
  let U₀ := initialFields (a 0) (b 0) c
  let F : Point × Fields → Fields := fun w => w.2 - T w.1 w.2
  have hF : ContDiff ℝ ∞ F :=
    contDiff_snd.sub (contDiff_update hA hB hK c)
  obtain ⟨ψ, hψ₀, hψeq, hψuniq, hψsmooth⟩ :=
    smooth_implicit_section hF U₀ (by
      intro U
      change U - T 0 U = U - U₀
      exact congrArg (fun V => U - V) (update_zero A B K _ _ _ c U))
  have heq : ∀ᶠ z in 𝓝 (0 : Point), ψ z = T z (ψ z) :=
    hψeq.mono fun z hz => sub_eq_zero.mp hz
  obtain ⟨δ, hδ, hUniq⟩ := Metric.eventually_nhds_iff_ball.mp hψuniq
  have hψcont : ContinuousAt ψ (0 : Point) := hψsmooth.self_of_nhds.continuousAt
  have hnear : ∀ᶠ z in 𝓝 (0 : Point), ‖ψ z - U₀‖ < δ := by
    have H := hψcont.eventually (Metric.ball_mem_nhds (ψ 0) hδ)
    simpa [Metric.mem_ball, dist_eq_norm, hψ₀] using H
  obtain ⟨h, hh, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (heq.and (hψsmooth.and (hnear.and (Metric.ball_mem_nhds (0 : Point) hδ))))
  have hdata (z : Point) (hz : z ∈ square h) :
      ψ z = T z (ψ z) ∧ ContDiffAt ℝ ∞ ψ z ∧ ‖ψ z - U₀‖ < δ ∧
      z ∈ Metric.ball (0 : Point) δ := hball z (square_eq_ball h ▸ hz)
  have hrescale (z : Point) (hz : z ∈ square h) (d : Rect) :
      ψ (scalePoint z d) = pullFields d (ψ z) := by
    have H := hdata z hz
    have hnz : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using H.2.2.2
    have hd :
        (scalePoint z d, pullFields d (ψ z)) ∈ Metric.ball ((0 : Point), U₀) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max ‖scalePoint z d - 0‖ ‖pullFields d (ψ z) - U₀‖ < δ
      rw [sub_zero, max_lt_iff]
      exact ⟨(norm_scalePoint_le z d).trans_lt hnz,
        (norm_pullFields_sub_initial d (ψ z) (a 0) (b 0) c).trans_lt H.2.2.1⟩
    apply (hUniq _ hd).mp
    change pullFields d (ψ z) - T (scalePoint z d) (pullFields d (ψ z)) = 0
    have e : T (scalePoint z d) (pullFields d (ψ z)) = pullFields d (T z (ψ z)) :=
      update_shrink A B K _ _ _ c z d (ψ z)
    rw [e, ← H.1, sub_self]
  let u := fun z => evalFields (1, 1) (ψ z)
  let α : Point → ℝ := fun z => (u z).1.1
  let p : Point → ℝ := fun z => (u z).1.2
  let β : Point → ℝ := fun z => (u z).2.1
  let q : Point → ℝ := fun z => (u z).2.2
  have hu (z : Point) (hz : z ∈ square h) : ContDiffAt ℝ ∞ u z :=
    (contDiff_evalFields (1, 1)).contDiffAt.comp z (hdata z hz).2.1
  have huval (z : Point) (hz : z ∈ square h) (d : Rect) :
      u (scalePoint z d) = evalFields d (ψ z) := by
    change evalFields (1, 1) (ψ (scalePoint z d)) = _
    rw [hrescale z hz d, evalFields_pull]
  have hα : ContDiffOn ℝ ∞ α (square h) :=
    fun z hz => (hu z hz).fst.fst.contDiffWithinAt
  have hp : ContDiffOn ℝ ∞ p (square h) :=
    fun z hz => (hu z hz).fst.snd.contDiffWithinAt
  have hβ : ContDiffOn ℝ ∞ β (square h) :=
    fun z hz => (hu z hz).snd.fst.contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ q (square h) :=
    fun z hz => (hu z hz).snd.snd.contDiffWithinAt
  let g : Point → ℝ := fun z => K z * α z * β z
  let fα : Point → ℝ := fun z => p z * β z
  let fβ : Point → ℝ := fun z => q z * α z
  have hg : ContinuousOn g (square h) :=
    (hK.continuous.continuousOn.mul hα.continuousOn).mul hβ.continuousOn
  have hfα : ContinuousOn fα (square h) := hp.continuousOn.mul hβ.continuousOn
  have hfβ : ContinuousOn fβ (square h) := hq.continuousOn.mul hα.continuousOn
  have hG (z : Point) (hz : z ∈ square h) (d : Rect) :
      (profile K hK.continuous z * (ψ z).1.1 * (ψ z).2.1) d = g (scalePoint z d) := by
    have H := huval z hz d
    change K (scalePoint z d) * (ψ z).1.1 d * (ψ z).2.1 d =
      K (scalePoint z d) * (u (scalePoint z d)).1.1 * (u (scalePoint z d)).2.1
    rw [H]
    rfl
  have hAlpha (z : Point) (hz : z ∈ square h) :
      α z = a z.1 + ∫ y in (0 : ℝ)..z.2, fα (z.1, y) := by
    have H := congrArg (fun U : Fields => U.1.1 (1, 1)) (hdata z hz).1
    change α z = A (scalePoint z (1, 1)) +
      z.2 * intY ((ψ z).1.2 * (ψ z).2.1) (1, 1) at H
    rw [scalePoint_one] at H
    refine H.trans (congrArg (fun t => a z.1 + t) (endpointY z _ _ fun t => ?_))
    have ht := huval z hz (1, t)
    have hscale : scalePoint z (1, t) = (z.1, z.2 * (t : ℝ)) := by simp [scalePoint]
    rw [← hscale]
    change (ψ z).1.2 (1, t) * (ψ z).2.1 (1, t) =
      (u (scalePoint z (1, t))).1.2 * (u (scalePoint z (1, t))).2.1
    rw [ht]
    rfl
  have hP (z : Point) (hz : z ∈ square h) :
      p z = c + ∫ y in (0 : ℝ)..z.2, g (z.1, y) := by
    have H := congrArg (fun U : Fields => U.1.2 (1, 1)) (hdata z hz).1
    change p z = c + z.2 * intY
      (profile K hK.continuous z * (ψ z).1.1 * (ψ z).2.1) (1, 1) at H
    refine H.trans (congrArg (fun t => c + t) (endpointY z _ _ fun t => ?_))
    simpa [scalePoint] using hG z hz (1, t)
  have hBeta (z : Point) (hz : z ∈ square h) :
      β z = b z.2 + ∫ x in (0 : ℝ)..z.1, fβ (x, z.2) := by
    have H := congrArg (fun U : Fields => U.2.1 (1, 1)) (hdata z hz).1
    change β z = B (scalePoint z (1, 1)) +
      z.1 * intX ((ψ z).2.2 * (ψ z).1.1) (1, 1) at H
    rw [scalePoint_one] at H
    refine H.trans (congrArg (fun t => b z.2 + t) (endpointX z _ _ fun t => ?_))
    have ht := huval z hz (t, 1)
    have hscale : scalePoint z (t, 1) = (z.1 * (t : ℝ), z.2) := by simp [scalePoint]
    rw [← hscale]
    change (ψ z).2.2 (t, 1) * (ψ z).1.1 (t, 1) =
      (u (scalePoint z (t, 1))).2.2 * (u (scalePoint z (t, 1))).1.1
    rw [ht]
    rfl
  have hQ (z : Point) (hz : z ∈ square h) :
      q z = -(∫ x in (0 : ℝ)..z.1, g (x, z.2)) := by
    have H := congrArg (fun U : Fields => U.2.2 (1, 1)) (hdata z hz).1
    change q z = -(z.1 * intX
      (profile K hK.continuous z * (ψ z).1.1 * (ψ z).2.1) (1, 1)) at H
    refine H.trans (congrArg Neg.neg (endpointX z _ _ fun t => ?_))
    simpa [scalePoint] using hG z hz (t, 1)
  refine ⟨h, α, p, β, q, hh, hα, hβ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa using hAlpha (x, 0) ⟨hx, zero_axis hh⟩
  · intro y hy
    simpa using hBeta (0, y) ⟨zero_axis hh, hy⟩
  · simpa using hP 0 ⟨zero_axis hh, zero_axis hh⟩
  · intro z hz
    have hcY {f : Point → ℝ} (hf : ContinuousOn f (square h)) :
        ContinuousOn (fun y => f (z.1, y)) (axisInterval h) :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hy => ⟨hz.1, hy⟩)
    have hcX {f : Point → ℝ} (hf : ContinuousOn f (square h)) :
        ContinuousOn (fun x => f (x, z.2)) (axisInterval h) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, hz.2⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (((integral_deriv hh hz.2 (hcY hfα)).const_add (a z.1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz.2) fun y hy =>
          hAlpha (z.1, y) ⟨hz.1, hy⟩)).deriv
    · exact (((integral_deriv hh hz.2 (hcY hg)).const_add c).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz.2) fun y hy =>
          hP (z.1, y) ⟨hz.1, hy⟩)).deriv
    · exact (((integral_deriv hh hz.1 (hcX hfβ)).const_add (b z.2)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz.1) fun x hx =>
          hBeta (x, z.2) ⟨hx, hz.2⟩)).deriv
    · exact (((integral_deriv hh hz.1 (hcX hg)).neg).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz.1) fun x hx =>
          hQ (x, z.2) ⟨hx, hz.2⟩)).deriv

/-- The free trace of `p = α_y / β` on the horizontal axis is the constant `c`. -/
private theorem single_solution (K : Point → ℝ) (a b : ℝ → ℝ) (r c : ℝ)
    (hr : 0 < r) (hK : ContDiffOn ℝ ∞ K (square r))
    (ha : ContDiffOn ℝ ∞ a (axisInterval r)) (hb : ContDiffOn ℝ ∞ b (axisInterval r))
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) :
    ∃ (h : ℝ) (α β : Point → ℝ), 0 < h ∧ h ≤ r ∧
      HasSmoothGoursatSolution K a b h α β ∧ dy α (0, 0) = c * b 0 := by
  obtain ⟨K', hK', eK⟩ :=
    smooth_extension (isOpen_square r) hK
      (show (0 : Point) ∈ square r from ⟨zero_axis hr, zero_axis hr⟩)
  obtain ⟨a', ha', ea⟩ := smooth_extension isOpen_Ioo ha (zero_axis hr)
  obtain ⟨b', hb', eb⟩ := smooth_extension isOpen_Ioo hb (zero_axis hr)
  obtain ⟨d, α, p, β, q, hd, hα, hβ, htra, htrb, hp, hsys⟩ :=
    exists_first_order K' a' b' c hK' ha' hb'
  have hzero : (0 : Point) ∈ square d := ⟨zero_axis hd, zero_axis hd⟩
  have ha0 : α (0, 0) = a 0 := (htra 0 (zero_axis hd)).trans ea.eq_of_nhds
  have hb0 : β (0, 0) = b 0 := (htrb 0 (zero_axis hd)).trans eb.eq_of_nhds
  have hnh := (isOpen_square d).mem_nhds hzero
  have hαpos : ∀ᶠ z in 𝓝 (0 : Point), 0 < α z :=
    ((hα.continuousOn 0 hzero).continuousAt hnh).eventually (lt_mem_nhds (ha0 ▸ ha₀))
  have hβpos : ∀ᶠ z in 𝓝 (0 : Point), 0 < β z :=
    ((hβ.continuousOn 0 hzero).continuousAt hnh).eventually (lt_mem_nhds (hb0 ▸ hb₀))
  have hfst : Tendsto (Prod.fst : Point → ℝ) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt (x := (0 : Point))
  have hsnd : Tendsto (Prod.snd : Point → ℝ) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt (x := (0 : Point))
  have hEa : ∀ᶠ z in 𝓝 (0 : Point), a' z.1 = a z.1 := hfst.eventually ea
  have hEb : ∀ᶠ z in 𝓝 (0 : Point), b' z.2 = b z.2 := hsnd.eventually eb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eK.and (hEa.and (hEb.and (hαpos.and hβpos))))
  let h := min ε (min d r)
  have hh : 0 < h := lt_min hε (lt_min hd hr)
  have hle_d : h ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hle_r : h ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hle_ε : h ≤ ε := min_le_left _ _
  have sub : square h ⊆ square d := square_mono hle_d
  have hdata (z : Point) (hz : z ∈ square h) :
      K' z = K z ∧ a' z.1 = a z.1 ∧ b' z.2 = b z.2 ∧ 0 < α z ∧ 0 < β z := by
    apply hball z
    rw [← square_eq_ball]
    exact square_mono hle_ε hz
  have hEqp : EqOn (fun z => dy α z / β z) p (square h) := by
    intro z hz
    change dy α z / β z = p z
    rw [(hsys z (sub hz)).1]
    exact mul_div_cancel_right₀ _ (hdata z hz).2.2.2.2.ne'
  have hEqq : EqOn (fun z => dx β z / α z) q (square h) := by
    intro z hz
    change dx β z / α z = q z
    rw [(hsys z (sub hz)).2.2.1]
    exact mul_div_cancel_right₀ _ (hdata z hz).2.2.2.1.ne'
  refine ⟨h, α, β, hh, hle_r, ⟨?_, hα.mono sub, hβ.mono sub, ?_, ?_⟩, ?_⟩
  · have htwo : (2 : ℕ∞ω) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
    refine ⟨(hα.mono sub).of_le htwo, (hβ.mono sub).of_le htwo, ?_⟩
    intro z hz
    have H := hdata z hz
    have E := hsys z (sub hz)
    exact ⟨H.2.2.2.1, H.2.2.2.2,
      (eqOn_dy hEqp hz).trans (H.1 ▸ E.2.1),
      (eqOn_dx hEqq hz).trans (H.1 ▸ E.2.2.2)⟩
  · intro x hx
    have hz : (x, 0) ∈ square h := ⟨hx, zero_axis hh⟩
    exact (htra x (sub hz).1).trans (hdata (x, 0) hz).2.1
  · intro y hy
    have hz : (0, y) ∈ square h := ⟨zero_axis hh, hy⟩
    exact (htrb y (sub hz).2).trans (hdata (0, y) hz).2.2.1
  · exact (hsys 0 hzero).1.trans (congrArg₂ (· * ·) hp hb0)

private theorem restrict_solution {K α β : Point → ℝ} {a b : ℝ → ℝ} {h H : ℝ}
    (hle : h ≤ H) (hs : HasSmoothGoursatSolution K a b H α β) :
    HasSmoothGoursatSolution K a b h α β := by
  have sub := square_mono hle
  have sub' : axisInterval h ⊆ axisInterval H := Ioo_subset_Ioo (neg_le_neg hle) hle
  exact ⟨⟨hs.1.1.mono sub, hs.1.2.1.mono sub, fun z hz => hs.1.2.2 z (sub hz)⟩,
    hs.2.1.mono sub, hs.2.2.1.mono sub, fun x hx => hs.2.2.2.1 x (sub' hx),
    fun y hy => hs.2.2.2.2 y (sub' hy)⟩

private theorem distinct_solutions (K : Point → ℝ) (a b : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r) (hK : ContDiffOn ℝ ∞ K (square r))
    (ha : ContDiffOn ℝ ∞ a (axisInterval r)) (hb : ContDiffOn ℝ ∞ b (axisInterval r))
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) :
    ∃ (h : ℝ) (α₁ β₁ α₂ β₂ : Point → ℝ), 0 < h ∧ h ≤ r ∧
      HasSmoothGoursatSolution K a b h α₁ β₁ ∧
      HasSmoothGoursatSolution K a b h α₂ β₂ ∧
      ¬ ∃ t : ℝ, 0 < t ∧ t ≤ h ∧
        EqOn α₁ α₂ (square t) ∧ EqOn β₁ β₂ (square t) := by
  obtain ⟨h₁, α₁, β₁, hh₁, hl₁, hs₁, hd₁⟩ :=
    single_solution K a b r 0 hr hK ha hb ha₀ hb₀
  obtain ⟨h₂, α₂, β₂, hh₂, _, hs₂, hd₂⟩ :=
    single_solution K a b r 1 hr hK ha hb ha₀ hb₀
  let h := min h₁ h₂
  refine ⟨h, α₁, β₁, α₂, β₂, lt_min hh₁ hh₂, (min_le_left _ _).trans hl₁,
    restrict_solution (min_le_left _ _) hs₁, restrict_solution (min_le_right _ _) hs₂, ?_⟩
  rintro ⟨t, ht, _, he, _⟩
  have H := eqOn_dy he (show (0, 0) ∈ square t from ⟨zero_axis ht, zero_axis ht⟩)
  rw [hd₁, hd₂, zero_mul, one_mul] at H
  exact hb₀.ne' H.symm

/-- A polynomial agreeing on an axis interval extends by analytic uniqueness. -/
private theorem analytic_nonPolynomial {h : ℝ} (hh : 0 < h) {f : Point → ℝ}
    (hf : AnalyticOnNhd ℝ (fun x : ℝ => f (x, 0)) univ)
    (hb : ∀ x : ℝ, |f (x, 0)| ≤ 1) (hd : deriv (fun x : ℝ => f (x, 0)) 0 ≠ 0) :
    NonPolynomialOn f (square h) := by
  rintro ⟨P, hP⟩
  let Q : Polynomial ℝ := P.eval₂ Polynomial.C ![Polynomial.X, 0]
  have hev (x : ℝ) : Q.eval x = P.eval ![x, 0] := by
    change (Polynomial.evalRingHom x) (P.eval₂ Polynomial.C ![Polynomial.X, 0]) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hc : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℝ := by
      ext t
      simp
    rw [hc, MvPolynomial.eval₂_id]
    have e : (⇑(Polynomial.evalRingHom x) ∘
        (![Polynomial.X, 0] : Fin 2 → Polynomial ℝ)) = ![x, 0] := by
      funext i
      fin_cases i <;> simp
    rw [e]
  have heq : (fun x : ℝ => f (x, 0)) = Q.eval := by
    apply hf.eq_of_eventuallyEq (z₀ := 0) (AnalyticOnNhd.eval_polynomial Q)
    filter_upwards [isOpen_Ioo.mem_nhds (zero_axis hh)] with x hx
    rw [hev]
    exact hP (x, 0) ⟨hx, zero_axis hh⟩
  have hQ : Q.degree ≤ 0 := (Polynomial.isBoundedUnder_abs_atTop_iff Q).mp
    ⟨1, eventually_map.mpr (Eventually.of_forall fun x => congrFun heq x ▸ hb x)⟩
  apply hd
  rw [heq, Polynomial.eq_C_of_degree_le_zero hQ]
  simp

private theorem hyperbolic_example (k : ℝ) (hk : 0 < k) :
    ∃ (h : ℝ) (α β : Point → ℝ), 0 < h ∧
      SolvesOn (fun _ => k) α β (square h) ∧
      AnalyticOnNhd ℝ α (square h) ∧ AnalyticOnNhd ℝ β (square h) ∧
      NonPolynomialOn α (square h) ∧ NonPolynomialOn β (square h) := by
  let c := Real.sqrt k
  have hc : 0 < c := Real.sqrt_pos.2 hk
  have hck : c * c = k := Real.mul_self_sqrt hk.le
  let h := (4 * c)⁻¹
  have hh : 0 < h := by dsimp [h]; positivity
  let S : Point → ℝ := fun z => 1 + c * (z.1 + z.2)
  let A : ℝ → ℝ := fun t => (Real.cosh t)⁻¹
  let B : ℝ → ℝ := fun t => Real.tanh t
  let α : Point → ℝ := A ∘ S
  let β : Point → ℝ := B ∘ S
  have hA (t : ℝ) : HasDerivAt A (-(A t * B t)) t := by
    have H := (Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne'
    have he : -(A t * B t) = -Real.sinh t / Real.cosh t ^ 2 := by
      simp only [A, B, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
      ring
    rw [he]
    exact H
  have hB (t : ℝ) : HasDerivAt B (A t * A t) t := by
    have e : B = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
    have hc' : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      simpa only [pow_two] using Real.cosh_sq_sub_sinh_sq t
    have he : A t * A t =
        (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2 := by
      change (Real.cosh t)⁻¹ * (Real.cosh t)⁻¹ = _
      rw [← sq, hc', one_div, inv_pow]
    rw [e, he]
    exact (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hSy (x y : ℝ) : HasDerivAt (fun t => S (x, t)) c y := by
    simpa [S] using ((((hasDerivAt_id y).const_add x).const_mul c).const_add 1)
  have hSx (x y : ℝ) : HasDerivAt (fun t => S (t, y)) c x := by
    simpa [S] using ((((hasDerivAt_id x).add_const y).const_mul c).const_add 1)
  have hAy (z : Point) : HasDerivAt (fun y => α (z.1, y)) (-(α z * β z) * c) z.2 :=
    (hA (S z)).comp z.2 (hSy z.1 z.2)
  have hAx (z : Point) : HasDerivAt (fun x => α (x, z.2)) (-(α z * β z) * c) z.1 :=
    (hA (S z)).comp z.1 (hSx z.1 z.2)
  have hBx (z : Point) : HasDerivAt (fun x => β (x, z.2)) ((α z * α z) * c) z.1 :=
    (hB (S z)).comp z.1 (hSx z.1 z.2)
  have hαy (z : Point) : dy α z = -(α z * β z) * c := (hAy z).deriv
  have hβx (z : Point) : dx β z = (α z * α z) * c := (hBx z).deriv
  have hSpos (z : Point) (hz : z ∈ square h) : 0 < S z := by
    have hl := add_lt_add hz.1.1 hz.2.1
    have he : c * h = 1 / 4 := by dsimp [h]; field_simp
    have H := mul_lt_mul_of_pos_left hl hc
    dsimp [S]
    linarith only [H, he]
  have hαpos (z : Point) : 0 < α z := inv_pos.mpr (Real.cosh_pos _)
  have hβpos (z : Point) (hz : z ∈ square h) : 0 < β z := by
    change 0 < Real.tanh _
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (hSpos z hz)) (Real.cosh_pos _)
  have hanA (t : ℝ) : AnalyticAt ℝ A t :=
    Real.analyticAt_cosh.inv (Real.cosh_pos t).ne'
  have hanB (t : ℝ) : AnalyticAt ℝ B t := by
    have e : B = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    exact (Real.analyticAt_sinh (x := t)).div Real.analyticAt_cosh (Real.cosh_pos t).ne'
  have hanS (z : Point) : AnalyticAt ℝ S z := by
    exact analyticAt_const.add (analyticAt_const.mul
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt z)))
  have hanα : AnalyticOnNhd ℝ α univ := fun z _ => (hanA _).comp (hanS z)
  have hanβ : AnalyticOnNhd ℝ β univ := fun z _ => (hanB _).comp (hanS z)
  have hrα : EqOn (fun w => dy α w / β w) (fun w => -c * α w) (square h) := by
    intro w hw
    change dy α w / β w = -c * α w
    rw [hαy]
    field_simp [(hβpos w hw).ne']
  have hrβ : EqOn (fun w => dx β w / α w) (fun w => c * α w) (square h) := by
    intro w _
    change dx β w / α w = c * α w
    rw [hβx]
    field_simp [(hαpos w).ne']
  refine ⟨h, α, β, hh, ⟨hanα.contDiff.contDiffOn,
    hanβ.contDiff.contDiffOn, ?_⟩,
    hanα.mono (subset_univ _), hanβ.mono (subset_univ _), ?_, ?_⟩
  · intro z hz
    refine ⟨hαpos z, hβpos z hz, (eqOn_dy hrα hz).trans ?_, (eqOn_dx hrβ hz).trans ?_⟩
    · have H := ((hAy z).const_mul (-c)).deriv
      change dy (fun w => -c * α w) z = _
      rw [dy, H]
      change -c * (-(α z * β z) * c) = k * α z * β z
      linear_combination α z * β z * hck
    · have H := ((hAx z).const_mul c).deriv
      change dx (fun w => c * α w) z = _
      rw [dx, H]
      change c * (-(α z * β z) * c) = -(k * α z * β z)
      linear_combination -(α z * β z) * hck
  · apply analytic_nonPolynomial hh
    · intro x _
      exact (hanα (x, 0) (mem_univ _)).comp (f := fun t : ℝ => (t, (0 : ℝ)))
        (show AnalyticAt ℝ (fun t : ℝ => (t, (0 : ℝ))) x from
          analyticAt_id.prod analyticAt_const)
    · intro x
      rw [abs_of_pos (hαpos (x, 0))]
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    · have H := (hAx (0, 0)).deriv
      rw [H]
      change -(α (0, 0) * β (0, 0)) * c ≠ 0
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hαpos _).ne'
        (hβpos _ ⟨zero_axis hh, zero_axis hh⟩).ne')) hc.ne'
  · apply analytic_nonPolynomial hh
    · intro x _
      exact (hanβ (x, 0) (mem_univ _)).comp (f := fun t : ℝ => (t, (0 : ℝ)))
        (show AnalyticAt ℝ (fun t : ℝ => (t, (0 : ℝ))) x from
          analyticAt_id.prod analyticAt_const)
    · intro x
      exact (Real.abs_tanh_lt_one _).le
    · rw [show deriv (fun x => β (x, 0)) 0 = dx β (0, 0) from rfl, hβx]
      exact mul_ne_zero (mul_ne_zero (hαpos _).ne' (hαpos _).ne') hc.ne'

end OMA.S_mo_405919

theorem OMA.solution : type_of% @OMA.S_mo_405919.main := by
  constructor
  · intro K a b r hr hK _ ha hb hpos
    exact OMA.S_mo_405919.distinct_solutions K a b r hr hK ha hb
      (hpos 0 (OMA.S_mo_405919.zero_axis hr)).1
      (hpos 0 (OMA.S_mo_405919.zero_axis hr)).2
  · exact OMA.S_mo_405919.hyperbolic_example
