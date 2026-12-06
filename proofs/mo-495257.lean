import OMAStatements.S_mo_495257

open OMA.S_mo_495257
open Set Filter MeasureTheory
open scoped Topology Manifold

namespace PfOpen

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private noncomputable def dx (f : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)

private lemma dx_smooth {k : ℕ} {f : ℝ × E → F} (h : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (dx f) := by
  have hd : ContDiff ℝ k (fderiv ℝ f) :=
    h.fderiv_right (by simp)
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp hd

private lemma dx_has {f : ℝ × E → F} (h : Differentiable ℝ f) (s : ℝ) (x : E) :
    HasFDerivAt (fun y => f (s,y)) (dx f (s,x)) x := by
  exact ((h (s,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)))

private lemma integral_has {f : ℝ × E → F} (h : ContDiff ℝ 1 f) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y => ∫ s in Ioc a b, f (s,y))
      (∫ s in Ioc a b, dx f (s,x)) x := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hc : Continuous (dx f) := (dx_smooth (k := 0) (by simpa using h)).continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn hc.continuousOn
  have hh (y : E) : Continuous (fun s => f (s,y)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  have hh' (y : E) : Continuous (fun s => dx f (s,y)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F' := fun y s => dx f (s,y)) (s := Metric.closedBall x 1) (bound := fun _ => C) (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hh y).aestronglyMeasurable) ?_
    (hh' x).aestronglyMeasurable ?_ (integrable_const C) ?_
  · exact (hh x).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y hy
    exact hC (s,y) ⟨Ioc_subset_Icc_self hs,hy⟩
  · exact Eventually.of_forall fun s y _ => dx_has (h.differentiable (by simp)) s y

private lemma integral_smooth_nat (k : ℕ) {f : ℝ × E → F}
    (h : ContDiff ℝ k f) (a b : ℝ) :
    ContDiff ℝ k (fun y => ∫ s in Ioc a b, f (s,y)) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x
    let μ : Measure ℝ := volume.restrict (Ioc a b)
    have hc := h.continuous
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn hc.continuousOn
    refine continuousAt_of_dominated (μ := μ) (bound := fun _ => C)
      (Eventually.of_forall fun y => (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      ?_ ?_ (Eventually.of_forall fun s => (hc.comp (continuous_const.prodMk continuous_id)).continuousAt)
    · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hC (s,y) ⟨Ioc_subset_Icc_self hs,hy⟩
    · exact (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  | succ k ih =>
    have hh := integral_has (h.of_le (by exact_mod_cast Nat.succ_pos k)) a b
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hh x).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (fun y => ∫ s in Ioc a b, f (s,y)) =
        fun y => ∫ s in Ioc a b, dx f (s,y) := funext fun x => (hh x).fderiv
    rw [he]
    exact ih (dx_smooth (by simpa using h))

private lemma integral_smooth {f : ℝ × E → F}
    (h : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (a b : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => ∫ s in Ioc a b, f (s,y)) :=
  contDiff_infty.mpr fun k => integral_smooth_nat k (contDiff_infty.mp h k) a b


private abbrev X (m : ℕ) := Fin m → ℝ

private noncomputable def dv {m : ℕ} (V : X m → X m) (x : X m) : ℝ :=
  ∑ i : Fin m, fderiv ℝ (fun y => V y i) x (Pi.single i 1)

private noncomputable def kernel {m : ℕ} (f : X m → ℝ) (p : X m) (k : ℕ)
    (z : ℝ × X m) : ℝ :=
  z.1 ^ k * f (p + z.1 • (z.2 - p))

private noncomputable def radial {m : ℕ} (f : X m → ℝ) (p : X m) (k : ℕ)
    (a b : ℝ) (x : X m) : X m :=
  (∫ s in Ioc a b, kernel f p k (s,x)) • (x-p)

private lemma kernel_smooth {m k : ℕ} {f : X m → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (p : X m) : ContDiff ℝ (↑(⊤ : ℕ∞)) (kernel f p k) :=
  (contDiff_fst.pow _).mul (hf.comp (contDiff_const.add
    (contDiff_fst.smul (contDiff_snd.sub contDiff_const))))

private lemma radial_smooth {m k : ℕ} {f : X m → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (p : X m) (a b : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (radial f p k a b) :=
  (integral_smooth (kernel_smooth hf p) a b).smul (contDiff_id.sub contDiff_const)

private lemma radial_dv {k : ℕ} {f : X (k+1) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (p x : X (k+1)) {a b : ℝ} (hab : a ≤ b) :
    dv (radial f p k a b) x =
    b^(k+1) * f (p + b • (x-p)) - a^(k+1) * f (p + a • (x-p)) := by
  let G := kernel f p k
  let J := fun y => ∫ s in Ioc a b, G (s,y)
  let D := ∫ s in Ioc a b, dx G (s,x)
  have hG : ContDiff ℝ (↑(⊤ : ℕ∞)) G := kernel_smooth hf p
  have hJ : HasFDerivAt J D x := integral_has (hG.of_le (by simp)) a b x
  have hcoord (i : Fin (k+1)) :
      fderiv ℝ (fun y => radial f p k a b y i) x (Pi.single i 1) =
        J x + (x i - p i) * D (Pi.single i 1) := by
    have hl := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+1) => ℝ) i).hasFDerivAt
      (x := x)).sub_const (p i)
    change fderiv ℝ (fun y => J y * (y i - p i)) x _ = _
    have hmul : HasFDerivAt (fun y => J y * (y i - p i)) _ x := hJ.mul hl
    rw [hmul.fderiv]
    simp [Pi.single_eq_same]
  have hd : dv (radial f p k a b) x = (k+1 : ℝ) * J x + D (x-p) := by
    unfold dv
    simp_rw [hcoord]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    have he : (∑ i : Fin (k+1), (x i - p i) • Pi.single i (1 : ℝ)) = x - p := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, smul_ite]
    rw [← he, map_sum]
    simp
  rw [hd]
  have hdx : Continuous (fun s => dx G (s,x)) :=
    (dx_smooth (k := 0) (hG.of_le (by simp))).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hi : IntegrableOn (fun s => dx G (s,x)) (Ioc a b) :=
    hdx.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hgi : IntegrableOn (fun s => G (s,x)) (Ioc a b) :=
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdi : IntegrableOn (fun s => dx G (s,x) (x-p)) (Ioc a b) :=
    ((ContinuousLinearMap.apply ℝ ℝ (x-p)).continuous.comp hdx).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change (k+1 : ℝ) * (∫ s in Ioc a b, G (s,x)) +
    (∫ s in Ioc a b, dx G (s,x)) (x-p) = _
  rw [ContinuousLinearMap.integral_apply hi, ← integral_const_mul, ← integral_add (hgi.const_mul _) hdi]
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => s^(k+1) * f (p+s • (x-p)))
  · intro s hs
    have hfx := (hf.differentiable (by simp) (p + s • (x-p))).hasFDerivAt
    have hsp : HasDerivAt (fun t : ℝ => p + t • (x-p)) (x-p) s := by
      simpa using ((hasDerivAt_id s).smul_const (x-p)).const_add p
    have htp : HasFDerivAt (fun y : X (k+1) => p + s • (y-p))
        (s • ContinuousLinearMap.id ℝ (X (k+1))) x :=
      (((hasFDerivAt_id x).sub_const p).const_smul s).const_add p
    have he : dx G (s,x) (x-p) =
        s ^ k * (s * fderiv ℝ f (p+s • (x-p)) (x-p)) := by
      have hh := dx_has (hG.differentiable (by simp)) s x
      have hh' := (hfx.comp x htp).const_mul (s^k)
      rw [hh.unique hh']
      simp
    rw [he]
    change HasDerivAt _ ((k+1 : ℝ) * (s^k * f (p+s • (x-p))) + _) s
    have hh := (hasDerivAt_pow (k+1) s).mul (hfx.comp_hasDerivAt s hsp)
    convert! hh using 1 <;> first | rfl | (simp [pow_succ, Function.comp_def] <;> ring)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((hgi.const_mul _).add hdi)

private noncomputable def inward {m : ℕ} (f : X m → ℝ) (p : X m) (k : ℕ) (x : X m) : X m :=
  -((∫ s in Ioi (1 : ℝ), kernel f p k (s,x)) • (x-p))

private lemma dv_congr {m : ℕ} {V W : X m → X m} {x : X m} (h : V =ᶠ[𝓝 x] W) :
    dv V x = dv W x := by
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => V y i) =ᶠ[𝓝 x] fun y => W y i := by
    filter_upwards [h] with y hy
    rw [hy]
  rw [he.fderiv_eq]

private lemma inward_loc {k : ℕ} {f : X (k+1) → ℝ} {p x : X (k+1)} {r : ℝ}
    (hzero : ∀ z, r ≤ ‖z-p‖ → f z = 0) (hx : x ≠ p) :
    ∃ B ≥ 1, inward f p k =ᶠ[𝓝 x] (fun y => -radial f p k 1 B y) ∧
      f (p+B • (x-p)) = 0 := by
  let δ := ‖x-p‖ / 2
  have hd : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  let B := 1 + (|r|+1)/δ
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [show 0 ≤ (|r|+1)/δ by positivity]
  have hBr : r ≤ B*δ := by
    dsimp [B]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    linarith [le_abs_self r]
  have hn : ∀ᶠ y in 𝓝 x, δ < ‖y-p‖ :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt
      (Ioi_mem_nhds (by dsimp [δ]; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hx)]))
  have hz (y : X (k+1)) (hy : δ < ‖y-p‖) (s : ℝ) (hs : B ≤ s) :
      f (p+s • (y-p)) = 0 := by
    apply hzero
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hBr.trans (mul_le_mul hs hy.le hd.le (by linarith))
  refine ⟨B,hB,?_,hz x (hn.self_of_nhds) B le_rfl⟩
  filter_upwards [hn] with y hy
  unfold inward radial
  rw [setIntegral_eq_of_subset_of_ae_diff_eq_zero measurableSet_Ioi.nullMeasurableSet
    (show Ioc (1:ℝ) B ⊆ Ioi 1 from fun _ h => h.1)]
  exact Eventually.of_forall fun s hs => by
    have hsB : B ≤ s := le_of_not_ge (fun h => hs.2 ⟨hs.1,h⟩)
    simp [kernel, hz y hy s hsB]

private lemma inward_spec {k : ℕ} {f : X (k+1) → ℝ} {p x : X (k+1)} {r : ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hzero : ∀ z, r ≤ ‖z-p‖ → f z = 0) (hx : x ≠ p) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (inward f p k) x ∧ dv (inward f p k) x = f x := by
  obtain ⟨B,hB,he,hend⟩ := inward_loc hzero hx
  refine ⟨(radial_smooth hf p 1 B).contDiffAt.neg.congr_of_eventuallyEq he, ?_⟩
  rw [dv_congr he]
  have hn : dv (fun y => -radial f p k 1 B y) x = -dv (radial f p k 1 B) x := by
    unfold dv
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (-(fun y => radial f p k 1 B y i)) x _ = _
    simp only [fderiv_neg, ContinuousLinearMap.neg_apply]
  rw [hn, radial_dv hf p x hB, hend]
  simp

private lemma dv_sum {m : ℕ} {ι : Type*} (S : Finset ι) (V : ι → X m → X m) (x : X m)
    (h : ∀ i ∈ S, ContDiffAt ℝ (↑(⊤ : ℕ∞)) (V i) x) :
    dv (fun y => ∑ i ∈ S, V i y) x = ∑ i ∈ S, dv (V i) x := by
  unfold dv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_apply]
  have hh (i : ι) (hi : i ∈ S) :=
    ((contDiffAt_pi.mp (h i hi) a).differentiableAt (by simp)).hasFDerivAt
  rw [(HasFDerivAt.fun_sum hh).fderiv, ContinuousLinearMap.sum_apply]

set_option maxHeartbeats 1500000 in
open TopologicalSpace in
private lemma divergence_on {k : ℕ} {U : Set (X (k+1))} (hU : IsOpen U)
    {f : X (k+1) → ℝ} (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f U) :
    ∃ V : X (k+1) → X (k+1), ContDiffOn ℝ (↑(⊤ : ℕ∞)) V U ∧
      ∀ x ∈ U, dv V x = f x := by
  classical
  by_cases hu : U = univ
  · have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) f := contDiffOn_univ.mp (hu ▸ hf)
    refine ⟨radial f 0 k 0 1, (radial_smooth hf' _ _ _).contDiffOn, fun x _ => ?_⟩
    rw [radial_dv hf' 0 x zero_le_one]
    simp
  have hn : Uᶜ.Nonempty := nonempty_compl.2 hu
  let O : Opens (X (k+1)) := ⟨U,hU⟩
  letI : LocallyCompactSpace O := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let d (x : X (k+1)) := Metric.infDist x Uᶜ
  let q (i : O) := min 1 (d i)
  have dc : Continuous d := Metric.continuous_infDist_pt _
  have dp (x : X (k+1)) (hx : x ∈ U) : 0 < d x :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hn).mp (by simpa using hx)
  have qpos (i : O) : 0 < q i := lt_min zero_lt_one (dp i i.2)
  have qle (i : O) : q i ≤ d i := min_le_right _ _
  have qone (i : O) : q i ≤ 1 := min_le_left _ _
  have dl (x y : X (k+1)) : d x ≤ d y + dist x y := by
    have hh := (Metric.lipschitz_infDist_pt Uᶜ).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hh
    exact (le_abs_self (d x-d y)).trans hh |> sub_le_iff_le_add.mp |>.trans_eq (add_comm _ _)
  let W (i : O) : Set O := Subtype.val ⁻¹' Metric.ball (i : X (k+1)) (q i / 4)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, X (k+1))) (M := O) isClosed_univ W
    (fun i => Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [qpos x])⟩)
  let g (i : O) (z : X (k+1)) : ℝ := if h : z ∈ U then ρ i ⟨z,h⟩ * f z else 0
  have gsupp (i : O) (z : X (k+1)) (hz : g i z ≠ 0) : dist z i < q i / 4 := by
    by_cases h : z ∈ U
    · have h' : (⟨z,h⟩ : O) ∈ Function.support (ρ i) := by
        intro he
        exact hz (by simp [g,h,he])
      exact hρ i (subset_closure h')
    · exact (hz (by simp [g,h])).elim
  have gdiff (i : O) : ContDiff ℝ (↑(⊤ : ℕ∞)) (g i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · let j (y : X (k+1)) : O := if h : y ∈ U then ⟨y,h⟩ else i
      have hj : ContMDiffOn (𝓘(ℝ, X (k+1))) (𝓘(ℝ, X (k+1))) (↑(⊤ : ℕ∞)) j U := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff O j U y).mp
        apply contMDiffWithinAt_id.congr
        · intro w hw
          simp [Function.comp_def,j,hw]
        · simp [Function.comp_def,j,hy]
      have hρi : ContMDiff (𝓘(ℝ, X (k+1))) (𝓘(ℝ, ℝ)) (↑(⊤ : ℕ∞)) (ρ i) := by
        exact (ρ i).contMDiff
      have hcd := ((hρi.contMDiffOn (s := (univ : Set O))).comp hj
        (fun _ _ => mem_univ _)).contDiffOn.mul hf
      apply (hU.contDiffOn_iff.mp hcd hz).congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hz] with y hy
      simp [g, j, Function.comp_def, hy]
    · have hdist : q i / 4 < dist z i := by
        have hdi := Metric.infDist_le_dist_of_mem (show z ∈ Uᶜ from hz) (x := (i : X (k+1)))
        rw [dist_comm] at hdi
        linarith [qpos i, qle i]
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hdist] with y hy
      by_contra he
      exact (not_lt_of_ge hy.le) (gsupp i y he)
  have hp0 (i : O) : ∃ p : X (k+1), p ∈ Uᶜ ∧ dist (i : X (k+1)) p < 2 * d i :=
    (Metric.infDist_lt_iff hn).mp (by linarith [dp i i.2])
  choose p hp hpd using hp0
  let V (i : O) : X (k+1) → X (k+1) :=
    if d i < 1 then inward (g i) (p i) k else radial (g i) 0 k 0 1
  have spec (i : O) (x : X (k+1)) (hx : x ∈ U) :
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) (V i) x ∧ dv (V i) x = g i x := by
    by_cases h : d i < 1
    · rw [show V i = inward (g i) (p i) k by simp [V,h]]
      apply inward_spec (gdiff i) (r := 3)
      · intro z hz
        by_contra hg
        have hzz := dist_triangle z (i : X (k+1)) (p i)
        rw [dist_eq_norm] at hzz
        linarith [gsupp i z hg, hpd i, qone i]
      · intro e
        exact hp i (e ▸ hx)
    · rw [show V i = radial (g i) 0 k 0 1 by simp [V,h]]
      refine ⟨(radial_smooth (gdiff i) _ _ _).contDiffAt, ?_⟩
      rw [radial_dv (gdiff i) 0 x zero_le_one]
      simp
  let T (x : X (k+1)) := ∑ᶠ i, V i x
  suffices hh : ∀ x ∈ U, ContDiffAt ℝ (↑(⊤ : ℕ∞)) T x ∧ dv T x = f x by
    exact ⟨T, hU.contDiffOn_iff.mpr (fun x hx => (hh x hx).1), fun x hx => (hh x hx).2⟩
  intro x hx
  let ε := min 1 (d x / 2)
  have ep : 0 < ε := lt_min zero_lt_one (half_pos (dp x hx))
  let K : Set (X (k+1)) := Metric.closedBall 0 (‖x‖+10) ∩ {z | ε / 4 ≤ d z}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const dc)
  have hKU : K ⊆ U := by
    intro z hz
    by_contra h
    have hh := Metric.infDist_zero_of_mem (show z ∈ Uᶜ from h)
    have hd' : ε / 4 ≤ d z := hz.2
    change d z = 0 at hh
    linarith
  have hKO : IsCompact (Subtype.val ⁻¹' K : Set O) := by
    apply hU.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
    convert hK using 1
    ext z
    exact ⟨fun ⟨w, hw, he⟩ => he ▸ hw, fun hz => ⟨⟨z,hKU hz⟩,hz,rfl⟩⟩
  let S := (ρ.locallyFinite.finite_nonempty_inter_compact hKO).toFinset
  have memS (i : O) (z : X (k+1)) (hz : z ∈ K) (hg : g i z ≠ 0) : i ∈ S := by
    simp only [S, Set.Finite.mem_toFinset, mem_setOf_eq]
    refine ⟨⟨z,hKU hz⟩, ?_, hz⟩
    intro he
    exact hg (by simp [g,hKU hz,he])
  have event : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖+1 ∧ d x / 2 < d y :=
    have h₁ : ∀ᶠ y : X (k+1) in 𝓝 x, ‖y‖ < ‖x‖+1 :=
      continuous_norm.continuousAt (Iio_mem_nhds (by linarith : ‖x‖ < ‖x‖+1))
    have h₂ : ∀ᶠ y in 𝓝 x, d x / 2 < d y :=
      dc.continuousAt (Ioi_mem_nhds (by linarith [dp x hx] : d x / 2 < d x))
    h₁.and h₂
  have mainbound (y : X (k+1)) (hy : ‖y‖ < ‖x‖+1 ∧ d x / 2 < d y)
      (i : O) (z : X (k+1)) (hg : g i z ≠ 0)
      (hb : if d i < 1 then ∃ s ∈ Ioi (1:ℝ), z = p i + s • (y-p i)
        else ∃ s ∈ Icc (0:ℝ) 1, z = s • y) : i ∈ S := by
    have hzi := gsupp i z hg
    have hzd := dl i z
    rw [dist_comm (i : X (k+1)) z] at hzd
    apply memS i z _ hg
    by_cases h : d i < 1
    · obtain ⟨s,hs,rfl⟩ := if_pos h ▸ hb
      have hs' : 1 < s := hs
      have hzp : dist (p i + s • (y-p i)) (p i) < 3 * d i := by
        have ht := dist_triangle (p i + s • (y-p i)) (i : X (k+1)) (p i)
        linarith [hzi, qle i, hpd i, dp i i.2]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < s)] at hzp
      have hyp : ‖y-p i‖ ≤ s * ‖y-p i‖ := by
        simpa using mul_le_mul_of_nonneg_right hs'.le (norm_nonneg (y-p i))
      have hdyp := Metric.infDist_le_dist_of_mem (hp i) (x := y)
      rw [dist_eq_norm] at hdyp
      have hq : q i = d i := min_eq_right h.le
      have hnorm : ‖p i + s • (y-p i)‖ ≤ ‖y‖ + ‖y-p i‖ + s * ‖y-p i‖ := by
        calc
          _ ≤ ‖p i‖ + ‖s • (y-p i)‖ := norm_add_le _ _
          _ ≤ _ := by
            have hh := norm_add_le y (p i-y)
            rw [add_sub_cancel, norm_sub_rev] at hh
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < s)]
            linarith
      refine ⟨?_,?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hy.1]
      · change ε / 4 ≤ d _
        rw [hq] at hzi
        linarith [hy.2, min_le_right (1:ℝ) (d x / 2)]
    · obtain ⟨s,hs,rfl⟩ := if_neg h ▸ hb
      have hnorm : ‖s • y‖ ≤ ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        simpa using mul_le_mul_of_nonneg_right hs.2 (norm_nonneg y)
      refine ⟨?_,?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith [hy.1]
      · change ε / 4 ≤ d _
        linarith [le_of_not_gt h, qone i, min_le_left (1:ℝ) (d x / 2)]
  have he : T =ᶠ[𝓝 x] fun y => ∑ i ∈ S, V i y := by
    filter_upwards [event] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hnS
    have hz (z : X (k+1)) (hb : if d i < 1 then ∃ s ∈ Ioi (1:ℝ), z = p i + s • (y-p i)
        else ∃ s ∈ Icc (0:ℝ) 1, z = s • y) : g i z = 0 := by
      by_contra hg
      exact hnS (mainbound y hy i z hg hb)
    apply hi
    by_cases h : d i < 1
    · simp only [V,h,if_true,inward]
      have he : (∫ s in Ioi (1:ℝ), kernel (g i) (p i) k (s,y)) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        have hh : g i (p i + s • (y-p i)) = 0 := hz _ (by
          rw [if_pos h]
          exact ⟨s,hs,rfl⟩)
        simp [kernel, hh]
      simp [he]
    · simp only [V,h,if_false,radial]
      have he : (∫ s in Ioc (0:ℝ) 1, kernel (g i) 0 k (s,y)) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        have hh : g i (s • y) = 0 := hz _ (by
          rw [if_neg h]
          exact ⟨s,Ioc_subset_Icc_self hs,rfl⟩)
        simp [kernel, hh]
      simp [he]
  refine ⟨(ContDiffAt.sum fun i _ => (spec i x hx).1).congr_of_eventuallyEq he, ?_⟩
  · rw [dv_congr he, dv_sum S V x (fun i _ => (spec i x hx).1)]
    simp_rw [fun i => (spec i x hx).2]
    have hgall : (∑ᶠ i, g i x) = f x := by
      simp only [g, dif_pos hx]
      change (∑ᶠ i, ρ i ⟨x,hx⟩ • f x) = f x
      rw [← ρ.sum_finsupport_smul_eq_finsum ⟨x,hx⟩ (fun _ z => f z)]
      simp only [smul_eq_mul]
      rw [← Finset.sum_mul, ρ.sum_finsupport _ (mem_univ _), one_mul]
    rw [← hgall, finsum_eq_sum_of_support_subset]
    intro i hi
    apply memS i x _ hi
    exact ⟨by simp, by change ε / 4 ≤ d x; linarith [min_le_right (1:ℝ) (d x/2), dp x hx]⟩

private lemma coeff_smooth {n : ℕ} {U : Set (X (2*n))} (hU : IsOpen U)
    {A : X (2*n) → Fin (2*n) → Matrix (Fin (2*n)) (Fin (2*n)) ℝ}
    (hA : ∀ a i j, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => A x a i j) U) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => pfaffianCoefficient (curvature U A x)) U := by
  have hd (a b i j : Fin (2*n)) : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun x => fderivWithin ℝ (fun y => A y b i j) U x (Pi.single a 1)) U :=
    ((hA b i j).fderivWithin hU.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  have hc (a b i j : Fin (2*n)) : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun x => curvature U A x a b i j) U := by
    have hm (a b : Fin (2*n)) : ContDiffOn ℝ (↑(⊤ : ℕ∞))
        (fun x => (A x a * A x b) i j) U := by
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun l _ => (hA a i l).mul (hA b l j)
    exact (((hd a b i j).sub (hd b a i j)).add (hm a b)).sub (hm b a)
  unfold pfaffianCoefficient
  apply ContDiffOn.div_const
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.sum
  intro τ _
  refine contDiffOn_const.mul ?_
  apply contDiffOn_prod
  intro k _
  exact hc _ _ _ _

end PfOpen

open PfOpen in
theorem OMA.solution : type_of% @OMA.S_mo_495257.main := by
  intro n U I hU hI A hA hcur s hs t ht
  cases n with
  | zero =>
    refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
    intro x hx
    simp [pfaffianCoefficient]
  | succ n =>
    have hslice (r : ℝ) (hr : r ∈ I) (a i j : Fin (2*(n+1))) :
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => A r x a i j) U :=
      (hA a i j).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨hr,hx⟩)
    have hf := (coeff_smooth hU (hslice t ht)).sub (coeff_smooth hU (hslice s hs))
    obtain ⟨V,hV,hdiv⟩ := divergence_on (k := 2*n+1) hU hf
    refine ⟨V,hV,fun x hx => (hdiv x hx).symm.trans ?_⟩
    unfold dv
    apply Finset.sum_congr rfl
    intro a _
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
      ((contDiffAt_pi.mp (hU.contDiffOn_iff.mp hV hx) a).differentiableAt (by simp))]
    rfl
