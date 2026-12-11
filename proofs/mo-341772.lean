import OMAStatements.S_mo_341772
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.Mo341772

open Set Filter
open scoped Topology Laplacian Gradient InnerProductSpace
open OMA.S_mo_341772

variable {n : ℕ}

private lemma right_slope {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivWithinAt f d (Ici a) a) :
    Tendsto (slope f a) (𝓝[Ioi a] a) (𝓝 d) :=
  (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (hd.mono Ioi_subset_Ici_self)

private lemma left_slope {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt f d a) :
    Tendsto (slope f a) (𝓝[Iio a] a) (𝓝 d) :=
  (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd.hasDerivWithinAt

private lemma ray_deriv (x v : Space n) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

-- A positive second derivative would force an increase to the right by the mean value theorem.
private lemma real_second_nonpos {F G : ℝ → ℝ} {d : ℝ}
    (hm : IsLocalMax F 0) (hF : ∀ᶠ s in 𝓝 0, HasDerivAt F (G s) s)
    (hG : HasDerivAt G d 0) : d ≤ 0 := by
  have hzero : G 0 = 0 := (hF.self_of_nhds.deriv).symm.trans hm.deriv_eq_zero
  by_contra! hpos
  have ha : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, 0 < slope G 0 s :=
    (right_slope hG.hasDerivWithinAt).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at ha
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), F s ≤ F 0 := hm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (ha.and (hF.and hb))
  let b := r / 2
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hsmall : ∀ s ∈ Icc 0 b, dist s 0 < r := by
    intro s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    dsimp [b] at hs
    linarith [hs.2]
  have hdiff : ∀ s ∈ Icc 0 b, HasDerivAt F (G s) s :=
    fun s hs => (hball (hsmall s hs)).2.1
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope F hb0
    (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
  have hs' := hball (hsmall s ⟨hs.1.le, hs.2.le⟩)
  have hp := hs'.1 hs.1
  rw [slope_def_field, sub_zero, hzero, sub_zero] at hp
  have hGpos : 0 < G s := (div_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_ge hs.1.le h.2)) |>.1
  have hFle := (hball (hsmall b ⟨hb0.le, le_rfl⟩)).2.2
  rw [hs'.2.1.deriv, sub_zero] at he
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hFle) hb0.le)) (he ▸ hGpos)

private lemma lap_nonpos {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : Δ f x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (stdOrthonormalBasis ℝ (Space n))]
  apply Finset.sum_nonpos
  intro i _
  let v := stdOrthonormalBasis ℝ (Space n) i
  let R := fun s : ℝ => x + s • v
  have hR : ∀ s, HasDerivAt R v s := ray_deriv x v
  have hR0 : R 0 = x := by simp [R]
  have hRt : Tendsto R (𝓝 0) (𝓝 x) := hR0 ▸ (hR 0).continuousAt
  have hmax : IsLocalMax (f ∘ R) 0 := by
    filter_upwards [hRt.eventually hm] with s hs
    simpa [Function.comp_def, hR0] using hs
  rw [iteratedFDeriv_two_apply]
  change ((fderiv ℝ (fderiv ℝ f) x) v) v ≤ 0
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  apply real_second_nonpos (G := fun s => fderiv ℝ f (R s) v) hmax
  · have he : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      (hf.eventually (by norm_num)).mono (fun _ hy => hy.differentiableAt (by norm_num))
    filter_upwards [hRt.eventually he] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hR s)
  · have hd : HasDerivAt ((fderiv ℝ f) ∘ R) ((fderiv ℝ (fderiv ℝ f) x) v) 0 := by
      exact (show HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (R 0) by
        simpa [hR0] using hfd.hasFDerivAt).comp_hasDerivAt 0 (hR 0)
    exact hd.clm_apply (hasDerivAt_const 0 v) |>.congr_deriv (by simp)

private lemma inward_mem {Ω : Set (Space n)} {x : Space n} {g : Space n → ℝ}
    (hx : x ∈ frontier Ω) (hg : LocalDefiningFunction Ω x g) :
    ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, x + s • (-(∇ g x)) ∈ Ω := by
  obtain ⟨⟨U, hU, hxU, hdiff, hside, hzero⟩, hne⟩ := hg
  let R := fun s : ℝ => x + s • (-(∇ g x))
  have hR := ray_deriv x (-(∇ g x)) 0
  have hR0 : R 0 = x := by simp [R]
  have hRt : Tendsto R (𝓝 0) (𝓝 x) := hR0 ▸ hR.continuousAt
  have hg' := (hdiff.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hder : HasDerivAt (g ∘ R) (-‖∇ g x‖ ^ 2) 0 := by
    have hd : HasFDerivAt g (InnerProductSpace.toDual ℝ _ (∇ g x)) (R 0) := by
      rw [hR0]
      exact hg'.hasGradientAt.hasFDerivAt
    simpa only [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
      using hd.comp_hasDerivAt 0 hR
  have hneg : -‖∇ g x‖ ^ 2 < 0 := by
    have := norm_pos_iff.mpr hne
    nlinarith
  filter_upwards [(right_slope hder.hasDerivWithinAt).eventually (gt_mem_nhds hneg),
    (hRt.eventually (hU.mem_nhds hxU)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with s hs hsU hspos
  apply (hside _ hsU).mp
  change 0 < s at hspos
  rw [slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply, hR0,
    hzero x hxU hx, sub_zero] at hs
  exact (div_neg_iff.mp hs).resolve_left (fun h => (not_lt_of_ge hspos.le h.2)) |>.1

private noncomputable def bumpQuad (x N : Space n) (K : ℝ) (y : Space n) : ℝ :=
  ⟪N, y - x⟫_ℝ - K * ‖y - x‖ ^ 2

private lemma bumpQuad_smooth (x N : Space n) (K : ℝ) :
    ContDiff ℝ 2 (bumpQuad x N K) := by
  have hd : ContDiff ℝ 2 (fun y : Space n => y - x) := contDiff_id.sub contDiff_const
  exact (contDiff_const.inner ℝ hd).sub (contDiff_const.mul (hd.norm_sq ℝ))

private lemma bumpQuad_ray (x N y V : Space n) (K : ℝ) :
    HasDerivAt (fun s : ℝ => bumpQuad x N K (y + s • V))
      (⟪N, V⟫_ℝ - 2 * K * ⟪y - x, V⟫_ℝ) 0 := by
  let z := y - x
  have he (s : ℝ) : y + s • V - x = z + s • V := by
    dsimp [z]
    abel
  have hd := hasDerivAt_id (0 : ℝ)
  have hl (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using (hd.mul_const b).const_add a
  have hq : HasDerivAt (fun s : ℝ => s ^ 2 * ⟪V, V⟫_ℝ) 0 0 := by
    simpa using (hd.pow 2).mul_const ⟪V, V⟫_ℝ
  have hp := (hl ⟪N,z⟫_ℝ ⟪N,V⟫_ℝ).sub
    (((hl ⟪z,z⟫_ℝ (2 * ⟪z,V⟫_ℝ)).add hq).const_mul K)
  refine (hp.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp [z]
    ring
  · filter_upwards with s
    simp only [Pi.sub_apply, Pi.add_apply, bumpQuad, he, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm V z]
    ring

-- At nearby boundary points the displacement from x is almost tangent.
-- The quadratic term localizes the perturbation while preserving its inward derivative.
private lemma spatial_bump {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (hbd : HasC1Boundary Ω) {x : Space n} (hx : x ∈ closure Ω) :
    ∃ q : Space n → ℝ, ContDiff ℝ 2 q ∧ q x = 0 ∧
      ∀ y ∈ frontier Ω, 0 ≤ q y →
        ∃ g, LocalDefiningFunction Ω y g ∧ ∃ a : ℝ, 0 < a ∧ InwardDerivative q y g a := by
  by_cases hxΩ : x ∈ Ω
  · refine ⟨bumpQuad x 0 1, bumpQuad_smooth _ _ _, by simp [bumpQuad], ?_⟩
    intro y hy hq
    have hz : y = x := by
      simp only [bumpQuad, inner_zero_left, one_mul, zero_sub, le_neg, neg_zero] at hq
      have hh : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hh)
    subst y
    rw [hΩ.frontier_eq] at hy
    exact (hy.2 hxΩ).elim
  have hxf : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩
  obtain ⟨g, ⟨U, hU, hxU, hdiff, hside, hzero⟩, hne⟩ := hbd x hxf
  let N := -(∇ g x)
  let A := ‖N‖
  have hA : 0 < A := norm_pos_iff.mpr (neg_ne_zero.mpr hne)
  have hc : ContinuousAt (fun y => -(∇ g y)) x := by
    have hh := (hdiff.continuousOn_fderiv_of_isOpen hU le_rfl) x hxU
    have hf := hh.continuousAt (hU.mem_nhds hxU)
    have he : (fun y => -(∇ g y)) =
        (fun L : Space n →L[ℝ] ℝ => -((InnerProductSpace.toDual ℝ (Space n)).symm L)) ∘ fderiv ℝ g := by
      funext y
      simp [gradient]
    rw [he]
    exact ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.neg).continuousAt.comp hf
  have hnear : ∀ᶠ y in 𝓝 x, ‖-(∇ g y) - N‖ < A / 16 := by
    have hh := hc.eventually (Metric.ball_mem_nhds (-(∇ g x)) (show 0 < A / 16 by positivity))
    simpa only [Metric.mem_ball, dist_eq_norm, N] using hh
  have hdx := (hdiff.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have htan : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∈ U →
      |⟪N, y - x⟫_ℝ| ≤ A / 16 * ‖y - x‖ := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hdx.hasFDerivAt.isLittleO
      (show 0 < A / 16 by positivity)] with y hy hyf hyU
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, hzero y hyU hyf,
      hzero x hxU hxf, sub_self, zero_sub, Real.norm_eq_abs] at hy
    simpa [N, inner_neg_left] using hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU).and (hnear.and htan))
  let K := 2 * A / r
  have hK : 0 < K := by dsimp [K]; positivity
  have hKr : K * r = 2 * A := div_mul_cancel₀ _ hr.ne'
  refine ⟨bumpQuad x N K, bumpQuad_smooth _ _ _, by simp [bumpQuad], ?_⟩
  intro y hy hq
  let z := y - x
  let V := -(∇ g y)
  have hz : ‖z‖ < r := by
    by_contra! hh
    have hinner := (le_abs_self ⟪N,z⟫_ℝ).trans (abs_real_inner_le_norm N z)
    have hp : K * ‖z‖ ^ 2 ≤ A * ‖z‖ := (sub_nonneg.mp hq).trans hinner
    have hmul := mul_le_mul_of_nonneg_left hh hK.le
    rw [hKr] at hmul
    nlinarith [mul_le_mul_of_nonneg_right hmul (norm_nonneg z),
      mul_pos hA (hr.trans_le hh)]
  have hyr : dist y x < r := by simpa [dist_eq_norm, z] using hz
  obtain ⟨hyU, hV, ht⟩ := hball hyr
  have hVN : ‖V - N‖ < A / 16 := hV
  have hVne : V ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at hVN
    linarith
  refine ⟨g, ⟨⟨U,hU,hyU,hdiff,hside,hzero⟩, fun h => hVne (neg_eq_zero.mpr h)⟩,
    ⟪N,V⟫_ℝ - 2 * K * ⟪z,V⟫_ℝ, ?_, (bumpQuad_ray x N y V K).hasDerivWithinAt⟩
  have h1 := (neg_abs_le ⟪N,V-N⟫_ℝ).trans' (neg_le_neg (abs_real_inner_le_norm N (V-N)))
  have h2 := (le_abs_self ⟪z,V-N⟫_ℝ).trans (abs_real_inner_le_norm z (V-N))
  have h3 := (le_abs_self ⟪N,z⟫_ℝ).trans (ht hy hyU)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
  rw [inner_sub_right, real_inner_comm N z] at h2
  have hlow : A ^ 2 - A ^ 2 / 16 ≤ ⟪N,V⟫_ℝ := by
    change -(A * ‖V - N‖) ≤ ⟪N,V⟫_ℝ - A ^ 2 at h1
    nlinarith [mul_le_mul_of_nonneg_left hVN.le hA.le]
  have hhigh : ⟪z,V⟫_ℝ ≤ A / 8 * ‖z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hVN.le (norm_nonneg z)]
  have hmul : K * ‖z‖ ≤ 2 * A := hKr ▸ mul_le_mul_of_nonneg_left hz.le hK.le
  nlinarith [mul_le_mul_of_nonneg_left hhigh hK.le,
    mul_le_mul_of_nonneg_left hmul hA.le, sq_pos_of_pos hA]

private lemma initial_continuous {T : ℝ} {Ω : Set (Space n)} {w : ℝ → Space n → ℝ}
    (hT : 0 < T) (hw : ClassicalOn T Ω w) :
    ContinuousOn (w 0) (closure Ω) := by
  exact hw.1.comp (continuousOn_const.prodMk continuous_id.continuousOn)
    (fun x hx => ⟨⟨le_rfl, hT⟩, hx⟩)

private lemma initial_nonpos {Ω : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f (closure Ω)) (h : ∀ x ∈ Ω, f x ≤ 0) :
    ∀ x ∈ closure Ω, f x ≤ 0 := by
  intro x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto ((hf x hx).mono subset_closure)
    (eventually_mem_nhdsWithin.mono fun y hy => h y hy)

private lemma lap_continuous {q : Space n → ℝ} (hq : ContDiff ℝ 2 q) :
    Continuous (Δ q) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis q
    (stdOrthonormalBasis ℝ (Space n))]
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_eval_const _).comp (hq.continuous_iteratedFDeriv (m := 2) le_rfl))

-- Perturb on the compact cylinder ending at the time under consideration.
private lemma max_principle {Ω Γ : Set (Space n)} {T D : ℝ}
    {w : ℝ → Space n → ℝ} (hΩ : IsOpen Ω) (hcomp : IsCompact (closure Ω))
    (hbd : HasC1Boundary Ω) (hT : 0 < T) (hD : 0 < D)
    (hw : ClassicalOn T Ω w)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < w t x →
      deriv (fun s => w s x) t - D * Δ (w t) x ≤ -w t x)
    (hn : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω \ Γ, ∀ g, LocalDefiningFunction Ω x g →
      ∃ a : ℝ, 0 ≤ a ∧ InwardDerivative (w t) x g a)
    (hΓ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Γ, w t x ≤ 0) (hinit : ∀ x ∈ Ω, w 0 x ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, w t x ≤ 0 := by
  intro t ht x hx
  by_contra! hpos
  let S := Icc 0 t ×ˢ closure Ω
  have hsub : S ⊆ Ico 0 T ×ˢ closure Ω :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, hp.2⟩
  have htx : (t,x) ∈ S := ⟨⟨ht.1, le_rfl⟩, hx⟩
  have hS : IsCompact S := isCompact_Icc.prod hcomp
  obtain ⟨p, hp, hpm⟩ := hS.exists_isMaxOn ⟨_, htx⟩ (hw.1.mono hsub)
  let m := w p.1 p.2
  have hm : 0 < m := hpos.trans_le (hpm htx)
  obtain ⟨q, hq, hqp, hqb⟩ := spatial_bump hΩ hbd hp.2
  obtain ⟨Q, hQ⟩ := hcomp.exists_bound_of_continuousOn hq.continuous.continuousOn
  obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn (lap_continuous hq).continuousOn
  let K := 1 + max 0 Q + D * max 0 L
  have hK : 0 < K := by
    dsimp [K]
    linarith [le_max_left 0 Q, mul_nonneg hD.le (le_max_left 0 L)]
  let ε := m / (4 * K)
  have he : 0 < ε := by dsimp [ε]; positivity
  have heK : ε * K = m / 4 := by dsimp [ε]; field_simp
  have hQK : Q ≤ K := by
    dsimp [K]
    linarith [le_max_right 0 Q, mul_nonneg hD.le (le_max_left 0 L)]
  have hLK : D * L ≤ K := by
    dsimp [K]
    linarith [le_max_left 0 Q, mul_le_mul_of_nonneg_left (le_max_right 0 L) hD.le]
  let W := fun z : ℝ × Space n => w z.1 z.2 + ε * q z.2
  have hW : ContinuousOn W S :=
    (hw.1.mono hsub).add ((hq.continuous.comp continuous_snd).const_mul ε).continuousOn
  obtain ⟨z, hz, hzm⟩ := hS.exists_isMaxOn ⟨_, hp⟩ hW
  have hzm' : m ≤ W z := by simpa [W, hqp] using hzm hp
  have hwz : w z.1 z.2 ≤ m := hpm hz
  have hqz : 0 ≤ q z.2 := by
    apply nonneg_of_mul_nonneg_right _ he
    dsimp [W] at hzm'
    linarith
  have hqle : q z.2 ≤ Q := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hQ z.2 hz.2)
  have hqeps : ε * q z.2 ≤ m / 4 :=
    heK ▸ mul_le_mul_of_nonneg_left (hqle.trans hQK) he.le
  have hwpos : 0 < w z.1 z.2 := by
    dsimp [W] at hzm'
    linarith
  have htime : z.1 ∈ Ioo 0 T := by
    refine ⟨lt_of_le_of_ne hz.1.1 ?_, (hsub hz).1.2⟩
    intro heq
    have hh := initial_nonpos (initial_continuous hT hw) hinit z.2 hz.2
    exact (not_lt_of_ge hh) (by simpa [← heq] using hwpos)
  have hzΩ : z.2 ∈ Ω := by
    by_contra hout
    have hzf : z.2 ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hz.2, hout⟩
    have hzΓ : z.2 ∉ Γ := fun hh => (not_lt_of_ge (hΓ _ htime _ hh)) hwpos
    obtain ⟨g, hg, a, ha, hqa⟩ := hqb _ hzf hqz
    obtain ⟨b, hb, hwb⟩ := hn _ htime _ ⟨hzf, hzΓ⟩ g hg
    have hd : HasDerivWithinAt
        (fun s : ℝ => W (z.1, z.2 + s • (-(∇ g z.2)))) (b + ε * a) (Ici 0) 0 :=
      hwb.add (hqa.const_mul ε)
    have hle : b + ε * a ≤ 0 := by
      apply le_of_tendsto (right_slope hd)
      filter_upwards [inward_mem hzf hg, eventually_mem_nhdsWithin] with s hs hsp
      have hh := hzm (show (z.1, z.2 + s • (-(∇ g z.2))) ∈ S from
        ⟨hz.1, subset_closure hs⟩)
      change W (z.1, z.2 + s • (-(∇ g z.2))) ≤ W z at hh
      change 0 < s at hsp
      rw [slope_def_field, sub_zero]
      apply div_nonpos_of_nonpos_of_nonneg _ hsp.le
      simpa using sub_nonpos.mpr hh
    linarith [mul_pos he ha]
  obtain ⟨hdt, hdx⟩ := hw.2 _ htime _ hzΩ
  have htge : 0 ≤ deriv (fun s => w s z.2) z.1 := by
    apply ge_of_tendsto (left_slope hdt.hasDerivAt)
    filter_upwards [(lt_mem_nhds htime.1).filter_mono
      (show 𝓝[Iio z.1] z.1 ≤ 𝓝 z.1 from nhdsWithin_le_nhds),
      eventually_mem_nhdsWithin] with s hs hs'
    change 0 < s at hs
    change s < z.1 at hs'
    have hh := hzm (show (s,z.2) ∈ S from ⟨⟨hs.le, hs'.le.trans hz.1.2⟩, hz.2⟩)
    change w s z.2 + ε * q z.2 ≤ w z.1 z.2 + ε * q z.2 at hh
    rw [slope_def_field]
    exact div_nonneg_iff.mpr (Or.inr ⟨by linarith, sub_nonpos.mpr hs'.le⟩)
  have hqdx : ContDiffAt ℝ 2 (ε • q) z.2 := hq.contDiffAt.const_smul ε
  have hspace : IsLocalMax (w z.1 + ε • q) z.2 := by
    filter_upwards [hΩ.mem_nhds hzΩ] with y hy
    exact hzm (show (z.1,y) ∈ S from ⟨hz.1, subset_closure hy⟩)
  have hΔ := lap_nonpos (hdx.add hqdx) hspace
  change Δ (w z.1 + ε • q) z.2 ≤ 0 at hΔ
  rw [hdx.laplacian_add hqdx, InnerProductSpace.laplacian_smul ε hq.contDiffAt] at hΔ
  change Δ (w z.1) z.2 + ε * Δ q z.2 ≤ 0 at hΔ
  have hlle : -Δ q z.2 ≤ L := (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hL z.2 hz.2)
  have hleps : ε * (D * (-Δ q z.2)) ≤ m / 4 :=
    heK ▸ mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlle hD.le).trans hLK) he.le
  have hpde' := hpde _ htime _ hzΩ hwpos
  change m ≤ w z.1 z.2 + ε * q z.2 at hzm'
  have hh : D * Δ (w z.1) z.2 ≤ ε * (D * (-Δ q z.2)) := calc
    _ ≤ D * (-(ε * Δ q z.2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hΔ]) hD.le
    _ = _ := by ring
  linarith only [hh, hleps, hpde', htge, hzm', hqeps, hm]

private lemma compare {Ω Γ : Set (Space n)} {T D C : ℝ} {c u v : ℝ → Space n → ℝ}
    (hΩ : IsOpen Ω) (hcomp : IsCompact (closure Ω)) (hbd : HasC1Boundary Ω)
    (hT : 0 < T) (hD : 0 < D)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C)
    (hu : ClassicalOn T Ω u) (hv : ClassicalOn T Ω v)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      parabolicOperator D c u t x ≤ parabolicOperator D c v t x)
    (hn : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω \ Γ, ∀ g, LocalDefiningFunction Ω x g →
      ∃ a b : ℝ, b ≤ a ∧ InwardDerivative (u t) x g a ∧ InwardDerivative (v t) x g b)
    (hΓ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hinit : ∀ x ∈ Ω, u 0 x ≤ v 0 x) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  let k := -(C + 1)
  let A := fun t => Real.exp (k * t)
  let w := fun t x => A t * (u t x - v t x)
  have hA (t : ℝ) : HasDerivAt A (A t * k) t := by
    exact ((hasDerivAt_id t).const_mul k).exp.congr_deriv (by simp [A])
  have hw : ClassicalOn T Ω w := by
    constructor
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn.mul
        (hu.1.sub hv.1))
    · intro t ht x hx
      obtain ⟨hud, hux⟩ := hu.2 t ht x hx
      obtain ⟨hvd, hvx⟩ := hv.2 t ht x hx
      exact ⟨(hA t).differentiableAt.mul (hud.sub hvd), (hux.sub hvx).const_smul (A t)⟩
  have hwop : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, 0 < w t x →
      deriv (fun s => w s x) t - D * Δ (w t) x ≤ -w t x := by
    intro t ht x hx hwpos
    obtain ⟨hud, hux⟩ := hu.2 t ht x hx
    obtain ⟨hvd, hvx⟩ := hv.2 t ht x hx
    have hdt : HasDerivAt (fun s => w s x)
        ((A t * k) * (u t x - v t x) + A t *
          (deriv (fun s => u s x) t - deriv (fun s => v s x) t)) t :=
      (hA t).mul (hud.hasDerivAt.sub hvd.hasDerivAt)
    have hdx : Δ (w t) x = A t * (Δ (u t) x - Δ (v t) x) := by
      change Δ (A t • (fun y => u t y - v t y)) x = _
      rw [InnerProductSpace.laplacian_smul _ (hux.sub hvx)]
      change A t * Δ (u t - v t) x = _
      rw [hux.laplacian_sub hvx]
    have h := hpde t ht x hx
    unfold parabolicOperator at h
    have hbase : deriv (fun s => u s x) t - deriv (fun s => v s x) t -
        D * (Δ (u t) x - Δ (v t) x) - c t x * (u t x - v t x) ≤ 0 := by
      linarith
    have hcoef : c t x + k + 1 ≤ 0 := by
      dsimp [k]
      linarith [(le_abs_self (c t x)).trans (hc t ht x hx)]
    rw [hdt.deriv, hdx]
    change _ ≤ -(A t * (u t x - v t x))
    calc
      _ = A t * (deriv (fun s => u s x) t - deriv (fun s => v s x) t -
        D * (Δ (u t) x - Δ (v t) x) - c t x * (u t x - v t x)) +
        (c t x + k + 1) * w t x - A t * (u t x - v t x) := by dsimp [w]; ring
      _ ≤ _ := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k*t)).le hbase,
          mul_nonpos_of_nonpos_of_nonneg hcoef hwpos.le]
  have hwn : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω \ Γ, ∀ g, LocalDefiningFunction Ω x g →
      ∃ a : ℝ, 0 ≤ a ∧ InwardDerivative (w t) x g a := by
    intro t ht x hx g hg
    obtain ⟨a,b,hab,ha,hb⟩ := hn t ht x hx g hg
    exact ⟨A t * (a-b), mul_nonneg (Real.exp_pos (k*t)).le (sub_nonneg.mpr hab),
      (ha.sub hb).const_mul (A t)⟩
  have hwΓ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Γ, w t x ≤ 0 :=
    fun t ht x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hΓ t ht x hx))
  have hwi : ∀ x ∈ Ω, w 0 x ≤ 0 :=
    fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hinit x hx))
  intro t ht x hx
  have h := max_principle hΩ hcomp hbd hT hD hw hwop hwn hwΓ hwi t ht x hx
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (Real.exp_pos (k*t)))

private noncomputable def profile (M k t : ℝ) (_ : Space n) : ℝ :=
  M * Real.exp (k * t)

private lemma profile_deriv (M k t : ℝ) (x : Space n) :
    HasDerivAt (fun s => profile M k s x) (M * Real.exp (k * t) * k) t := by
  exact (((hasDerivAt_id t).const_mul k).exp.const_mul M).congr_deriv (by simp; ring)

private lemma profile_classical {Ω : Set (Space n)} {T : ℝ} (M k : ℝ) :
    ClassicalOn T Ω (profile M k) := by
  refine ⟨?_, fun t _ x _ => ⟨(profile_deriv M k t x).differentiableAt, contDiffAt_const⟩⟩
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).continuousOn

private lemma profile_inward {x : Space n} {g : Space n → ℝ} (M k t : ℝ) :
    InwardDerivative (profile M k t) x g 0 :=
  (hasDerivAt_const (0 : ℝ) (M * Real.exp (k * t))).hasDerivWithinAt

private lemma profile_operator (M k D t : ℝ) (c : ℝ → Space n → ℝ) (x : Space n) :
    parabolicOperator D c (profile M k) t x = (k - c t x) * profile M k t x := by
  unfold parabolicOperator
  rw [(profile_deriv M k t x).deriv]
  have h : Δ (profile M k t : Space n → ℝ) x = 0 := by
    exact congrFun (InnerProductSpace.laplacian_const (c := M * Real.exp (k * t))) x
  rw [h]
  dsimp [profile]
  ring

private lemma compare_homogeneous {Ω : Set (Space n)} {T D C : ℝ} {c u v : ℝ → Space n → ℝ}
    (hΩ : IsOpen Ω) (hcomp : IsCompact (closure Ω)) (hbd : HasC1Boundary Ω)
    (hT : 0 < T) (hD : 0 < D) (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C)
    (hu : ClassicalOn T Ω u) (hv : ClassicalOn T Ω v)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      parabolicOperator D c u t x ≤ parabolicOperator D c v t x)
    (huN : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ∀ g, LocalDefiningFunction Ω x g →
      InwardDerivative (u t) x g 0)
    (hvN : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ∀ g, LocalDefiningFunction Ω x g →
      InwardDerivative (v t) x g 0)
    (hinit : ∀ x ∈ Ω, u 0 x ≤ v 0 x) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x :=
  compare (Γ := ∅) hΩ hcomp hbd hT hD hc hu hv hpde
    (fun t ht x hx g hg => ⟨0, 0, le_rfl, huN t ht x hx.1 g hg, hvN t ht x hx.1 g hg⟩)
    (fun _ _ _ hx => hx.elim) hinit

end OMA.Mo341772

open Set OMA.S_mo_341772 OMA.Mo341772

theorem OMA.solution : type_of% @OMA.S_mo_341772.main := by
  intro n Ω T D C c hΩ hb hbd hT hD hC hc
  have hcomp := hb.isCompact_closure
  refine ⟨?_, ?_⟩
  · intro Γ u v _ hu hv hop hn hΓ hi
    exact compare hΩ hcomp hbd hT hD hc hu hv hop hn hΓ hi
  intro ρ hρ
  have cmp {u v : ℝ → Space n → ℝ} := @compare_homogeneous n Ω T D C c u v
  refine ⟨?_, ?_⟩
  · intro u v hu hv t ht x hx
    have hu' := cmp hΩ hcomp hbd hT hD hc hu.1 hv.1
      (fun t ht x hx => by rw [hu.2.1 t ht x hx, hv.2.1 t ht x hx])
      hu.2.2.1 hv.2.2.1 (fun y hy => by rw [hu.2.2.2 y hy, hv.2.2.2 y hy])
    have hv' := cmp hΩ hcomp hbd hT hD hc hv.1 hu.1
      (fun t ht x hx => by rw [hu.2.1 t ht x hx, hv.2.1 t ht x hx])
      hv.2.2.1 hu.2.2.1 (fun y hy => by rw [hu.2.2.2 y hy, hv.2.2.2 y hy])
    exact le_antisymm (hu' t ht x hx) (hv' t ht x hx)
  intro u hu
  have hlow : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x := by
    have h := cmp hΩ hcomp hbd hT hD hc (profile_classical 0 0) hu.1
      (fun t ht x hx => by rw [profile_operator, hu.2.1 t ht x hx]; simp [profile])
      (fun _ _ _ _ _ _ => profile_inward 0 0 _) hu.2.2.1
      (fun y hy => by simpa [profile, hu.2.2.2 y hy] using (hρ y hy).le)
    simpa [profile] using h
  have hbounds (M : ℝ) (hM : 0 ≤ M) (hMr : ∀ x ∈ Ω, ρ x ≤ M) :
      ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x ∧ u t x ≤ M * Real.exp (C * t) := by
    have h := cmp hΩ hcomp hbd hT hD hc hu.1 (profile_classical M C)
      (fun t ht x hx => by
        rw [profile_operator, hu.2.1 t ht x hx]
        exact mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (hc t ht x hx)))
          (mul_nonneg hM (Real.exp_pos _).le))
      hu.2.2.1 (fun _ _ _ _ _ _ => profile_inward M C _)
      (fun y hy => by simpa [profile, hu.2.2.2 y hy] using hMr y hy)
    exact fun t ht x hx => ⟨hlow t ht x hx, h t ht x hx⟩
  refine ⟨hbounds, ?_⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (initial_continuous hT hu.1)
  have hMr : ∀ x ∈ Ω, ρ x ≤ max 0 M := by
    intro x hx
    have h := hM x (subset_closure hx)
    rw [hu.2.2.2 x hx, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_right 0 M))
  refine ⟨max 0 M * Real.exp (C * T), mul_nonneg (le_max_left 0 M) (Real.exp_pos _).le, ?_⟩
  intro t ht x hx
  obtain ⟨hn, hupp⟩ := hbounds (max 0 M) (le_max_left 0 M) hMr t ht x hx
  rw [abs_of_nonneg hn]
  exact hupp.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hC)) (le_max_left 0 M))
