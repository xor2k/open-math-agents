import OMAStatements.S_mo_187548

open Filter Metric Set Complex InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Laplacian ComplexConjugate
open OMA.S_mo_187548
namespace OMA_Helpers


noncomputable section


lemma d2 {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (v : ℂ) :
    iteratedFDeriv ℝ 2 f x ![v,v] =
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  let l := fun t : ℝ => x + t • v
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have he : l 0 = x := by simp [l]
  have h : deriv (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) v := by
    have ht : Tendsto l (𝓝 0) (𝓝 x) := he ▸ (dl 0).continuousAt
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t ht'
    exact ((ht'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  rw [h.deriv_eq, iteratedFDeriv_two_apply]
  have hh : DifferentiableAt ℝ (fderiv ℝ f) (l 0) := by
    rw [he]
    exact (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd := (hh.hasFDerivAt.comp_hasDerivAt 0 (dl 0)).clm_apply (hasDerivAt_const _ v)
  simpa [he,Function.comp_def] using hd.deriv.symm

lemma maxlap {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  have hh (v : ℂ) : iteratedFDeriv ℝ 2 f x ![v,v] ≤ 0 := by
    rw [d2 hf]
    let g := fun t : ℝ => f (x + t • v)
    have h : IsLocalMax g 0 := by
      have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
      simpa [IsLocalMax, IsMaxFilter, g] using ht.eventually hm
    by_contra! hpos
    have hc : ContinuousAt g 0 := by
      apply ContinuousAt.comp (f := fun t : ℝ => x + t • v) (g := f)
      · simpa using hf.continuousAt
      · fun_prop
    have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
    have he : g =ᶠ[𝓝 0] fun _ => g 0 := by
      filter_upwards [h,hmin] with t ht ht' using le_antisymm ht ht'
    change 0 < deriv (deriv g) 0 at hpos
    rw [he.deriv.deriv_eq] at hpos
    simp at hpos
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  exact add_nonpos (hh _) (hh _)


def Q (c : ℂ) (a : ℝ) (z : ℂ) := a * ‖z-c‖^2

lemma qdiff (c : ℂ) (a : ℝ) (x : ℂ) : ContDiffAt ℝ 2 (Q c a) x :=
  contDiffAt_const.mul (ContDiffAt.norm_sq (𝕜 := ℂ) (contDiffAt_id.sub contDiffAt_const))

lemma qlap (c : ℂ) (a : ℝ) (x : ℂ) : Δ (Q c a) x = 4*a := by
  have hh (v : ℂ) (hv : ‖v‖ = 1) : iteratedFDeriv ℝ 2 (Q c a) x ![v,v] = a*2 := by
    rw [d2 (qdiff _ _ _)]
    let b := inner ℝ (x-c) v
    have he : (fun t : ℝ => Q c a (x + t • v)) =
        fun t => a * (‖x-c‖^2 + 2 * b * t + t^2) := by
      ext t
      simp only [Q,show x + t • v - c = x-c + t • v by abel,
        norm_add_sq_real,real_inner_smul_right,norm_smul,hv,Real.norm_eq_abs,mul_one,sq_abs,b]
      ring
    have hd : deriv (fun t : ℝ => a * (‖x-c‖^2 + 2 * b * t + t^2)) =
        fun t => a * (2*b + 2*t) := by
      ext t
      simpa using ((((hasDerivAt_id' t).const_mul (2*b)).const_add (‖x-c‖^2)).add
        ((hasDerivAt_id' t).pow 2) |>.const_mul a).deriv
    rw [he,hd]
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add (2*b)).const_mul a).deriv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [hh 1 norm_one,hh I norm_I]
  ring


def alg (c : ℂ) (r : ℝ) : Subalgebra ℝ C(↥(sphere c r), ℝ) where
  carrier := {f | ∀ g : ℂ → ℂ, Differentiable ℂ g → ∃ h : ℂ → ℂ,
    Differentiable ℂ h ∧ ∀ z : ↥(sphere c r), (h z).re = f z * (g z).re}
  zero_mem' := fun g _ => ⟨fun _ => 0, differentiable_const _, by simp⟩
  one_mem' := fun g hg => ⟨g, hg, by simp⟩
  add_mem' := by
    intro f k hf hk g hg
    obtain ⟨u,hu,eu⟩ := hf g hg
    obtain ⟨v,hv,ev⟩ := hk g hg
    exact ⟨_,hu.add hv,fun z => by simp [eu,ev,add_mul]⟩
  mul_mem' := by
    intro f k hf hk g hg
    obtain ⟨v,hv,ev⟩ := hk g hg
    obtain ⟨u,hu,eu⟩ := hf v hv
    exact ⟨u,hu,fun z => by simp [eu,ev,mul_assoc]⟩
  algebraMap_mem' := by
    intro a g hg
    exact ⟨_,(differentiable_const (a : ℂ)).mul hg,fun z => by
      change ((a : ℂ) * g z).re = a * _
      simp⟩

lemma coord (c a : ℂ) (r : ℝ) :
    (⟨fun z => (a * ((z : ℂ) - c)).re, by fun_prop⟩ : C(↥(sphere c r), ℝ)) ∈ alg c r := by
  intro g hg
  have hd : Differentiable ℂ (dslope g c) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)
  refine ⟨fun z => (a * (z-c) * g z + conj a * (r:ℂ)^2 * dslope g c z +
      a * (z-c) * conj (g c)) / 2, by fun_prop, ?_⟩
  intro z
  have hh : ((r : ℂ)^2) = conj ((z : ℂ)-c) * (z-c) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq, ← dist_eq_norm,
      mem_sphere.mp z.property, ofReal_pow]
  dsimp only
  rw [hh]
  have h := sub_smul_dslope g c (z : ℂ)
  rw [smul_eq_mul] at h
  rw [show conj a * (conj ((z : ℂ)-c) * (z-c)) * dslope g c z =
      conj (a * ((z : ℂ)-c)) * (g z-g c) by rw [← h,map_mul]; ring]
  change _ = (a * ((z : ℂ)-c)).re * _
  generalize a * ((z : ℂ)-c) = b
  simp [Complex.div_re]
  <;> ring

lemma approx (c : ℂ) (r : ℝ) (w : ℂ → ℝ) (hw : ContinuousOn w (sphere c r)) :
    ∃ h : ℂ → ℝ, (∀ z, HarmonicAt h z) ∧ ∀ z ∈ sphere c r, |w z - h z| < 1 := by
  letI : CompactSpace ↥(sphere c r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hs : (alg c r).SeparatesPoints := by
    intro x y hxy
    by_contra! h
    have hh (a : ℂ) : (a * ((x : ℂ)-c)).re = (a * ((y : ℂ)-c)).re :=
      h _ ⟨_,coord c a r,rfl⟩
    apply hxy
    apply Subtype.ext
    have h1 := hh 1
    have h2 := hh I
    simp at h1 h2
    exact Complex.ext (by linarith) (by linarith)
  let f : C(↥(sphere c r), ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp hw⟩
  have hh : f ∈ (alg c r).topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
    trivial
  obtain ⟨k,hk,hkf⟩ := Metric.mem_closure_iff.mp hh 1 one_pos
  obtain ⟨g,hg,eg⟩ := hk (fun _ => 1) (differentiable_const _)
  refine ⟨fun z => (g z).re, fun z => (hg.analyticAt z).harmonicAt_re, ?_⟩
  intro z hz
  have e := eg ⟨z,hz⟩
  simp only [one_re,mul_one] at e
  dsimp only
  rw [e, ← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist (⟨z,hz⟩ : ↥(sphere c r))).trans_lt hkf


lemma poiss {c y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y c ≤ r/2)
    {h : ℂ → ℝ} (hh : ∀ z, HarmonicAt h z) (hn : ∀ z ∈ sphere c r, h z ≤ 0) :
    4 * h c ≤ h y := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun z => (hh z).1.continuousAt
  have hm : HarmonicOnNhd h (closedBall c r) := fun z _ => hh z
  have ha : HarmonicOnNhd h (closedBall c |r|) := fun z _ => hh z
  have hdist (z : ℂ) (hz : z ∈ sphere c |r|) : r/2 ≤ ‖z-c-(y-c)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    have h1 := mem_sphere.mp hz
    rw [abs_of_pos hr] at h1
    linarith [dist_triangle z y c]
  have hi : CircleIntegrable (poissonKernel c y • h) c r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    rw [← abs_of_pos hr] at hz
    apply ContinuousWithinAt.smul _ hc.continuousWithinAt
    unfold poissonKernel
    exact ContinuousWithinAt.div (by fun_prop) (by fun_prop)
      (pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (by positivity) (hdist z hz))))
  have hi' : CircleIntegrable ((4 : ℝ) • h) c r :=
    ContinuousOn.circleIntegrable hr.le (show Continuous (fun z => (4 : ℝ) * h z) from continuous_const.mul hc).continuousOn
  have he := Real.circleAverage_mono hi' hi (by
    intro z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    have hd := hdist z hz
    rw [abs_of_pos hr] at hz
    apply mul_le_mul_of_nonpos_right _ (hn z hz)
    rw [poissonKernel_def, ← dist_eq_norm z c,mem_sphere.mp hz]
    apply (div_le_iff₀ (by exact pow_pos (by linarith) 2)).mpr
    nlinarith [sq_nonneg ‖y-c‖])
  rw [Real.circleAverage_smul,ha.circleAverage_eq,
    hm.circleAverage_poissonKernel_smul (mem_ball.mpr (by linarith : dist y c < r))] at he
  exact he


lemma ballMP {c : ℂ} {r : ℝ} {f : ℂ → ℝ} {B : ℝ}
    (hf : ∀ z ∈ closedBall c r, ContDiffAt ℝ 2 f z)
    (hp : ∀ z ∈ closedBall c r, B < f z → 0 < Δ f z)
    (hb : ∀ z ∈ sphere c r, f z ≤ B) :
    ∀ z ∈ closedBall c r, f z ≤ B := by
  intro z hz
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall c r).exists_isMaxOn
    ⟨z,hz⟩ (f := f) fun y hy => (hf y hy).continuousAt.continuousWithinAt
  apply (hm hz).trans
  rcases (mem_closedBall.mp hx).eq_or_lt with he|hl
  · exact hb x (mem_sphere.mpr he)
  by_contra! h
  exact (hp x hx h).not_ge (maxlap (hf x hx) (hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hl)) ball_subset_closedBall)))


lemma step {w : ℂ → ℝ} {M r : ℝ} {x y : ℂ} (hr : 0 < r) (hM : 0 < M)
    (hy : dist y x ≤ r/2)
    (hw : ∀ z ∈ closedBall x r, ContDiffAt ℝ 2 w z ∧ w z ≤ 0 ∧
      0 < Δ w z ∧ Δ w z * r^2 ≤ M) :
    4*w x - (8+M) ≤ w y := by
  obtain ⟨h,hh,he⟩ := approx x r (fun z => w z - 1) (fun z hz =>
    ((hw z (sphere_subset_closedBall hz)).1.continuousAt.sub continuousAt_const).continuousWithinAt)
  have hn (z : ℂ) (hz : z ∈ sphere x r) : h z ≤ w z := by
    have := (abs_lt.mp (he z hz)).1
    linarith
  have hp := poiss hr hy hh (fun z hz =>
    (hn z hz).trans (hw z (sphere_subset_closedBall hz)).2.1)
  have hu : w x - h x ≤ 2 := by
    refine ballMP (f := w - h) (fun z hz => (hw z hz).1.sub (hh z).1) ?_ ?_
      x (mem_closedBall_self hr.le)
    · intro z hz _
      rw [(hw z hz).1.laplacian_sub (hh z).1,(hh z).2.self_of_nhds,Pi.zero_apply,sub_zero]
      exact (hw z hz).2.2.1
    · intro z hz
      have := (abs_lt.mp (he z hz)).2
      dsimp at this ⊢
      linarith
  let a := M / r^2
  have ha : 0 < a := by unfold a; positivity
  have eq : a * r^2 = M := div_mul_cancel₀ _ (by positivity)
  have hl : h y + Q x a y - w y ≤ M := by
    refine ballMP (f := h + Q x a - w)
      (fun z hz => ((hh z).1.add (qdiff _ _ _)).sub (hw z hz).1) ?_ ?_
      y (mem_closedBall.mpr (by linarith))
    · intro z hz _
      have hs : ContDiffAt ℝ 2 (h + Q x a) z := (hh z).1.add (qdiff x a z)
      rw [hs.laplacian_sub (hw z hz).1,
        (hh z).1.laplacian_add (qdiff x a z),(hh z).2.self_of_nhds,Pi.zero_apply,qlap]
      have hle : Δ w z ≤ a := (le_div_iff₀ (by positivity)).mpr (hw z hz).2.2.2
      linarith
    · intro z hz
      simp only [Pi.sub_apply,Pi.add_apply,Q,← dist_eq_norm,mem_sphere.mp hz,eq]
      linarith [hn z hz]
  have hq : 0 ≤ Q x a y := mul_nonneg ha.le (sq_nonneg _)
  linarith


lemma chain {w : ℂ → ℝ} {M D : ℝ} (hM : 0 < M) (z : ℂ) (hz : 0 < ‖z‖) (hD : ‖z‖ < D/2)
    (hw : ∀ p : ℂ, 0 < ‖p‖ → ‖p‖ < D →
      ContDiffAt ℝ 2 w p ∧ w p ≤ 0 ∧ 0 < Δ w p ∧ Δ w p * ‖p‖^2 ≤ M) :
    (4:ℝ)^32 * (w ‖z‖ - (8+M)) ≤ w z := by
  let a := arg z / 32
  let p := fun n : ℕ => (‖z‖ : ℂ) * exp (((n:ℝ)*a : ℝ) * I)
  have hn (n : ℕ) : ‖p n‖ = ‖z‖ := by
    unfold p
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  have hs (n : ℕ) : dist (p (n+1)) (p n) ≤ ‖z‖/2/2 := by
    have he : p (n+1) = p n * exp ((a:ℂ)*I) := by
      unfold p
      push_cast
      rw [add_mul,one_mul,add_mul,exp_add]
      ring
    rw [dist_eq_norm,he,← mul_sub_one,norm_mul,hn]
    have h := Complex.norm_exp_sub_one_le (x := (a:ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    have ha : |a| ≤ 1/8 := by
      unfold a
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]
      linarith [abs_arg_le_pi z,Real.pi_lt_four]
    have hb := h (by linarith)
    nlinarith
  have hh (n : ℕ) : (4:ℝ)^n * (w ‖z‖ - (8+M)) ≤ w (p n) - (8+M) := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      have h := step (w := w) (half_pos hz) hM (hs n) (by
        intro y hy
        have h1 := mem_closedBall.mp hy
        have h2 := dist_triangle y (p n) 0
        have h3 := dist_triangle (p n) y 0
        rw [dist_comm (p n) y] at h3
        simp only [dist_zero_right,hn] at h2 h3
        have hl : ‖z‖/2 ≤ ‖y‖ := by linarith
        obtain ⟨hc,hu,hp,hb⟩ := hw y (by linarith) (by linarith)
        exact ⟨hc,hu,hp,(mul_le_mul_of_nonneg_left (by nlinarith : (‖z‖/2)^2 ≤ ‖y‖^2)
          hp.le).trans hb⟩)
      rw [pow_succ]
      linarith
  have he : p 32 = z := by
    unfold p a
    norm_num
    rw [show (32:ℂ) * (↑(arg z) / 32) = ↑(arg z) by ring, norm_mul_exp_arg_mul_I]
  have h := hh 32
  rw [he] at h
  linarith


lemma lap_eq {u : ℂ → ℝ} {z : ℂ} :
    Δ u z = -gaussCurvature u z * Real.exp (2*u z) := by
  unfold gaussCurvature
  rw [Real.exp_neg]
  field_simp

lemma local_est {u : ℂ → ℝ} {x : ℂ} {t k : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hc : ∀ y ∈ closedBall x t, ContDiffAt ℝ 2 u y)
    (hl : ∀ y ∈ closedBall x t, k * Real.exp (2*u y) ≤ Δ u y)
    (hu : ∀ y ∈ closedBall x t, Real.exp (u y) ≤ 2 * Real.exp (u x)) :
    k * (t * Real.exp (u x))^2 ≤ 4 := by
  let a := 1/t^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x t).exists_isMaxOn
    ⟨x,mem_closedBall_self ht.le⟩ (f := u - Q x a) fun y hy =>
      ((hc y hy).sub (qdiff _ _ _)).continuousAt.continuousWithinAt
  have h : u x ≤ u z - a * ‖z-x‖^2 := by
    simpa [Q] using (show (u-Q x a) x ≤ (u-Q x a) z from hm (mem_closedBall_self ht.le))
  have hi : dist z x < t := by
    refine (mem_closedBall.mp hz).lt_of_ne ?_
    intro e
    rw [← dist_eq_norm,e,show a*t^2 = 1 from div_mul_cancel₀ _ (by positivity)] at h
    have h1 := Real.exp_le_exp.mpr (show 1 + u x ≤ u z by linarith)
    rw [Real.exp_add] at h1
    exact (mul_lt_mul_of_pos_right (show 2 < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_pos (u x))).not_ge (h1.trans (hu z hz))
  have hs : ContDiffAt ℝ 2 (u-Q x a) z := (hc z hz).sub (qdiff _ _ _)
  have he := maxlap hs (hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hi)) ball_subset_closedBall))
  rw [(hc z hz).laplacian_sub (qdiff _ _ _),qlap] at he
  have hh := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show 2*u x ≤ 2*u z by nlinarith [mul_nonneg ha.le (sq_nonneg ‖z-x‖)])) hk.le).trans
      ((hl z hz).trans (sub_nonpos.mp he))
  rw [two_mul,Real.exp_add,← sq] at hh
  unfold a at hh
  field_simp at hh
  nlinarith


lemma upper {u : ℂ → ℝ} (hu : CompletePinchedGerm u) :
    ∃ C D : ℝ, 0 < D ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < D → u z + Real.log ‖z‖ ≤ C := by
  obtain ⟨R,hR,hc,_,a,b,_,hb,hk⟩ := hu
  let k := -b
  have hk0 : 0 < k := neg_pos.mpr hb
  refine ⟨Real.log (4 * (4 / k + 1)), R / 2, by positivity, ?_⟩
  intro z hz hz'
  let r := ‖z‖ / 2
  have hr : 0 < r := by unfold r; positivity
  have hsub : closedBall z r ⊆ ball (0 : ℂ) R \ {0} := by
    intro y hy
    have hh := mem_closedBall.mp hy
    unfold r at hh
    constructor
    · rw [mem_ball,dist_zero_right]
      have h := dist_triangle y z 0
      rw [dist_zero_right,dist_zero_right] at h
      linarith
    · intro he
      change y = 0 at he
      rw [he,dist_zero_left] at hh
      linarith
  have hcu (y : ℂ) (hy : y ∈ closedBall z r) : ContDiffAt ℝ 2 u y :=
    (hc.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hsub hy))).of_le (by decide)
  let f := fun y => (r - dist y z) * Real.exp (u y)
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z,mem_closedBall_self hr.le⟩ (f := f) (by
      intro y hy
      exact ((continuousAt_const.sub (continuousAt_id.dist continuousAt_const)).mul
        (hcu y hy).continuousAt.rexp).continuousWithinAt)
  have he : f z ≤ f x := hm (mem_closedBall_self hr.le)
  simp only [f,dist_self,sub_zero] at he
  let t := (r - dist x z) / 2
  have ht : 0 < t := by
    have hh := (mul_pos hr (Real.exp_pos _)).trans_le he
    exact half_pos (pos_of_mul_pos_left hh (Real.exp_pos _).le)
  have hdist (y : ℂ) (hy : y ∈ closedBall x t) : t ≤ r - dist y z := by
    have h1 := mem_closedBall.mp hy
    unfold t at *
    linarith [dist_triangle y x z]
  have hs : closedBall x t ⊆ closedBall z r :=
    fun y hy => mem_closedBall.mpr (by linarith [hdist y hy])
  have hl := local_est ht hk0 (fun y hy => hcu y (hs hy)) (by
    intro y hy
    rw [lap_eq]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hk y (hsub (hs hy))).2) (Real.exp_pos _).le)
    (by
      intro y hy
      apply le_of_mul_le_mul_left _ ht
      have hh : f y ≤ f x := hm (hs hy)
      exact (mul_le_mul_of_nonneg_right (hdist y hy) (Real.exp_pos _).le).trans
        (hh.trans (by unfold f t; exact le_of_eq (by ring))))
  have hbound : t * Real.exp (u x) ≤ 4 / k + 1 := by
    have h1 := (le_div_iff₀ hk0).mpr (show (t * Real.exp (u x))^2 * k ≤ 4 by rwa [mul_comm])
    nlinarith [sq_nonneg (t * Real.exp (u x) - 1)]
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hz, Real.exp_log (by positivity)]
  unfold t at hbound
  unfold r at he hbound
  nlinarith


lemma ray {v : ℂ → ℝ} (hv : CompletePinchedGerm v) (ε d : ℝ) (he : 0 < ε) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ r < d ∧ 0 ≤ v r + (1 - ε) * Real.log r := by
  obtain ⟨R,hR,hc,hm,_⟩ := hv
  by_contra! h
  let p : ℝ → ℂ := fun a => (Real.exp (-a) : ℝ)
  have ht : Tendsto p atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [p, Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
    · exact Eventually.of_forall fun x => by simp [p, Real.exp_ne_zero]
  obtain ⟨a,ha⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (lt_min hR hd))).exists
  have hp (s : ℝ) (hs : a ≤ s) :
      p s ∈ ball (0 : ℂ) R \ {0} ∧ Real.exp (-s) < d := by
    have hh := (Real.exp_le_exp.mpr (neg_le_neg hs)).trans_lt ha
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
    refine ⟨⟨?_, by simp [p]⟩, h2⟩
    rw [mem_ball, dist_zero_right]
    change ‖((Real.exp (-s) : ℝ) : ℂ)‖ < R
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let M := Real.exp (ε * -a) / ε
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
    (ht.eventually (hm _ (hp a le_rfl).1 (M + 1)))).exists
  let s := fun t : ℝ => a + t * (b - a)
  let γ : ℝ → ℂ := fun t => p (s t)
  have hs (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : a ≤ s t :=
    le_add_of_nonneg_right (mul_nonneg h.1 (sub_nonneg.mpr hb))
  have hmap : MapsTo γ (Icc 0 1) (ball (0 : ℂ) R \ {0}) :=
    fun t h => (hp _ (hs t h)).1
  have hγ : ContDiff ℝ 1 γ := by
    exact Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ 1 (fun t => Real.exp (-s t)) by unfold s; fun_prop)
  have low := hb' γ hγ hmap (by simp [γ,s]) (by simp [γ,s])
  have ds (t : ℝ) : HasDerivAt (fun t => -s t) (-(b-a)) t := by
    have ht' : HasDerivAt s (b-a) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a
    exact ht'.neg
  let g := fun t : ℝ => Real.exp (ε * -s t) * (b-a)
  have ig : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (show Continuous g by unfold g s; fun_prop).intervalIntegrable _ _
  have top : (∫ t in (0 : ℝ)..1, g t) ≤ M := by
    let F := fun t : ℝ => -Real.exp (ε * -s t) / ε
    have dF (t : ℝ) : HasDerivAt F (g t) t := by
      have hh := (((ds t).const_mul ε).exp.neg.div_const ε)
      have ee : g t = -(Real.exp (ε * -s t) * (ε * -(b-a))) / ε := by
        unfold g
        field_simp
        <;> ring
      rw [ee]
      exact hh
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t) ig]
    have hF : F 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (Real.exp_pos _).le) he.le
    have h0 : F 0 = -M := by simp [F, s, M, neg_div]
    linarith
  have hi : IntervalIntegrable (fun t => Real.exp (v (γ t)) * ‖deriv γ t‖)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ((hc.continuousOn.comp hγ.continuous.continuousOn hmap).rexp).mul
      (hγ.continuous_deriv le_rfl).norm.continuousOn
  have hi' : curveLength v γ ≤ M := by
    apply le_trans _ top
    apply intervalIntegral.integral_mono_on zero_le_one hi ig
    intro t ht
    have h1 := h _ (Real.exp_pos _) (hp _ (hs t ht)).2
    rw [Real.log_exp] at h1
    have h2 : v (γ t) + -s t ≤ ε * -s t := by
      unfold γ p
      linarith
    have dγ : deriv γ t = ((Real.exp (-s t) * -(b-a) : ℝ) : ℂ) :=
      (ds t).exp.ofReal_comp.deriv
    unfold g
    rw [dγ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr hb), ← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (sub_nonneg.mpr hb)
  linarith


lemma circle {v : ℂ → ℝ} (hv : CompletePinchedGerm v) :
    ∃ A B D : ℝ, 0 < A ∧ 0 < D ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < D →
      A * (v ‖z‖ + Real.log ‖z‖) - B ≤ v z + Real.log ‖z‖ := by
  obtain ⟨C,E,hE,hc⟩ := upper hv
  obtain ⟨R,hR,hs,_,a,b,hab,hb,hk⟩ := hv
  let w : ℂ → ℝ := fun z => v z + (Real.log ‖z‖ - C)
  have ha : 0 < -a := by linarith
  let M := -a * Real.exp (2*C)
  have hh' : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < min R E →
      ContDiffAt ℝ 2 w z ∧ w z ≤ 0 ∧ 0 < Δ w z ∧ Δ w z * ‖z‖ ^ 2 ≤ M := by
    intro z hz hze
    obtain ⟨hr,he⟩ := lt_min_iff.mp hze
    have hm : z ∈ ball (0 : ℂ) R \ {0} := by simp [hr,norm_pos_iff.mp hz]
    have hv' : ContDiffAt ℝ 2 v z :=
      (hs.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hm)).of_le (by decide)
    have hl : HarmonicAt (fun y : ℂ => Real.log ‖y‖ - C) z :=
      (analyticAt_id.harmonicAt_log_norm (norm_pos_iff.mp hz)).sub (harmonicAt_const C)
    have hw : Δ w z = -gaussCurvature v z * Real.exp (2 * v z) := by
      change Δ (v + (fun y : ℂ => Real.log ‖y‖ - C)) z = _
      rw [hv'.laplacian_add hl.1, hl.2.self_of_nhds, Pi.zero_apply, add_zero, lap_eq]
    have hl' := hc z hz he
    obtain ⟨h1,h2⟩ := hk z hm
    refine ⟨hv'.add hl.1, by unfold w; linarith, ?_, ?_⟩
    · rw [hw]
      exact mul_pos (by linarith) (Real.exp_pos _)
    · rw [hw, mul_assoc]
      apply mul_le_mul (neg_le_neg h1) _ (by positivity) ha.le
      have hh'' := Real.exp_le_exp.mpr (show 2*v z + (Real.log ‖z‖ + Real.log ‖z‖) ≤ 2*C by linarith)
      rwa [Real.exp_add,Real.exp_add,Real.exp_log hz,← sq] at hh''
  let A := (4:ℝ)^32
  refine ⟨A,A*(C+(8+M))-C,min R E / 2,by unfold A; positivity,half_pos (lt_min hR hE),?_⟩
  intro z hz hzd
  have h1 := chain (by unfold M; positivity : 0 < M) z hz hzd hh'
  unfold w at h1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz] at h1
  unfold A
  linarith

def Recurs (f : ℂ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℝ, 0 < d → ∃ r : ℝ, 0 < r ∧ r < d ∧
    ∀ z : ℂ, ‖z‖ = r → f z + ε * Real.log r ≤ 0

lemma recur {u v : ℂ → ℝ} (hu : CompletePinchedGerm u) (hv : CompletePinchedGerm v) :
    Recurs (u - v) := by
  obtain ⟨A,B,D,hA,hD,h⟩ := circle hv
  obtain ⟨C,E,hE,hc⟩ := upper hu
  intro ε he d hd
  let L := -(C+B) / (ε/2)
  obtain ⟨r, hr,hr',hh'⟩ := ray hv (ε / 2 / A) (min (min d D) (min E (Real.exp L)))
    (by positivity) (by positivity)
  simp only [lt_min_iff] at hr'
  refine ⟨r, hr,hr'.1.1, ?_⟩
  intro z hz
  have hp := h z (by rwa [hz]) (by rw [hz]; exact hr'.1.2)
  have hc' := hc z (by rwa [hz]) (by rw [hz]; exact hr'.2.1)
  have hl := (lt_div_iff₀ (show 0 < ε/2 by positivity)).mp
    (Real.log_lt_iff_lt_exp hr |>.mpr hr'.2.2)
  have hh'' := mul_nonneg hA.le hh'
  rw [mul_add, ← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hA.ne'] at hh''
  rw [Pi.sub_apply]
  rw [hz] at hp hc'
  linarith


lemma annulus {f : ℂ → ℝ} {D T : ℝ} (hd : 0 < D) (hd1 : D ≤ 1)
    (hf : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ D → ContDiffAt ℝ 2 f z ∧ (T < f z → 0 < Δ f z))
    (hr : Recurs f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≤ B := by
  have hc : ContinuousOn f (sphere 0 D) := by
    intro z hz
    have e : ‖z‖ = D := by simpa using mem_sphere.mp hz
    exact (hf z (e.symm ▸ hd) e.le).1.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_sphere _ _).bddAbove_image hc
  let B := max (max C T) 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B,hB,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hd),
    self_mem_nhdsWithin] with z hz hz'
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz'
  have hzD : ‖z‖ < D := by simpa using hz
  have hs (ε : ℝ) (he : 0 < ε) : f z + ε * Real.log ‖z‖ ≤ B := by
    obtain ⟨r,hr0,hrz,hr'⟩ := hr ε he _ hz0
    let S := closedBall (0 : ℂ) D \ ball 0 r
    have hS (x : ℂ) : x ∈ S ↔ ‖x‖ ≤ D ∧ r ≤ ‖x‖ := by simp [S]
    let g : ℂ → ℝ := ε • (fun x : ℂ => Real.log ‖x‖)
    have hg (x : ℂ) (hx : x ∈ S) : HarmonicAt g x :=
      (analyticAt_id.harmonicAt_log_norm
        (norm_pos_iff.mp (hr0.trans_le ((hS x).mp hx).2))).const_smul
    have hfc (x : ℂ) (hx : x ∈ S) := hf x (hr0.trans_le ((hS x).mp hx).2) ((hS x).mp hx).1
    have hzS := (hS z).mpr ⟨hzD.le,hrz.le⟩
    obtain ⟨x,hx,hm⟩ := ((isCompact_closedBall (0:ℂ) D).diff isOpen_ball).exists_isMaxOn
      ⟨z,hzS⟩ (f := f + g) (fun y hy =>
        ((hfc y hy).1.add (hg y hy).1).continuousAt.continuousWithinAt)
    have hzx : f z + ε * Real.log ‖z‖ ≤ f x + ε * Real.log ‖x‖ := hm hzS
    apply hzx.trans
    obtain ⟨hxD,hxr⟩ := (hS x).mp hx
    have hneg := mul_nonpos_of_nonneg_of_nonpos he.le
      (Real.log_nonpos (hr0.le.trans hxr) (hxD.trans hd1))
    rcases hxD.eq_or_lt with h|h
    · have h1 : f x ≤ C := hC (mem_image_of_mem f (by simpa using h : x ∈ sphere (0:ℂ) D))
      exact (add_le_of_nonpos_right hneg).trans (h1.trans ((le_max_left _ T).trans (le_max_left _ _)))
    rcases hxr.eq_or_lt with e|e
    · rw [← e]
      exact (hr' x e.symm).trans hB
    by_contra! hbig
    have hT : T ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    have hp := (hfc x hx).2 (by linarith)
    have ho : S ∈ 𝓝 x := by
      have hh := (continuous_norm.tendsto x).eventually
        ((eventually_lt_nhds h).and (eventually_gt_nhds e))
      exact hh.mono fun y hy => (hS y).mpr ⟨hy.1.le,hy.2.le⟩
    have hm' : IsLocalMax (f + g) x := hm.isLocalMax ho
    have hdiff : ContDiffAt ℝ 2 (f + g) x := (hfc x hx).1.add (hg x hx).1
    have ha := maxlap hdiff hm'
    rw [(hfc x hx).1.laplacian_add (hg x hx).1, (hg x hx).2.self_of_nhds,
      Pi.zero_apply,add_zero] at ha
    exact hp.not_ge ha
  have ht : Tendsto (fun ε : ℝ => f z + ε * Real.log ‖z‖) (𝓝[>] 0) (𝓝 (f z)) := by
    simpa using (show Continuous (fun ε : ℝ => f z + ε * Real.log ‖z‖) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε he => hs ε he)


lemma compare {u v : ℂ → ℝ} (hu : CompletePinchedGerm u) (hv : CompletePinchedGerm v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z - v z ≤ B := by
  have hr := recur hu hv
  obtain ⟨R,hR,hs,_,a,b,_,hb,hk⟩ := hu
  obtain ⟨S,hS,ht,_,c,d,hcd,hd,hl⟩ := hv
  have hc : 0 < -c := by linarith
  have hbp : 0 < -b := by linarith
  let D := min (min (R/2) (S/2)) 1
  refine annulus (f := u - v) (D := D) (T := Real.log (-c / -b) / 2) (by unfold D; positivity)
    (min_le_right _ _) ?_ hr
  intro z hz hD
  have hr' : ‖z‖ < R := by linarith [hD.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hs' : ‖z‖ < S := by linarith [hD.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have h1 : z ∈ ball (0:ℂ) R \ {0} := by simp [hr',norm_pos_iff.mp hz]
  have h2 : z ∈ ball (0:ℂ) S \ {0} := by simp [hs',norm_pos_iff.mp hz]
  have hcu : ContDiffAt ℝ 2 u z :=
    (hs.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h1)).of_le (by decide)
  have hcv : ContDiffAt ℝ 2 v z :=
    (ht.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h2)).of_le (by decide)
  refine ⟨hcu.sub hcv, ?_⟩
  intro h
  rw [Pi.sub_apply] at h
  rw [hcu.laplacian_sub hcv, sub_pos, lap_eq, lap_eq]
  have he := Real.exp_lt_exp.mpr (show Real.log (-c / -b) < 2 * u z - 2 * v z by linarith)
  rw [Real.exp_log (by positivity), Real.exp_sub, div_lt_div_iff₀ hbp (Real.exp_pos _),
    mul_comm _ (-b)] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_neg (hl z h2).1) (Real.exp_pos _).le)
    (he.trans_le (mul_le_mul_of_nonneg_right (neg_le_neg (hk z h1).2) (Real.exp_pos _).le))


end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_187548.main := by
  intro u v hu hv
  obtain ⟨B,hB,h⟩ := OMA_Helpers.compare hu hv
  obtain ⟨A,hA,h'⟩ := OMA_Helpers.compare hv hu
  refine ⟨Real.exp (-2*A),Real.exp (2*B),Real.exp_pos _,Real.exp_le_exp.mpr (by linarith),?_⟩
  filter_upwards [h,h'] with z hz hz'
  rw [← Real.exp_sub]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
