import OMAStatements.S_mo_497900

open Filter Asymptotics
open scoped Asymptotics ContDiff Topology

namespace OMA.S_mo_497900

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem secant_test {c q : ℝ → E} {t : ℝ}
    (hc : WeakPlot c) (hq : WeakPlot q) (he : ∀ s : ℝ, c (t + s) = c t + s • q s)
    (ℓ : E →L[ℝ] ℝ) : HasDerivAt (fun s => ℓ (c s)) (ℓ (q 0)) t := by
  have he' : (fun s : ℝ => ℓ (c (t + s))) = fun s => ℓ (c t) + s * ℓ (q s) := by
    funext s
    rw [he s, map_add, map_smul, smul_eq_mul]
  have hq' := ((hq ℓ).differentiable (by simp) 0).hasDerivAt
  have hh : HasDerivAt (fun s : ℝ => ℓ (c (t + s))) (ℓ (q 0)) 0 := by
    rw [he']
    simpa [Pi.add_def, Pi.mul_def] using
      (hasDerivAt_const (0 : ℝ) (ℓ (c t))).add ((hasDerivAt_id' 0).mul hq')
  have hs := deriv_comp_const_add (fun s => ℓ (c s)) t (0 : ℝ)
  rw [hh.deriv, add_zero] at hs
  rw [hs]
  exact ((hc ℓ).differentiable (by simp) t).hasDerivAt

private theorem derivative_exists (hE : HasSmoothSecants E) {c : ℝ → E} (hc : WeakPlot c) :
    ∃ v : ℝ → E, WeakPlot v ∧ IsCurveDerivative c v := by
  choose q hq he using hE c hc
  refine ⟨fun t => q t 0, ?_, fun t ℓ => secant_test hc (hq t) (he t) ℓ⟩
  intro ℓ
  have he' : (fun t => ℓ (q t 0)) = deriv (fun s => ℓ (c s)) :=
    funext fun t => (secant_test hc (hq t) (he t) ℓ).deriv.symm
  rw [he']
  exact (contDiff_infty_iff_deriv.mp (hc ℓ)).2

private theorem derivative_unique [SeparatingDual ℝ E] {c v : ℝ → E}
    (hv : IsCurveDerivative c v) (w : ℝ → E) : IsCurveDerivative c w ↔ w = v := by
  constructor
  · intro hw
    funext t
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => (hw t ℓ).unique (hv t ℓ)
  · rintro rfl
    exact hv

private theorem second_secant [SeparatingDual ℝ E] {c v b q r : ℝ → E}
    (hv : IsCurveDerivative c v) (hb : IsCurveDerivative v b)
    (hq : WeakPlot q) (hr : WeakPlot r)
    (hqc : ∀ t : ℝ, c t = c 0 + t • q t)
    (hrq : ∀ t : ℝ, q t = q 0 + t • r t) : b 0 = (2 : ℝ) • r 0 := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro ℓ
  have he : (fun t => ℓ (c t)) = fun t => ℓ (c 0) + t * ℓ (q t) := by
    funext t
    rw [hqc t, map_add, map_smul, smul_eq_mul]
  have hq' (t : ℝ) := ((hq ℓ).differentiable (by simp) t).hasDerivAt
  have hv' : (fun t => ℓ (v t)) = fun t => ℓ (q t) + t * deriv (fun s => ℓ (q s)) t := by
    funext t
    have hh := (hv t ℓ)
    rw [he] at hh
    simpa only [one_mul, zero_add] using
      hh.unique ((hasDerivAt_const t (ℓ (c 0))).add ((hasDerivAt_id' t).mul (hq' t)))
  have hr' := secant_test hq hr (t := 0) (by simpa only [zero_add] using hrq) ℓ
  have hqd : DifferentiableAt ℝ (deriv (fun s => ℓ (q s))) 0 :=
    ((contDiff_infty_iff_deriv.mp (hq ℓ)).2.differentiable (by simp)) 0
  have hs : HasDerivAt (fun t : ℝ => t * deriv (fun s => ℓ (q s)) t) (ℓ (r 0)) 0 := by
    simpa only [one_mul, zero_mul, add_zero, hr'.deriv, Pi.mul_def] using
      (hasDerivAt_id' (0 : ℝ)).mul hqd.hasDerivAt
  have hh := hb 0 ℓ
  rw [hv'] at hh
  rw [hh.unique (hr'.add hs), map_smul, smul_eq_mul, two_mul]

private theorem line_deriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ} {L : P →L[ℝ] ℝ} (h : HasFDerivAt F L 0) (u : P) :
    HasDerivAt (fun s : ℝ => F (s • u)) (L u) 0 := by
  have hi : HasDerivAt (fun s : ℝ => s • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  exact (by simpa only [zero_smul] using h : HasFDerivAt F L ((0 : ℝ) • u)).comp_hasDerivAt 0 hi

private theorem differential_linear {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ)
    {p : E} (hp : p ∈ U) (v w : E) (a b : ℝ) :
    differential φ p (a • v + b • w) = a * differential φ p v + b * differential φ p w := by
  let A (x : ℝ × ℝ) := p + x.1 • v + x.2 • w
  have hA : WeakPlot A := by
    intro ℓ
    simpa only [A, map_add, map_smul, smul_eq_mul] using
      (contDiff_const.add (contDiff_fst.mul (contDiff_const (c := ℓ v)))).add
        (contDiff_snd.mul (contDiff_const (c := ℓ w)))
  let F (x : ℝ × ℝ) := φ (A x)
  have hF : ContDiffAt ℝ ∞ F 0 := hφ A hA 0 (by simpa [A] using hp)
  let L := fderiv ℝ F 0
  have hL : HasFDerivAt F L 0 := (hF.differentiableAt (by simp)).hasFDerivAt
  have hdir (a b : ℝ) : differential φ p (a • v + b • w) = L (a, b) := by
    have he : (fun s : ℝ => φ (p + s • (a • v + b • w))) = fun s => F (s • (a, b)) := by
      funext s
      simp [F, A, smul_add, smul_smul, add_assoc, smul_eq_mul]
    rw [differential, he, (line_deriv hL (a, b)).deriv]
  have h₁ : differential φ p v = L (1, 0) := by simpa using hdir 1 0
  have h₂ : differential φ p w = L (0, 1) := by simpa using hdir 0 1
  rw [hdir, h₁, h₂]
  change L (a, b) = a • L (1, 0) + b • L (0, 1)
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [smul_eq_mul]

private theorem secant_remainder {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ)
    {p : E} (hp : p ∈ U) (v : E) {r : ℝ → E} (hr : WeakPlot r) :
    (fun t : ℝ => φ (p + t • v + t ^ 2 • r t) - φ (p + t • v) -
      t ^ 2 * differential φ p (r 0)) =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  let A (x : ℝ × ℝ × ℝ) := p + x.1 • v + x.2.1 • r x.2.2
  have hA : WeakPlot A := by
    intro ℓ
    simpa only [A, map_add, map_smul, smul_eq_mul, Function.comp_apply] using
      (contDiff_const.add (contDiff_fst.mul (contDiff_const (c := ℓ v)))).add
        ((contDiff_fst.comp contDiff_snd).mul ((hr ℓ).comp (contDiff_snd.comp contDiff_snd)))
  let F (x : ℝ × ℝ × ℝ) := φ (A x)
  have hF : ContDiffAt ℝ ∞ F 0 := hφ A hA 0 (by simpa [A] using hp)
  let L := fderiv ℝ F 0
  have hL : HasStrictFDerivAt F L 0 := hF.hasStrictFDerivAt (by simp)
  have hdir : L (0, 1, 0) = differential φ p (r 0) := by
    simpa [differential, F, A, smul_eq_mul] using
      (line_deriv hL.hasFDerivAt (0, 1, 0)).deriv.symm
  let X (t : ℝ) : ℝ × ℝ × ℝ := (t, t ^ 2, t)
  let Y (t : ℝ) : ℝ × ℝ × ℝ := (t, 0, t)
  have hcont : Continuous fun t => (X t, Y t) := by
    dsimp [X, Y]
    fun_prop
  have htend : Tendsto (fun t => (X t, Y t)) (𝓝 0) (𝓝 (0, 0)) := by
    have hzero : (X 0, Y 0) = (0, 0) := by
      ext <;> simp [X, Y]
    rw [← hzero]
    exact hcont.tendsto 0
  have hsub (t : ℝ) : X t - Y t = t ^ 2 • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp [X, Y, smul_eq_mul]
  have hrem := hL.isLittleO.comp_tendsto htend
  change (fun t => F (X t) - F (Y t) - L (X t - Y t)) =o[𝓝 (0 : ℝ)] (fun t => X t - Y t) at hrem
  simp only [hsub, map_smul, smul_eq_mul, hdir] at hrem
  rw [Asymptotics.isLittleO_iff] at hrem ⊢
  intro ε hε
  filter_upwards [hrem hε] with t ht
  simpa [F, A, X, Y, Prod.norm_def, smul_eq_mul, max_eq_left (sq_nonneg t),
    max_eq_right (sq_nonneg t)] using ht

private theorem line_taylor {U : Set E} {φ : E → ℝ} (hU : PlotOpen U)
    (hφ : PlotSmooth U φ) {p : E} (hp : p ∈ U) (v : E) :
    (fun t : ℝ => φ (p + t • v) -
      (φ p + t * differential φ p v +
        t ^ 2 / 2 * differential (fun x => differential φ x v) p v))
      =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  let a (t : ℝ) := p + t • v
  let g (t : ℝ) := φ (a t)
  have ha : WeakPlot a := by
    intro ℓ
    simpa only [a, map_add, map_smul, smul_eq_mul, id_eq] using
      contDiff_const.add (contDiff_id.mul (contDiff_const (c := ℓ v)))
  have hzero : (0 : ℝ) ∈ a ⁻¹' U := by simpa [a] using hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hU a ha).mem_nhds hzero)
  let S := Metric.ball (0 : ℝ) ε
  have hmem : (0 : ℝ) ∈ S := Metric.mem_ball_self hε
  have hN : S ∈ 𝓝 (0 : ℝ) := Metric.isOpen_ball.mem_nhds hmem
  have hle : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hAt : ContDiffAt ℝ 2 g 0 := (hφ a ha 0 hzero).of_le hle
  have hOn : ContDiffOn ℝ 2 g S := fun t ht =>
    ((hφ a ha t (hball ht)).of_le hle).contDiffWithinAt
  have hconv : Convex ℝ S := convex_ball _ _
  have h₁ : iteratedDerivWithin 1 g S 0 = deriv g 0 := by
    rw [← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv (Metric.isOpen_ball.uniqueDiffOn)
      (hAt.of_le (by norm_num)) hmem
  have h₂ : iteratedDerivWithin 2 g S 0 = deriv (deriv g) 0 := by
    calc
      _ = iteratedDeriv 2 g 0 :=
        iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn hAt hmem
      _ = _ := by
        change iteratedDeriv (1 + 1) g 0 = _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hg (t : ℝ) : differential φ (p + t • v) v = deriv g t := by
    have he : (fun s : ℝ => φ (p + t • v + s • v)) = fun s => g (t + s) := by
      funext s
      simp [g, a, add_smul, add_assoc]
    rw [differential, he, deriv_comp_const_add, add_zero]
  have h₂' : differential (fun x => differential φ x v) p v = deriv (deriv g) 0 := by
    rw [differential, funext hg]
  have ht := taylor_isLittleO (n := 2) hconv hmem hOn
  rw [nhdsWithin_eq_nhds.mpr hN] at ht
  refine (ht.congr_right (fun t => by simp)).congr_left ?_
  intro t
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h₁, h₂, h₂']
  change g t - _ = g t - _
  simp [differential, g, a, Nat.factorial] <;> ring_nf <;> simp

end OMA.S_mo_497900

open OMA.S_mo_497900

theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  intro E _ _ _ _ hE U hU φ hφ Γ c hc hp
  obtain ⟨v, hv, hcv⟩ := derivative_exists hE hc
  obtain ⟨b, _, hvb⟩ := derivative_exists hE hv
  obtain ⟨q, hq, hqc⟩ := hE c hc 0
  obtain ⟨r, hr, hrq⟩ := hE q hq 0
  simp only [zero_add] at hqc hrq
  have hq0 : q 0 = v 0 := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    exact fun ℓ => (secant_test hc hq (t := 0) (by simpa only [zero_add] using hqc) ℓ).unique (hcv 0 ℓ)
  have hb0 := second_secant hcv hvb hq hr hqc hrq
  have hc' (t : ℝ) : c t = c 0 + t • v 0 + t ^ 2 • r t := by
    rw [hqc t, hrq t, hq0, smul_add, smul_smul, add_assoc, pow_two]
  have hadd (x y : E) :
      differential φ (c 0) (x + y) = differential φ (c 0) x + differential φ (c 0) y := by
    simpa using differential_linear hφ hp x y 1 1
  have htwo : differential φ (c 0) (b 0) = 2 * differential φ (c 0) (r 0) := by
    rw [hb0]
    simpa using differential_linear hφ hp (r 0) (r 0) 2 0
  refine ⟨v, b, derivative_unique hcv, derivative_unique hvb, ?_⟩
  refine ((line_taylor hU hφ hp (v 0)).add (secant_remainder hφ hp (v 0) hr)).congr_left ?_
  intro t
  rw [covariantHessian, covariantAcceleration, hadd, htwo, hc' t]
  ring
