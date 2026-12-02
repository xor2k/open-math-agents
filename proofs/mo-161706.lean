import OMAStatements.S_mo_161706

open MeasureTheory Set Metric Filter Topology
open OMA.S_mo_161706

namespace OMA.P_mo_161706

private theorem contDiff_part {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin n) : ContDiff ℝ 1 (part i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem part_mul {n : ℕ} {f g : Space n → ℝ} {x : Space n}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    part i (fun y => f y * g y) x = f x * part i g x + g x * part i f x := by
  simp only [part, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

private theorem part_sub {n : ℕ} {f g : Space n → ℝ} {x : Space n}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    part i (fun y => f y - g y) x = part i f x - part i g x := by
  simp only [part, fderiv_fun_sub hf hg, sub_apply]

private theorem part_sq {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    part i (fun y => f y ^ 2) x = 2 * f x * part i f x := by
  simpa only [pow_two, ← two_mul, mul_assoc] using part_mul i hf hf

private theorem part_const_mul {n : ℕ} {f : Space n → ℝ}
    (i : Fin n) (c : ℝ) (hf : Differentiable ℝ f) :
    part i (fun y => c * f y) = fun y => c * part i f y := by
  funext x
  simpa [part, fderiv_const] using part_mul i (differentiableAt_const c) (hf x)

private theorem part_compact {n : ℕ} {f : Space n → ℝ}
    (hf : HasCompactSupport f) (i : Fin n) : HasCompactSupport (part i f) :=
  hf.fderiv_apply ℝ _

private theorem integrable_mul_sq {n : ℕ} {a b : Space n → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : HasCompactSupport (a * b)) :
    Integrable (fun x => (a x * b x) ^ 2) := by
  have hs' : HasCompactSupport ((fun r : ℝ => r ^ 2) ∘ (a * b)) :=
    hs.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have hc : Continuous (fun x => (a x * b x) ^ 2) := (ha.mul hb).pow 2
  exact hc.integrable_of_hasCompactSupport hs'

private theorem integrable_mul_part_sq {n : ℕ} {a b : Space n → ℝ}
    (ha : Continuous a) (hb : ContDiff ℝ 2 b) (hs : HasCompactSupport b) (i : Fin n) :
    Integrable (fun x => (a x * part i b x) ^ 2) :=
  integrable_mul_sq ha (contDiff_part hb i).continuous (part_compact hs i).mul_left

private theorem integral_part_eq_zero {n : ℕ} {f : Space n → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (i : Fin n) :
    ∫ x, part i f x = 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  have hc : Continuous (fun x => fderiv ℝ f x e) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun x => fderiv ℝ f x e) :=
    hc.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ e)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  change (∫ x, fderiv ℝ f x e) = 0
  simpa using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : Space n => (1 : ℝ)) (g := f)
      (v := e)
      (by simp) (by simpa only [one_mul] using hi)
      (by simpa only [one_mul] using hfi)
      (fun _ _ => differentiableAt_const (1 : ℝ))
      (fun x _ => hf.differentiable one_ne_zero x))

set_option maxHeartbeats 600000 in
/-- The ground-state transform tested against the square of a compactly supported cutoff. -/
private theorem cutoff_energy {n : ℕ} {V u f g χ : Space n → ℝ} {l : ℝ}
    (hu : RealMode V 0 u) (hf : RealMode V l f) (hl : l ≤ 0)
    (hg : ContDiff ℝ 2 g) (hfg : f = fun x => u x * g x)
    (hχ : ContDiff ℝ 2 χ) (hχs : HasCompactSupport χ) :
    (∑ i, ∫ x, (u x * part i (fun y => χ y * g y) x) ^ 2) ≤
      ∑ i, ∫ x, (f x * part i χ x) ^ 2 := by
  let J (i : Fin n) (x : Space n) := u x * part i f x - f x * part i u x
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hJ (i : Fin n) : ContDiff ℝ 1 (J i) :=
    (hu1.mul (contDiff_part hf.1 i)).sub (hf1.mul (contDiff_part hu.1 i))
  have hprod (x : Space n) : f x = u x * g x := congrFun hfg x
  have hJ_eq (i : Fin n) (x : Space n) : J i x = u x ^ 2 * part i g x := by
    have hdf : part i f x = u x * part i g x + g x * part i u x := by
      rw [hfg]
      exact part_mul i (hu1.differentiable one_ne_zero x) (hg1.differentiable one_ne_zero x)
    dsimp [J]
    rw [hdf, hprod x]
    ring
  have hJ_deriv (i : Fin n) (x : Space n) :
      part i (J i) x = u x * part i (part i f) x - f x * part i (part i u) x := by
    unfold J
    have hdu := hu1.differentiable one_ne_zero x
    have hdf := hf1.differentiable one_ne_zero x
    have hddu := (contDiff_part hu.1 i).differentiable one_ne_zero x
    have hddf := (contDiff_part hf.1 i).differentiable one_ne_zero x
    have huf : DifferentiableAt ℝ (fun y => u y * part i f y) x := hdu.mul hddf
    have hfu : DifferentiableAt ℝ (fun y => f y * part i u y) x := hdf.mul hddu
    rw [part_sub i huf hfu, part_mul i hdu hddf, part_mul i hdf hddu]
    ring
  have hdiv (x : Space n) : ∑ i, part i (J i) x = -(l * u x * f x) := by
    simp only [hJ_deriv, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination -(u x) * (hf.2.2 x) + f x * (hu.2.2 x)
  let A (i : Fin n) (x : Space n) := (u x * part i (fun y => χ y * g y) x) ^ 2
  let B (i : Fin n) (x : Space n) := (f x * part i χ x) ^ 2
  let P (i : Fin n) (x : Space n) := (χ x ^ 2 * g x) * J i x
  have hP (i : Fin n) : ContDiff ℝ 1 (P i) := ((hχ1.pow 2).mul hg1).mul (hJ i)
  have hPs (i : Fin n) : HasCompactSupport (P i) := by
    have hχsq : HasCompactSupport (fun x => χ x ^ 2) := hχs.comp_left (g := fun r => r ^ 2) (by simp)
    exact (hχsq.mul_right (f' := g)).mul_right
  have hA (i : Fin n) : Integrable (A i) :=
    integrable_mul_part_sq hu.1.continuous (hχ.mul hg) hχs.mul_right i
  have hB (i : Fin n) : Integrable (B i) :=
    integrable_mul_part_sq hf.1.continuous hχ hχs i
  have hD (i : Fin n) : Integrable (part i (P i)) := by
    have hc : Continuous (part i (P i)) :=
      ((hP i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hc.integrable_of_hasCompactSupport (part_compact (hPs i) i)
  have hidentity (i : Fin n) (x : Space n) :
      A i x = part i (P i) x - (χ x ^ 2 * g x) * part i (J i) x + B i x := by
    have hdχ := hχ1.differentiable one_ne_zero x
    have hdg := hg1.differentiable one_ne_zero x
    have hdJ := (hJ i).differentiable one_ne_zero x
    have hdP := ((hχ1.pow 2).mul hg1).differentiable one_ne_zero x
    dsimp only [A, P, B]
    rw [part_mul i hdχ hdg, part_mul i hdP hdJ, part_mul i (hdχ.fun_pow 2) hdg,
      part_sq i hdχ, hJ_eq i x, hprod x]
    ring
  have hle (x : Space n) : (∑ i, A i x) ≤ (∑ i, part i (P i) x) + ∑ i, B i x := by
    simp only [hidentity, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv]
    rw [hprod x]
    have hn : l * (χ x * (u x * g x)) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)
    rw [show (χ x ^ 2 * g x) * -(l * u x * (u x * g x)) =
      -(l * (χ x * (u x * g x)) ^ 2) by ring]
    linarith only [hn]
  have hi := integral_mono
    (integrable_finsetSum _ (fun i _ => hA i))
    ((integrable_finsetSum _ (fun i _ => hD i)).add (integrable_finsetSum _ (fun i _ => hB i)))
    hle
  simp only [Pi.add_apply] at hi
  rw [integral_add (integrable_finsetSum _ (fun i _ => hD i))
    (integrable_finsetSum _ (fun i _ => hB i)),
    integral_finsetSum _ (fun i _ => hA i),
    integral_finsetSum _ (fun i _ => hD i),
    integral_finsetSum _ (fun i _ => hB i)] at hi
  have hzero (i : Fin n) : (∫ x, part i (P i) x) = 0 := integral_part_eq_zero (hP i) (hPs i) i
  simpa only [hzero, Finset.sum_const_zero, zero_add] using hi

private theorem part_scale {n : ℕ} {φ : Space n → ℝ} (hφ : Differentiable ℝ φ)
    (t : ℝ) (i : Fin n) (x : Space n) :
    part i (fun y => φ (t • y)) x = t * part i φ (t • x) := by
  let L : Space n →L[ℝ] Space n := t • ContinuousLinearMap.id ℝ _
  have h := (hφ (t • x)).hasFDerivAt.comp x L.hasFDerivAt
  change HasFDerivAt (fun y => φ (t • y)) ((fderiv ℝ φ (t • x)).comp L) x at h
  simp [part, h.fderiv, L, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- At a nonpositive eigenvalue, the cutoff energy bound forces the quotient to be constant. -/
private theorem real_mode_proportional {n : ℕ} {V u f : Space n → ℝ} {l : ℝ}
    (hu : RealMode V 0 u) (hpos : ∀ x, 0 < u x) (hf : RealMode V l f) (hl : l ≤ 0) :
    ∃ c : ℝ, ∀ x, f x = c * u x := by
  let g : Space n → ℝ := fun x => f x / u x
  have hg : ContDiff ℝ 2 g := hf.1.div hu.1 fun x => (hpos x).ne'
  have hfg : f = fun x => u x * g x := by
    funext x
    dsimp [g]
    rw [mul_comm, div_mul_cancel₀ _ (hpos x).ne']
  let φ : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hφ : ContDiff ℝ 2 (φ : Space n → ℝ) := φ.contDiff
  obtain ⟨C, hC⟩ := (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hpart_bound (j : Fin n) (x : Space n) : |part j φ x| ≤ C := by
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    calc
      |part j φ x| = ‖fderiv ℝ (φ : Space n → ℝ) x (e j)‖ := rfl
      _ ≤ ‖fderiv ℝ (φ : Space n → ℝ) x‖ * ‖e j‖ := (fderiv ℝ (φ : Space n → ℝ) x).le_opNorm _
      _ ≤ C := by simpa only [e.orthonormal.norm_eq_one, mul_one] using hC x
  have hgrad (i : Fin n) (x₀ : Space n) : part i g x₀ = 0 := by
    let ψ : ContDiffBump (0 : Space n) := ⟨‖x₀‖ + 1, ‖x₀‖ + 2, by positivity, by linarith⟩
    let q (y : Space n) := (ψ y * (u y * part i g y)) ^ 2
    have hq_cont : Continuous q :=
      (ψ.continuous.mul (hu.1.continuous.mul (contDiff_part hg i).continuous)).pow 2
    have hq : Integrable q := hq_cont.integrable_of_hasCompactSupport
      ((ψ.hasCompactSupport.mul_right (f' := fun y => u y * part i g y)).comp_left
        (g := fun r => r ^ 2) (by simp))
    let K : ℝ := (n : ℝ) * C ^ 2 * ∫ y, (f y) ^ 2
    have hbound (t : ℝ) (ht : 0 < t) (ht' : t ≤ ψ.rOut⁻¹) :
        (∫ y, q y) ≤ K * t ^ 2 := by
      let χ : Space n → ℝ := fun y => φ (t • y)
      have hχ : ContDiff ℝ 2 χ := hφ.comp (contDiff_const_smul t)
      have hχs : HasCompactSupport χ := φ.hasCompactSupport.comp_smul ht.ne'
      have hχ_one {y : Space n} (hy : y ∈ ball (0 : Space n) ψ.rOut) : χ y = 1 := by
        apply φ.one_of_mem_closedBall
        change t • y ∈ closedBall (0 : Space n) 1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hy' := mem_ball_zero_iff.mp hy
        calc
          t * ‖y‖ ≤ t * ψ.rOut := mul_le_mul_of_nonneg_left hy'.le ht.le
          _ ≤ 1 := (le_div_iff₀ ψ.rOut_pos).mp (by simpa only [one_div] using ht')
      have hχ_bound (j : Fin n) (y : Space n) : |part j χ y| ≤ t * C := by
        change |part j (fun z => φ (t • z)) y| ≤ t * C
        rw [part_scale (hφ.differentiable (by norm_num)), abs_mul, abs_of_pos ht]
        exact mul_le_mul_of_nonneg_left (hpart_bound j _) ht.le
      have hlocal (y : Space n) : q y ≤ (u y * part i (fun z => χ z * g z) y) ^ 2 := by
        by_cases hy : y ∈ ball (0 : Space n) ψ.rOut
        · have heq : (fun z => χ z * g z) =ᶠ[𝓝 y] g := by
            filter_upwards [isOpen_ball.mem_nhds hy] with z hz
            rw [hχ_one hz, one_mul]
          have hp : part i (fun z => χ z * g z) y = part i g y := by
            unfold part
            rw [heq.fderiv_eq]
          dsimp only [q]
          rw [hp, mul_pow]
          have hψ : ψ y ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ ψ.nonneg ψ.le_one 2
          exact mul_le_of_le_one_left (sq_nonneg _) hψ
        · have hψ : ψ y = 0 := ψ.zero_of_le_dist (not_lt.mp hy)
          simp [q, hψ, sq_nonneg]
      have hAi : Integrable (fun y => (u y * part i (fun z => χ z * g z) y) ^ 2) :=
        integrable_mul_part_sq hu.1.continuous (hχ.mul hg) hχs.mul_right i
      have hBi (j : Fin n) : Integrable (fun y => (f y * part j χ y) ^ 2) :=
        integrable_mul_part_sq hf.1.continuous hχ hχs j
      have hB_bound (j : Fin n) :
          (∫ y, (f y * part j χ y) ^ 2) ≤ (t * C) ^ 2 * ∫ y, (f y) ^ 2 := by
        rw [← integral_const_mul]
        apply integral_mono (hBi j) (hf.2.1.const_mul _)
        intro y
        calc
          (f y * part j χ y) ^ 2 = |part j χ y| ^ 2 * (f y) ^ 2 := by
            rw [sq_abs, mul_pow, mul_comm]
          _ ≤ (t * C) ^ 2 * (f y) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hχ_bound j y) 2)
              (sq_nonneg _)
      calc
        (∫ y, q y) ≤ ∫ y, (u y * part i (fun z => χ z * g z) y) ^ 2 :=
          integral_mono hq hAi hlocal
        _ ≤ ∑ j : Fin n, ∫ y, (u y * part j (fun z => χ z * g z) y) ^ 2 := by
          apply Finset.single_le_sum _ (Finset.mem_univ i)
          intro j _
          exact integral_nonneg (fun _ => sq_nonneg _)
        _ ≤ ∑ j : Fin n, ∫ y, (f y * part j χ y) ^ 2 := cutoff_energy hu hf hl hg hfg hχ hχs
        _ ≤ ∑ _j : Fin n, (t * C) ^ 2 * ∫ y, (f y) ^ 2 :=
          Finset.sum_le_sum fun j _ => hB_bound j
        _ = K * t ^ 2 := by simp [K, nsmul_eq_mul]; ring
    have hlim : Tendsto (fun t : ℝ => K * t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => K * t ^ 2) := continuous_const.mul (continuous_id.pow 2)
      have h0 : ContinuousAt (fun t : ℝ => K * t ^ 2) 0 := hc.continuousAt
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) h0
    have hq_le : (∫ y, q y) ≤ 0 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr ψ.rOut_pos)] with t ht
      exact hbound t ht.1 ht.2
    by_contra h
    have hψx : ψ x₀ = 1 :=
      ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by dsimp [ψ]; linarith))
    have hqx : q x₀ ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (by simp [hψx]) (mul_ne_zero (hpos x₀).ne' h))
    exact (not_lt_of_ge hq_le) (integral_pos_of_integrable_nonneg_nonzero
      hq_cont hq (fun _ => sq_nonneg _) hqx)
  have hderiv (x : Space n) : fderiv ℝ g x = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro i
    exact hgrad i x
  refine ⟨g 0, fun x => ?_⟩
  rw [congrFun hfg x, is_const_of_fderiv_eq_zero (hg.differentiable (by norm_num)) hderiv x 0, mul_comm]

private theorem real_mode_zero_of_neg {n : ℕ} {V u f : Space n → ℝ} {l : ℝ}
    (hu : RealMode V 0 u) (hpos : ∀ x, 0 < u x) (hf : RealMode V l f) (hl : l < 0) : f = 0 := by
  obtain ⟨c, hc⟩ := real_mode_proportional hu hpos hf hl.le
  have heq : f = fun x => c * u x := funext hc
  have hsecond (i : Fin n) :
      part i (part i f) = fun x => c * part i (part i u) x := by
    rw [heq, part_const_mul i c (hu.1.differentiable (by norm_num)),
      part_const_mul i c ((contDiff_part hu.1 i).differentiable one_ne_zero)]
  funext x
  have hfe := hf.2.2 x
  simp only [hsecond, ← Finset.mul_sum] at hfe
  have hz : l * f x = 0 := by
    rw [hc x] at hfe ⊢
    linear_combination -hfe + c * hu.2.2 x
  exact (mul_eq_zero.mp hz).resolve_left hl.ne

end OMA.P_mo_161706

open OMA.P_mo_161706 in
theorem OMA.solution : type_of% @OMA.S_mo_161706.main := by
  intro n _ V u _ hu hpos
  constructor
  · intro l f hf hn
    by_contra! hlt
    have hre := real_mode_zero_of_neg hu hpos hf.1 hlt
    have him := real_mode_zero_of_neg hu hpos hf.2 hlt
    apply hn
    funext x
    exact Complex.ext (congrFun hre x) (congrFun him x)
  · intro f hf
    obtain ⟨a, ha⟩ := real_mode_proportional hu hpos hf.1 le_rfl
    obtain ⟨b, hb⟩ := real_mode_proportional hu hpos hf.2 le_rfl
    refine ⟨⟨a, b⟩, fun x => Complex.ext ?_ ?_⟩
    · simpa [Complex.mul_re] using ha x
    · simpa [Complex.mul_im] using hb x
