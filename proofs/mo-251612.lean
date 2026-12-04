import OMAStatements.S_mo_251612

open OMA.S_mo_251612

open Filter Set Function
open scoped Topology

namespace Counterexample

abbrev E := ℂ × ℂ

noncomputable def a : ℂ := 1 / 2

noncomputable def u (x : E) : ℂ := a * x.1 + x.2 ^ 2

noncomputable def R (x : E) : E := (x.2 ^ 2, u x ^ 2)

noncomputable def H (x : E) : E := a • x + R x

noncomputable def K (x : E) : E :=
  let y := (x.2 - x.1 ^ 2) / a
  ((x.1 - y ^ 2) / a, y)

lemma Ha : a ≠ 0 := by norm_num [a]

lemma H_coords (x : E) : H x = (u x, a * x.2 + u x ^ 2) := rfl

lemma KH (x : E) : K (H x) = x := by
  rw [H_coords]
  simp [K, u, Ha]

lemma HK (x : E) : H (K x) = x := by
  rw [H_coords]
  have hm (w : ℂ) : a * (w / a) = w := by rw [mul_comm, div_mul_cancel₀ _ Ha]
  simp [K, u, hm]

lemma Kdiff : Differentiable ℂ K := by
  unfold K
  fun_prop

lemma Hzero : H 0 = 0 := by simp [H, R, u]

noncomputable def p : E := (1 / 2, 1 / 2)

lemma Hp : H p = p := by
  rw [H_coords]
  apply Prod.ext <;> norm_num [u, a, p]

noncomputable def r : ℝ := 1 / 100
noncomputable def q : ℝ := 3 / 5
noncomputable def b : ℝ := 18 / 25

lemma anorm : ‖a‖ = 1 / 2 := by
  rw [a, norm_div]
  norm_num

noncomputable def P : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
noncomputable def Q : E →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
noncomputable def I₀ : E →L[ℂ] E := ContinuousLinearMap.id ℂ E

noncomputable def U (x : E) : E →L[ℂ] ℂ := a • P + (2 * x.2) • Q

noncomputable def RD (x : E) : E →L[ℂ] E :=
  ((2 * x.2) • Q).prod ((2 * u x) • U x)

noncomputable def HD (x : E) : E →L[ℂ] E := a • I₀ + RD x

lemma Rderiv (x : E) : HasFDerivAt R (RD x) x := by
  have hp : HasFDerivAt (fun z : E => z.1) P x := P.hasFDerivAt
  have hq : HasFDerivAt (fun z : E => z.2) Q x := Q.hasFDerivAt
  have hq₂ : HasFDerivAt (fun z : E => z.2 ^ 2) ((2 * x.2) • Q) x := by
    simpa [two_mul] using hq.pow 2
  have hu : HasFDerivAt u (U x) x := by
    exact (hp.const_smul a).add hq₂
  have hu₂ : HasFDerivAt (fun z => u z ^ 2) ((2 * u x) • U x) x := by
    simpa [two_mul] using hu.pow 2
  exact hq₂.prodMk hu₂

lemma Hderiv (x : E) : HasFDerivAt H (HD x) x :=
  (I₀.hasFDerivAt.const_smul a).add (Rderiv x)

lemma HDcont : Continuous HD := by
  have h : Continuous (fun x : E => ((2 * x.2) • Q, (2 * u x) • U x)) := by
    unfold u U
    fun_prop
  exact continuous_const.add ((ContinuousLinearMap.prodL ℂ).continuous.comp h)

lemma unorm {x : E} (hx : ‖x‖ ≤ r) : ‖u x‖ ≤ ‖x‖ := by
  have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  calc
    ‖u x‖ ≤ ‖a * x.1‖ + ‖x.2 ^ 2‖ := norm_add_le _ _
    _ ≤ (1 / 2) * ‖x‖ + ‖x‖ ^ 2 := by
      rw [norm_mul, anorm, norm_pow]
      gcongr
    _ ≤ ‖x‖ := by nlinarith [norm_nonneg x, show r = 1 / 100 from rfl, mul_nonneg (norm_nonneg x) (show 1 / 100 - ‖x‖ ≥ 0 by linarith [show r = 1 / 100 from rfl])]

lemma Rnorm {x : E} (hx : ‖x‖ ≤ r) : ‖R x‖ ≤ ‖x‖ ^ 2 := by
  rw [R, Prod.norm_def, max_le_iff, norm_pow, norm_pow]
  constructor
  · gcongr
    exact le_max_right _ _
  · gcongr
    exact unorm hx

lemma Hnorm {x : E} (hx : ‖x‖ ≤ r) : ‖H x‖ ≤ q * ‖x‖ := by
  calc
    ‖H x‖ ≤ ‖a • x‖ + ‖R x‖ := norm_add_le _ _
    _ ≤ (1 / 2) * ‖x‖ + ‖x‖ ^ 2 := by
      rw [norm_smul, anorm]
      gcongr
      exact Rnorm hx
    _ ≤ q * ‖x‖ := by
      unfold q
      have hh : ‖x‖ ≤ 1 / 100 := hx
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hh)]

lemma RDnorm {x : E} (hx : ‖x‖ ≤ r) : ‖RD x‖ ≤ 2 * ‖x‖ := by
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have hs : ∀ (z : ℂ) (L : E →L[ℂ] ℂ), ‖L‖ ≤ 1 →
      ‖(2 * z) • L‖ ≤ 2 * ‖z‖ := by
    intro z L hL
    rw [norm_smul, norm_mul]
    norm_num
    exact mul_le_of_le_one_right (by positivity) hL
  have hU : ‖U x‖ ≤ 1 := calc
    ‖U x‖ ≤ ‖a • P‖ + ‖(2 * x.2) • Q‖ := norm_add_le _ _
    _ ≤ (1 / 2) * 1 + 2 * ‖x‖ := by
      rw [norm_smul, anorm]
      exact add_le_add (by gcongr) ((hs _ _ hQ).trans (by gcongr))
    _ ≤ 1 := by linarith [show ‖x‖ ≤ 1 / 100 from hx]
  rw [RD, ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
  exact ⟨(hs _ _ hQ).trans (by gcongr), (hs _ _ hU).trans (by gcongr; exact unorm hx)⟩

lemma HDnorm {x : E} (hx : ‖x‖ ≤ r) : ‖HD x‖ ≤ q := calc
  ‖HD x‖ ≤ ‖a • I₀‖ + ‖RD x‖ := norm_add_le _ _
  _ ≤ (1 / 2) * 1 + 2 * ‖x‖ := by
    rw [norm_smul, anorm]
    exact add_le_add (by gcongr; exact ContinuousLinearMap.norm_id_le) (RDnorm hx)
  _ ≤ q := by unfold q; linarith [show ‖x‖ ≤ 1 / 100 from hx]

def B : Set E := Metric.ball 0 r

lemma memB {x : E} : x ∈ B ↔ ‖x‖ < r := by
  simp [B, Metric.mem_ball, dist_zero_right]

lemma Bopen : IsOpen B := Metric.isOpen_ball

lemma zeroB : (0 : E) ∈ B := by rw [memB, norm_zero]; norm_num [r]

lemma Hmem {x : E} (hx : x ∈ B) : H x ∈ B := by
  rw [memB] at hx ⊢
  exact (Hnorm hx.le).trans_lt (by unfold q; linarith [norm_nonneg x])

lemma iter_mem {x : E} (hx : x ∈ B) (n : ℕ) : H^[n] x ∈ B := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact Hmem ih

lemma iter_norm {x : E} (hx : x ∈ B) (n : ℕ) : ‖H^[n] x‖ ≤ q ^ n * r := by
  induction n with
  | zero => simpa using (memB.mp hx).le
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ']
    calc
      ‖H (H^[n] x)‖ ≤ q * ‖H^[n] x‖ := Hnorm (memB.mp (iter_mem hx n)).le
      _ ≤ q * (q ^ n * r) := mul_le_mul_of_nonneg_left ih (by norm_num [q])
      _ = q * q ^ n * r := by ring

noncomputable def Diter : ℕ → E → E →L[ℂ] E
  | 0, _ => I₀
  | n + 1, x => (HD (H^[n] x)).comp (Diter n x)

lemma iter_deriv (n : ℕ) (x : E) : HasFDerivAt (H^[n]) (Diter n x) x := by
  induction n with
  | zero => exact I₀.hasFDerivAt
  | succ n ih =>
    simpa only [Diter, iterate_succ', Function.comp_def] using (Hderiv (H^[n] x)).comp x ih

lemma iterD_norm {x : E} (hx : x ∈ B) (n : ℕ) : ‖Diter n x‖ ≤ q ^ n := by
  induction n with
  | zero =>
    rw [Diter, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [Diter, pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (HDnorm (memB.mp (iter_mem hx n)).le) ih (norm_nonneg _) (by norm_num [q]))

noncomputable def F (n : ℕ) (x : E) : E := (2 : ℂ)^n • H^[n] x
noncomputable def D (n : ℕ) (x : E) : E →L[ℂ] E := (2 : ℂ)^n • Diter n x

lemma Fderiv (n : ℕ) (x : E) : HasFDerivAt (F n) (D n x) x :=
  (iter_deriv n x).const_smul ((2 : ℂ)^n)

lemma Dcont (n : ℕ) : Continuous (D n) := by
  have hH : Differentiable ℂ H := fun x => (Hderiv x).differentiableAt
  have hc : ∀ n : ℕ, Continuous (Diter n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      have hh := HDcont.comp (hH.continuous.iterate n)
      exact ((ContinuousLinearMap.compL ℂ E E E).continuous.comp hh).clm_apply ih
  exact (hc n).const_smul ((2 : ℂ)^n)

lemma two_a : (2 : ℂ) * a = 1 := by norm_num [a]

lemma F_succ (n : ℕ) : F (n+1) = fun x => F n x + (2 : ℂ)^(n+1) • R (H^[n] x) := by
  funext x
  rw [F, iterate_succ_apply', H, smul_add, smul_smul, pow_succ, mul_assoc, two_a, mul_one]
  rfl

lemma D_succ (n : ℕ) (x : E) :
    D (n+1) x = D n x + (2 : ℂ)^(n+1) • (RD (H^[n] x)).comp (Diter n x) := by
  have hh := (Fderiv n x).add (((Rderiv (H^[n] x)).comp x (iter_deriv n x)).const_smul ((2 : ℂ)^(n+1)))
  have hh' : HasFDerivAt (F (n+1))
      (D n x + (2 : ℂ)^(n+1) • (RD (H^[n] x)).comp (Diter n x)) x := by
    rw [F_succ]
    exact hh
  exact (Fderiv (n+1) x).unique hh'

lemma F_bound {x : E} (hx : x ∈ B) (n : ℕ) :
    dist (F n x) (F (n+1) x) ≤ (2 * r^2) * b^n := by
  rw [F_succ, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    (2 : ℝ)^(n+1) * ‖R (H^[n] x)‖ ≤ 2^(n+1) * (q^n * r)^2 := by
      gcongr
      exact (Rnorm (memB.mp (iter_mem hx n)).le).trans (by gcongr; exact iter_norm hx n)
    _ = _ := by
      rw [pow_succ', mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
      have hb : (2 : ℝ) * q^2 = b := by norm_num [q, b]
      rw [← hb, mul_pow]
      ring

lemma D_bound {x : E} (hx : x ∈ B) (n : ℕ) :
    dist (D n x) (D (n+1) x) ≤ (4 * r) * b^n := by
  rw [D_succ, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_pow]
  norm_num only [Complex.norm_ofNat]
  calc
    (2 : ℝ)^(n+1) * ‖(RD (H^[n] x)).comp (Diter n x)‖
        ≤ 2^(n+1) * (2 * (q^n * r) * q^n) := by
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (by positivity)
      refine mul_le_mul ((RDnorm (memB.mp (iter_mem hx n)).le).trans ?_)
        (iterD_norm hx n) (norm_nonneg _) (by unfold q r; positivity)
      gcongr
      exact iter_norm hx n
    _ = _ := by
      have hb : (2 : ℝ) * (q*q) = b := by norm_num [q, b]
      rw [pow_succ', ← hb, mul_pow, mul_pow]
      ring

lemma uniform_limit {X Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {s : Set X} {f : ℕ → X → Y} {C : ℝ}
    (h : ∀ x ∈ s, ∀ n : ℕ, dist (f n x) (f (n+1) x) ≤ C * b^n) :
    ∃ g : X → Y, TendstoUniformlyOn f g atTop s := by
  classical
  have hh (x : X) (hx : x ∈ s) : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric b C (by norm_num [b]) (h x hx))
  let g (x : X) : Y := if hx : x ∈ s then (hh x hx).choose else Classical.choice inferInstance
  have hg (x : X) (hx : x ∈ s) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    simpa only [g, dif_pos hx] using (hh x hx).choose_spec
  refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => C * b^n / (1-b)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ b by norm_num [b]) (show b < 1 by norm_num [b]))).div_const (1-b)
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn x hx
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto b C (by norm_num [b]) (h x hx) (hg x hx) n).trans_lt hn

lemma iter_fixed {x : E} (hx : H x = x) (n : ℕ) : H^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, hx, ih]

lemma Fzero (n : ℕ) : F n 0 = 0 := by
  rw [F, iter_fixed Hzero, smul_zero]

lemma Dzero (n : ℕ) : D n 0 = I₀ := by
  induction n with
  | zero => simp [D, Diter]
  | succ n ih =>
    rw [D_succ, ih, iter_fixed Hzero]
    have hr : RD 0 = 0 := by ext <;> simp [RD, u]
    rw [hr, ContinuousLinearMap.zero_comp]
    apply ContinuousLinearMap.ext
    intro z
    change I₀ z + (2 : ℂ)^(n+1) • (0 : E) = I₀ z
    rw [smul_zero, add_zero]

lemma F_shift (n : ℕ) (x : E) : F n (H x) = a • F (n+1) x := by
  rw [F, F, iterate_succ_apply, smul_smul, pow_succ', ← mul_assoc, mul_comm a, two_a, one_mul]

lemma local_inverse :
    ∃ (J : E → E) (δ : ℝ), 0 < δ ∧
      DifferentiableOn ℂ J (Metric.ball 0 δ) ∧ Set.InjOn J (Metric.ball 0 δ) ∧
      (∀ z ∈ Metric.ball 0 δ, J z ∈ B) ∧
      (∀ z ∈ Metric.ball 0 δ, J (a • z) = H (J z)) := by
  obtain ⟨f, hf⟩ := uniform_limit (fun x hx => @F_bound x hx)
  obtain ⟨d, hd⟩ := uniform_limit (fun x hx => @D_bound x hx)
  have fpt (x : E) (hx : x ∈ B) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    hf.tendsto_at hx
  have dpt (x : E) (hx : x ∈ B) : Tendsto (fun n => D n x) atTop (𝓝 (d x)) :=
    hd.tendsto_at hx
  have f0 : f 0 = 0 := tendsto_nhds_unique (fpt _ zeroB) (by simp [Fzero])
  have d0 : d 0 = I₀ := tendsto_nhds_unique (dpt _ zeroB) (by simp [Dzero])
  have fd (x : E) (hx : x ∈ B) : HasFDerivAt f (d x) x :=
    hasFDerivAt_of_tendstoUniformlyOn Bopen hd (fun n x _ => Fderiv n x) fpt hx
  have dc : ContinuousAt d 0 :=
    (hd.continuousOn (Frequently.of_forall (fun n => (Dcont n).continuousOn))).continuousAt
      (Bopen.mem_nhds zeroB)
  have fs : ∀ x ∈ B, f (H x) = a • f x := by
    intro x hx
    apply tendsto_nhds_unique (fpt (H x) (Hmem hx))
    simpa only [F_shift] using
      ((tendsto_add_atTop_iff_nat 1).2 (fpt x hx)).const_smul a
  let e₀ : E ≃L[ℂ] E := ContinuousLinearEquiv.refl ℂ E
  have fstrict : HasStrictFDerivAt f (e₀ : E →L[ℂ] E) 0 := by
    change HasStrictFDerivAt f I₀ 0
    rw [← d0]
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      ((Bopen.eventually_mem zeroB).mono (fun x hx => fd x hx)) dc
  let e := fstrict.toOpenPartialHomeomorph f
  have es : (0 : E) ∈ e.source := fstrict.mem_toOpenPartialHomeomorph_source
  have ef : (e : E → E) = f := fstrict.toOpenPartialHomeomorph_coe
  have et : (0 : E) ∈ e.target := by
    simpa only [ef, f0] using e.map_source es
  let J : E → E := e.symm
  have J0 : J 0 = 0 := by
    simpa only [J, ef, f0] using e.left_inv es
  have Jc : ContinuousAt J 0 := e.continuousAt_symm et
  have hJ (z : E) (hz : z ∈ e.target) : f (J z) = z := by
    simpa only [J, ef] using e.right_inv hz
  have hL (x : E) (hx : x ∈ e.source) : J (f x) = x := by
    simpa only [J, ef] using e.left_inv hx
  have dclose : ∀ᶠ x in 𝓝 (0 : E), ‖(1 : E →L[ℂ] E) - d x‖ < 1 := by
    exact (continuousAt_const.sub dc).norm.eventually_lt continuousAt_const
      (by change ‖(1 : E →L[ℂ] E) - d 0‖ < 1; rw [d0]; change ‖I₀ - I₀‖ < 1; simp)
  have invert (x : E) (hx : ‖(1 : E →L[ℂ] E) - d x‖ < 1) :
      ∃ l : E ≃L[ℂ] E, (l : E →L[ℂ] E) = d x := by
    have hu : IsUnit (d x) := by simpa using isUnit_one_sub_of_norm_lt_one hx
    obtain ⟨w, hw⟩ := hu
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℂ E w, ?_⟩
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquiv_apply, hw]
  have hH : Continuous H := (show Differentiable ℂ H from fun x => (Hderiv x).differentiableAt).continuous
  have hg : ∀ᶠ z in 𝓝 (0 : E),
      z ∈ e.target ∧ J z ∈ B ∧ H (J z) ∈ e.source ∧ ‖(1 : E →L[ℂ] E) - d (J z)‖ < 1 := by
    have h₁ := e.open_target.eventually_mem et
    have h₂ : ∀ᶠ z in 𝓝 (0 : E), J z ∈ B := by
      apply Jc.eventually
      rw [J0]
      exact Bopen.eventually_mem zeroB
    have h₃ : ∀ᶠ z in 𝓝 (0 : E), H (J z) ∈ e.source := by
      apply (hH.continuousAt.comp Jc).eventually
      change ∀ᶠ x in 𝓝 (H (J 0)), x ∈ e.source
      rw [J0, Hzero]
      exact e.open_source.eventually_mem es
    have h₄ : ∀ᶠ z in 𝓝 (0 : E), ‖(1 : E →L[ℂ] E) - d (J z)‖ < 1 := by
      have hc : ∀ᶠ x in 𝓝 (J 0), ‖(1 : E →L[ℂ] E) - d x‖ < 1 := by
        rw [J0]
        exact dclose
      exact Jc.eventually hc
    filter_upwards [h₁, h₂, h₃, h₄] with z h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg
  refine ⟨J, δ, hδ, ?_, ?_, fun z hz => (hball z hz).2.1, ?_⟩
  · intro z hz
    obtain ⟨ht, hb, _, hi⟩ := hball z hz
    obtain ⟨l, hl⟩ := invert (J z) hi
    have hh : HasFDerivAt f (l : E →L[ℂ] E) (J z) := by rw [hl]; exact fd _ hb
    exact (hh.of_local_left_inverse (e.continuousAt_symm ht)
      ((e.open_target.eventually_mem ht).mono (fun y hy => hJ y hy))).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [← hJ x (hball x hx).1, ← hJ y (hball y hy).1, hxy]
  · intro z hz
    obtain ⟨ht, hb, hs, _⟩ := hball z hz
    have he : f (H (J z)) = a • z := by rw [fs _ hb, hJ z ht]
    rw [← he, hL _ hs]

lemma global_counterexample :
    ∃ g : E → E, Differentiable ℂ g ∧ Injective g ∧ ¬ Surjective g := by
  classical
  obtain ⟨J, δ, hδ, hJd, hJi, hJB, hJH⟩ := local_inverse
  let S (n : ℕ) (x : E) : E := a^n • x
  let T (n : ℕ) (x : E) : E := K^[n] (J (S n x))
  let V (n : ℕ) : Set E := S n ⁻¹' Metric.ball 0 δ
  have sdiff (n : ℕ) : Differentiable ℂ (S n) := by
    dsimp [S]
    fun_prop
  have vopen (n : ℕ) : IsOpen (V n) := Metric.isOpen_ball.preimage (sdiff n).continuous
  have hex (x : E) : ∃ n, x ∈ V n := by
    have hh : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [anorm]; norm_num)
    have hh' : Tendsto (fun n => S n x) atTop (𝓝 0) := by
      simpa only [zero_smul] using hh.smul (tendsto_const_nhds (x := x))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh' δ hδ
    exact ⟨N, hN N le_rfl⟩
  have ss (n : ℕ) (x : E) : S (n+1) x = a • S n x := by
    simp only [S, pow_succ', mul_smul]
  have vs (n : ℕ) (x : E) (hx : x ∈ V n) : x ∈ V (n+1) := by
    change S n x ∈ Metric.ball 0 δ at hx
    change S (n+1) x ∈ Metric.ball 0 δ
    simp only [Metric.mem_ball, dist_zero_right, ss, norm_smul, anorm] at hx ⊢
    linarith [norm_nonneg (S n x)]
  have ts (n : ℕ) (x : E) (hx : x ∈ V n) : T (n+1) x = T n x := by
    change S n x ∈ Metric.ball 0 δ at hx
    simp only [T, ss, iterate_succ_apply, hJH _ hx, KH]
  have vt (x : E) (n m : ℕ) (hnm : n ≤ m) (hx : x ∈ V n) :
      x ∈ V m ∧ T m x = T n x := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨hx, rfl⟩
    | succ k hk ih => exact ⟨vs k x ih.1, (ts k x ih.1).trans ih.2⟩
  let g (x : E) : E := T (hex x).choose x
  have g_eq (n : ℕ) (x : E) (hx : x ∈ V n) : g x = T n x := by
    let m := (hex x).choose
    exact (vt x m (max m n) (le_max_left _ _) (hex x).choose_spec).2.symm.trans
      (vt x n (max m n) (le_max_right _ _) hx).2
  have ki : Injective K := (show LeftInverse H K from HK).injective
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := hex x
    have hloc : g =ᶠ[𝓝 x] T n :=
      ((vopen n).eventually_mem hn).mono (fun y hy => g_eq n y hy)
    have hj : DifferentiableAt ℂ J (S n x) :=
      (hJd _ hn).differentiableAt (Metric.isOpen_ball.mem_nhds hn)
    exact hloc.differentiableAt_iff.mpr
      (((Kdiff.iterate n).differentiableAt.comp x (hj.comp x (sdiff n x))) :
        DifferentiableAt ℂ (T n) x)
  · intro x y he
    obtain ⟨n, hn⟩ := hex x
    obtain ⟨m, hm⟩ := hex y
    let k := max n m
    have hx := (vt x n k (le_max_left _ _) hn).1
    have hy := (vt y m k (le_max_right _ _) hm).1
    have ht : T k x = T k y := by rw [← g_eq k x hx, ← g_eq k y hy, he]
    have hj := (ki.iterate k) ht
    have hs : S k x = S k y := hJi hx hy hj
    have he' := congrArg (fun z : E => (a^k)⁻¹ • z) hs
    simpa only [S, ← mul_smul, inv_mul_cancel₀ (pow_ne_zero k Ha), one_smul] using he'
  · intro hg
    obtain ⟨x, hx⟩ := hg p
    obtain ⟨n, hn⟩ := hex x
    have kp : K p = p := by simpa only [Hp] using KH p
    have ip (j : ℕ) : K^[j] p = p := by
      induction j with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply, kp, ih]
    have ht : K^[n] (J (S n x)) = K^[n] p := by rw [ip, ← hx, g_eq n x hn]
    have hb : p ∈ B := (ki.iterate n ht) ▸ hJB _ hn
    have hp : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
    have hp₁ : ‖p.1‖ = 1 / 2 := anorm
    rw [hp₁] at hp
    linarith [memB.mp hb, show r = 1 / 100 from rfl]

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251612.main) := by
  intro h
  obtain ⟨g, hd, hi, hn⟩ := Counterexample.global_counterexample
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let f : (Fin 2 → ℂ) → (Fin 2 → ℂ) := e.symm ∘ g ∘ e
  have hfd : Differentiable ℂ f :=
    e.symm.differentiable.comp (hd.comp e.differentiable)
  have hfi : Injective f := e.symm.injective.comp (hi.comp e.injective)
  apply hn
  intro y
  obtain ⟨x, hx⟩ := h 2 f hfd hfi (e.symm y)
  exact ⟨e x, e.symm.injective hx⟩
