import OMAStatements.S_mo_132259
open OMA.S_mo_132259
open MeasureTheory Set

namespace OMA.Mo132259

abbrev Plane := ℝ × ℝ

def coord (i : Bool) (p : Plane) : ℝ := if i then p.2 else p.1

def line (i : Bool) (p : Plane) (t : ℝ) : Plane :=
  if i then (p.1, t) else (t, p.2)

def axis (i : Bool) : Plane := if i then (0, 1) else (1, 0)

noncomputable def D (i : Bool) (a : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ a p (axis i)

lemma line_self (i : Bool) (p : Plane) : line i p (coord i p) = p := by
  cases i <;> simp [line, coord]

lemma line_deriv (i : Bool) (p : Plane) (t : ℝ) :
    HasDerivAt (line i p) (axis i) t := by
  cases i
  · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
  · exact (hasDerivAt_const t p.1).prodMk (hasDerivAt_id t)

lemma slice_deriv (i : Bool) {a : Plane → ℝ} (ha : Differentiable ℝ a) (p : Plane) :
    HasDerivAt (fun t => a (line i p t)) (D i a p) (coord i p) := by
  have h := (ha (line i p (coord i p))).hasFDerivAt.comp_hasDerivAt _
    (line_deriv i p (coord i p))
  simpa only [line_self, D, Function.comp_def] using h

lemma D_eq (i : Bool) {a : Plane → ℝ} (ha : Differentiable ℝ a) :
    D i a = if i then partialY a else partialX a := by
  funext p
  have h := (slice_deriv i ha p).deriv.symm
  cases i <;> exact h

lemma smooth_D (i : Bool) {a : Plane → ℝ} {m n : WithTop ℕ∞}
    (ha : ContDiff ℝ n a) (h : m + 1 ≤ n) : ContDiff ℝ m (D i a) :=
  (ha.fderiv_right h).clm_apply contDiff_const

lemma continuous_D (i : Bool) {a : Plane → ℝ} (ha : ContDiff ℝ 1 a) :
    Continuous (D i a) := (smooth_D i (m := 0) ha (by decide)).continuous

lemma smooth_D_one (i : Bool) {a : Plane → ℝ} (ha : ContDiff ℝ 2 a) :
    ContDiff ℝ 1 (D i a) := smooth_D i ha (by decide)

lemma diff_one {a : Plane → ℝ} (ha : ContDiff ℝ 1 a) :
    Differentiable ℝ a := ha.differentiable (by decide)

lemma diff_two {a : Plane → ℝ} (ha : ContDiff ℝ 2 a) :
    Differentiable ℝ a := ha.differentiable (by decide)

lemma lap_eq {a : Plane → ℝ} (ha : ContDiff ℝ 2 a) (p : Plane) :
    laplacian a p = D false (D false a) p + D true (D true a) p := by
  have hx := D_eq false (diff_two ha)
  have hy := D_eq true (diff_two ha)
  have hxx := D_eq false (diff_one (smooth_D_one false ha))
  have hyy := D_eq true (diff_one (smooth_D_one true ha))
  simp only [Bool.false_eq_true, if_false, if_true] at hx hy hxx hyy
  rw [hxx, hyy, hx, hy]
  rfl

lemma compact_D (i : Bool) {a : Plane → ℝ} (ha : HasCompactSupport a) :
    HasCompactSupport (D i a) := by
  refine (ha.fderiv ℝ).mono ?_
  intro p hp hzero
  apply hp
  change fderiv ℝ a p (axis i) = 0
  rw [hzero]
  rfl

lemma eventually_eq_of_lt_norm {p : Plane} {r : ℝ} (h : ‖p‖ < r) :
    ∀ᶠ q in nhds p, ‖q‖ < r :=
  (isOpen_lt continuous_norm continuous_const).eventually_mem h

lemma eventually_eq_of_norm_lt {p : Plane} {r : ℝ} (h : r < ‖p‖) :
    ∀ᶠ q in nhds p, r < ‖q‖ :=
  (isOpen_lt continuous_const continuous_norm).eventually_mem h

lemma D_zero_of_eventually_const (i : Bool) {a : Plane → ℝ} {p : Plane} {c : ℝ}
    (h : a =ᶠ[nhds p] Function.const Plane c) : D i a p = 0 := by
  unfold D
  rw [h.fderiv_eq, fderiv_const]
  rfl

lemma integral_deriv_zero {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hc : Continuous (deriv a)) {L : ℝ} (hL : 0 < L)
    (hz : ∀ t, L ≤ |t| → a t = 0) :
    ∫ t, deriv a t = 0 := by
  let B : ℝ := L + 1
  have hb : L < B := by dsimp [B]; linarith
  have hb' : 0 < B := hL.trans hb
  have hle : -B ≤ B := by linarith
  have hout : ∀ t ∉ Ioc (-B) B, deriv a t = 0 := by
    intro t ht
    have hab : L < |t| := by
      by_contra! h
      have hh := abs_le.mp h
      exact ht ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have he : a =ᶠ[nhds t] Function.const ℝ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).eventually_mem hab] with q hq
      exact hz q hq.le
    rw [he.deriv_eq]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => ha x) (hc.intervalIntegrable _ _),
    hz B (by simpa [abs_of_pos hb'] using hb.le),
    hz (-B) (by simpa [abs_neg, abs_of_pos hb'] using hb.le), sub_self]

lemma integral_D_zero (i : Bool) {a : Plane → ℝ} (ha : ContDiff ℝ 1 a)
    (hca : HasCompactSupport a) : ∫ p, D i a p = 0 := by
  have hda := continuous_D i ha
  have hint := hda.integrable_of_hasCompactSupport (μ := volume) (compact_D i hca)
  obtain ⟨K, hK⟩ := hca.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun p : Plane => p) _)
  let L : ℝ := max K 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have KL : K < L := by dsimp [L]; linarith [le_max_left K (0 : ℝ)]
  have hs (p : Plane) (t : ℝ) :
      HasDerivAt (fun t => a (line i p t)) (D i a (line i p t)) t := by
    have ht : coord i (line i p t) = t := by cases i <;> rfl
    have hl : (fun s => a (line i (line i p t) s)) = fun s => a (line i p s) := by
      cases i <;> rfl
    have hh := slice_deriv i (diff_one ha) (line i p t)
    rwa [ht, hl] at hh
  have hz (p : Plane) (t : ℝ) (ht : L ≤ |t|) : a (line i p t) = 0 := by
    by_contra hn
    have hh := hK (line i p t) (subset_closure hn)
    have hnorm : |t| ≤ ‖line i p t‖ := by
      cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    change ‖line i p t‖ ≤ K at hh
    exact (not_le_of_gt KL) (ht.trans (hnorm.trans hh))
  have hinner (p : Plane) : (∫ t, D i a (line i p t)) = 0 := by
    have he : deriv (fun t => a (line i p t)) = fun t => D i a (line i p t) :=
      funext fun t => (hs p t).deriv
    have hc : Continuous (line i p) := Differentiable.continuous
      (fun t => (line_deriv i p t).differentiableAt : Differentiable ℝ (line i p))
    have hh := integral_deriv_zero (fun t => (hs p t).differentiableAt)
      (by rw [he]; exact hda.comp hc) hL (hz p)
    rwa [he] at hh
  change (∫ p, D i a p ∂(volume.prod volume)) = 0
  cases i
  · rw [integral_prod_symm _ hint]
    simp only [show ∀ y : ℝ, (∫ x, D false a (x, y)) = 0 from
      fun y => hinner (0, y), integral_zero]
  · rw [integral_prod _ hint]
    simp only [show ∀ x : ℝ, (∫ y, D true a (x, y)) = 0 from
      fun x => hinner (x, 0), integral_zero]

noncomputable def flux (i : Bool) (u v η : Plane → ℝ) (p : Plane) : ℝ :=
  (v p / u p * (u p * D i v p - v p * D i u p)) * (η p * η p)

noncomputable def energy (η : Plane → ℝ) (p : Plane) : ℝ :=
  D false η p ^ 2 + D true η p ^ 2

lemma flux_smooth (i : Bool) {u v η : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (he : ContDiff ℝ 1 η) (hup : ∀ p, 0 < u p) :
    ContDiff ℝ 1 (flux i u v η) := by
  have hu' := hu.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  have hv' := hv.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  exact ((hv'.div hu' fun p => (hup p).ne').mul
    ((hu'.mul (smooth_D_one i hv)).sub (hv'.mul (smooth_D_one i hu)))).mul (he.mul he)

lemma flux_compact (i : Bool) (u v : Plane → ℝ) {η : Plane → ℝ}
    (hc : HasCompactSupport η) : HasCompactSupport (flux i u v η) := by
  exact (hc.mul_right (f' := η)).mul_left
    (f := fun p => v p / u p * (u p * D i v p - v p * D i u p))

lemma flux_bound (i : Bool) {u v η : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (he : ContDiff ℝ 1 η) (hup : ∀ p, 0 < u p) (p : Plane) :
    v p / u p * (u p * D i (D i v) p - v p * D i (D i u) p) * η p ^ 2 ≤
      D i (flux i u v η) p + v p ^ 2 * D i η p ^ 2 := by
  have U := slice_deriv i (diff_two hu) p
  have V := slice_deriv i (diff_two hv) p
  have U' := slice_deriv i (diff_one (smooth_D_one i hu)) p
  have V' := slice_deriv i (diff_one (smooth_D_one i hv)) p
  have E := slice_deriv i (diff_one he) p
  have H := ((V.div U (by simpa only [line_self] using (hup p).ne')).mul
    ((U.mul V').sub (V.mul U'))).mul (E.mul E)
  simp only [line_self] at H
  have HF := (slice_deriv i (diff_one (flux_smooth i hu hv he hup)) p).unique H
  rw [← sub_nonneg]
  suffices h : D i (flux i u v η) p + v p ^ 2 * D i η p ^ 2 -
      v p / u p * (u p * D i (D i v) p - v p * D i (D i u) p) * η p ^ 2 =
      (η p * (u p * D i v p - v p * D i u p) / u p + v p * D i η p) ^ 2 by
    rw [h]
    exact sq_nonneg _
  rw [HF]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, line_self]
  field_simp [(hup p).ne']
  ring

lemma energy_continuous {η : Plane → ℝ} (he : ContDiff ℝ 1 η) :
    Continuous (energy η) :=
  ((continuous_D false he).pow 2).add ((continuous_D true he).pow 2)

lemma energy_compact {η : Plane → ℝ} (hc : HasCompactSupport η) :
    HasCompactSupport (energy η) := by
  have h (i : Bool) : HasCompactSupport (fun p => D i η p ^ 2) := by
    refine (compact_D i hc).mono ?_
    intro p hp hzero
    exact hp (by show D i η p ^ 2 = 0; simp [show D i η p = 0 from hzero])
  exact (h false).add (h true)

lemma energy_integrable {η : Plane → ℝ} (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    Integrable (energy η) volume :=
  (energy_continuous he).integrable_of_hasCompactSupport (energy_compact hc)

lemma compact_sq {η : Plane → ℝ} (hc : HasCompactSupport η) :
    HasCompactSupport (fun p => η p ^ 2) :=
  hc.mono (fun p hp hz => hp (by simp [show η p = 0 from hz]))

lemma weighted_integrable {a b : Plane → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : HasCompactSupport b) : Integrable (fun p => a p * b p) volume :=
  (ha.mul hb).integrable_of_hasCompactSupport (hc.mul_left (f := a))

set_option maxHeartbeats 600000 in
lemma estimate {f g u v η : Plane → ℝ} (hf : Continuous f)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hup : ∀ p, 0 < u p)
    (hlu : ∀ p, laplacian u p = g p * u p)
    (hlv : ∀ p, laplacian v p = (f p + g p) * v p)
    (he : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    (∫ p, f p * v p ^ 2 * η p ^ 2) ≤ ∫ p, v p ^ 2 * energy η p := by
  let A := D false (flux false u v η)
  let B := D true (flux true u v η)
  let T : Plane → ℝ := fun p => v p ^ 2 * energy η p
  have hiA : Integrable A volume :=
    (continuous_D false (flux_smooth false hu hv he hup)).integrable_of_hasCompactSupport
      (compact_D false (flux_compact false u v hc))
  have hiB : Integrable B volume :=
    (continuous_D true (flux_smooth true hu hv he hup)).integrable_of_hasCompactSupport
      (compact_D true (flux_compact true u v hc))
  have hiT : Integrable T volume :=
    weighted_integrable (hv.continuous.pow 2) (energy_continuous he) (energy_compact hc)
  have hleft : Integrable (fun p => f p * v p ^ 2 * η p ^ 2) volume :=
    weighted_integrable (hf.mul (hv.continuous.pow 2)) (he.continuous.pow 2) (compact_sq hc)
  have hp (p : Plane) : f p * v p ^ 2 * η p ^ 2 ≤ A p + B p + T p := by
    have H := add_le_add (flux_bound false hu hv he hup p) (flux_bound true hu hv he hup p)
    have hL : v p / u p *
        (u p * (D false (D false v) p + D true (D true v) p) -
        v p * (D false (D false u) p + D true (D true u) p)) * η p ^ 2 =
        f p * v p ^ 2 * η p ^ 2 := by
      rw [← lap_eq hv, ← lap_eq hu, hlv, hlu]
      field_simp [(hup p).ne']
      ring
    have hs : A p + B p + T p =
        (D false (flux false u v η) p + v p ^ 2 * D false η p ^ 2) +
        (D true (flux true u v η) p + v p ^ 2 * D true η p ^ 2) := by
      dsimp only [A, B, T, energy]
      ring
    rw [hs]
    apply le_trans _ H
    rw [← hL]
    apply le_of_eq
    ring
  have h := integral_mono hleft ((hiA.add hiB).add hiT) hp
  change _ ≤ ∫ p, (A p + B p) + T p at h
  have hab := integral_add hiA hiB
  have habt := integral_add (hiA.add hiB) hiT
  simp only [Pi.add_apply] at habt
  rw [habt, hab] at h
  have hA : (∫ p, A p) = 0 :=
    integral_D_zero false (flux_smooth false hu hv he hup) (flux_compact false u v hc)
  have hB : (∫ p, B p) = 0 :=
    integral_D_zero true (flux_smooth true hu hv he hup) (flux_compact true u v hc)
  simpa only [hA, hB, add_zero, zero_add] using h

lemma continuous_f {f g u v : Plane → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ p, 0 < u p) (hvp : ∀ p, 0 < v p)
    (hlu : ∀ p, laplacian u p = g p * u p)
    (hlv : ∀ p, laplacian v p = (f p + g p) * v p) : Continuous f := by
  have h (a : Plane → ℝ) (ha : ContDiff ℝ 2 a) : Continuous (laplacian a) := by
    have he := funext (lap_eq ha)
    rw [he]
    exact (continuous_D false (smooth_D_one false ha)).add
      (continuous_D true (smooth_D_one true ha))
  have he : f = fun p => laplacian v p / v p - laplacian u p / u p := by
    funext p
    rw [hlv, hlu, mul_div_cancel_right₀ _ (hvp p).ne', mul_div_cancel_right₀ _ (hup p).ne']
    ring
  rw [he]
  exact ((h v hv).div hv.continuous fun p => (hvp p).ne').sub
    ((h u hu).div hu.continuous fun p => (hup p).ne')

def bump : ContDiffBump (0 : Plane) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def scaled (r : ℝ) (p : Plane) : ℝ := bump (r⁻¹ • p)

lemma scaled_smooth (r : ℝ) : ContDiff ℝ 1 (scaled r) := by
  have h : ContDiff ℝ 1 (fun q : Plane => r⁻¹ • q) :=
    (r⁻¹ • ContinuousLinearMap.id ℝ Plane).contDiff
  exact bump.contDiff.comp h

lemma norm_scaled {r : ℝ} (hr : 0 < r) (p : Plane) :
    ‖r⁻¹ • p‖ = ‖p‖ / r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv, mul_comm]

lemma scaled_one {r : ℝ} (hr : 0 < r) {p : Plane} (hp : ‖p‖ ≤ r) :
    scaled r p = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_scaled hr]
  exact (div_le_iff₀ hr).2 (by simpa [bump] using hp)

lemma scaled_zero {r : ℝ} (hr : 0 < r) {p : Plane} (hp : 2 * r ≤ ‖p‖) :
    scaled r p = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, norm_scaled hr]
  exact (le_div_iff₀ hr).2 (by simpa [bump] using hp)

lemma scaled_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (scaled r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * r))
  intro p hp
  exact scaled_zero hr (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hp))

lemma D_scaled (i : Bool) (r : ℝ) (p : Plane) :
    D i (scaled r) p = r⁻¹ * D i bump (r⁻¹ • p) := by
  have H : HasFDerivAt (fun q : Plane => r⁻¹ • q)
      (r⁻¹ • ContinuousLinearMap.id ℝ Plane) p :=
    (ContinuousLinearMap.id ℝ Plane).hasFDerivAt.fun_const_smul r⁻¹
  have Hb : ContDiff ℝ 1 (bump : Plane → ℝ) := bump.contDiff
  have hh := ((diff_one Hb _).hasFDerivAt.comp p H).fderiv
  unfold D scaled
  rw [show (fun q : Plane => bump (r⁻¹ • q)) = (bump : Plane → ℝ) ∘
    (fun q : Plane => r⁻¹ • q) from rfl, hh]
  simp [smul_eq_mul]

lemma energy_scaled {r : ℝ} (hr : 0 < r) :
    (∫ p, energy (scaled r) p) = ∫ p, energy bump p := by
  have h (p : Plane) : energy (scaled r) p = r⁻¹ ^ 2 * energy bump (r⁻¹ • p) := by
    simp only [energy, D_scaled]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_inv_smul]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  rw [hdim, abs_of_nonneg (sq_nonneg r), smul_eq_mul]
  field_simp [hr.ne']

def radius (R : ℝ) (n : ℕ) : ℝ := R * 3 ^ n

lemma radius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < radius R n := by
  unfold radius
  positivity

lemma radius_succ (R : ℝ) (n : ℕ) : radius R (n + 1) = 3 * radius R n := by
  simp only [radius, pow_succ]
  ring

noncomputable def cutoff (R : ℝ) : ℕ → Plane → ℝ
  | 0 => 0
  | n + 1 => cutoff R n + scaled (radius R n)

lemma cutoff_smooth (R : ℝ) (n : ℕ) : ContDiff ℝ 1 (cutoff R n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact ih.add (scaled_smooth _)

lemma cutoff_zero {R : ℝ} (hR : 0 < R) (n : ℕ) (p : Plane)
    (hp : 2 / 3 * radius R n ≤ ‖p‖) : cutoff R n p = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [radius_succ] at hp
    have hr := radius_pos hR n
    have h : 2 * radius R n ≤ ‖p‖ := by linarith
    change cutoff R n p + scaled (radius R n) p = 0
    rw [ih (by linarith), scaled_zero hr h, add_zero]

lemma cutoff_compact {R : ℝ} (hR : 0 < R) (n : ℕ) :
    HasCompactSupport (cutoff R n) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 / 3 * radius R n))
  intro p hp
  apply cutoff_zero hR n p
  exact le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)

lemma cutoff_energy_add {R : ℝ} (hR : 0 < R) (n : ℕ) (p : Plane) :
    energy (cutoff R (n + 1)) p =
      energy (cutoff R n) p + energy (scaled (radius R n)) p := by
  have hadd (i : Bool) : D i (cutoff R (n + 1)) p =
      D i (cutoff R n) p + D i (scaled (radius R n)) p := by
    change D i (cutoff R n + scaled (radius R n)) p = _
    unfold D
    rw [fderiv_add (diff_one (cutoff_smooth R n) p) (diff_one (scaled_smooth _) p)]
    rfl
  have hr := radius_pos hR n
  by_cases hp : ‖p‖ < radius R n
  · have hz (i : Bool) : D i (scaled (radius R n)) p = 0 := by
      apply D_zero_of_eventually_const (c := 1)
      filter_upwards [eventually_eq_of_lt_norm hp] with q hq
      exact scaled_one hr hq.le
    simp only [energy, hadd, hz, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · have hz (i : Bool) : D i (cutoff R n) p = 0 := by
      apply D_zero_of_eventually_const (c := 0)
      have h : 2 / 3 * radius R n < ‖p‖ := by linarith [le_of_not_gt hp]
      filter_upwards [eventually_eq_of_norm_lt h] with q hq
      exact cutoff_zero hR n q hq.le
    simp only [energy, hadd, hz, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)]

lemma cutoff_energy {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∫ p, energy (cutoff R n) p) = (n : ℝ) * ∫ p, energy bump p := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    change (∫ p, energy (Function.const Plane 0) p) = 0
    simp [energy, D]
  | succ n ih =>
    simp_rw [cutoff_energy_add hR n]
    rw [integral_add (energy_integrable (cutoff_smooth R n) (cutoff_compact hR n))
      (energy_integrable (scaled_smooth _) (scaled_compact (radius_pos hR n))),
      ih, energy_scaled (radius_pos hR n), Nat.cast_succ]
    ring

lemma cutoff_lower {R : ℝ} (hR : 0 < R) (n : ℕ) (p : Plane) :
    (n : ℝ) * scaled R p ≤ cutoff R n p := by
  have hb (k : ℕ) : scaled R p ≤ scaled (radius R k) p := by
    cases k with
    | zero => simp [radius]
    | succ k =>
      by_cases hp : 2 * R ≤ ‖p‖
      · rw [scaled_zero hR hp]
        exact bump.nonneg
      · have hk : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
        have hRk : R ≤ radius R k := by
          unfold radius
          nlinarith
        have hpk : ‖p‖ ≤ radius R (k + 1) := by
          rw [radius_succ]
          linarith
        rw [scaled_one (radius_pos hR _) hpk]
        exact bump.le_one
  induction n with
  | zero => simp [cutoff]
  | succ n ih =>
    change ((n + 1 : ℕ) : ℝ) * scaled R p ≤ cutoff R n p + scaled (radius R n) p
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (hb n)

end OMA.Mo132259

open OMA.Mo132259

theorem OMA.solution : type_of% @OMA.S_mo_132259.main := by
  intro f g u v hf hn hu hup hlu hv hvp hlv hb
  obtain ⟨p₀, hp₀⟩ := hn
  have hfcont := continuous_f hu hv hup hvp hlu hlv
  obtain ⟨M, hM⟩ := bddAbove_def.mp hb.bddAbove
  have hbound (p : Plane) : v p ≤ M := hM (v p) ⟨p, rfl⟩
  let R : ℝ := ‖p₀‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let F : Plane → ℝ := fun p => f p * v p ^ 2 * scaled R p ^ 2
  have hFc : Continuous F :=
    (hfcont.mul (hv.continuous.pow 2)).mul ((scaled_smooth R).continuous.pow 2)
  have hFcs : HasCompactSupport F :=
    (compact_sq (scaled_compact hR)).mul_left (f := fun p => f p * v p ^ 2)
  have hFn : 0 ≤ F := fun p => mul_nonneg (mul_nonneg (hf p) (sq_nonneg _)) (sq_nonneg _)
  have hFx : F p₀ ≠ 0 := by
    have H : scaled R p₀ = 1 := scaled_one hR (by dsimp [R]; linarith)
    exact mul_ne_zero (mul_ne_zero hp₀ (pow_ne_zero _ (hvp p₀).ne'))
      (pow_ne_zero _ (by rw [H]; exact one_ne_zero))
  let I : ℝ := ∫ p, F p
  let C : ℝ := ∫ p, energy bump p
  have hI : 0 < I := hFc.integral_pos_of_hasCompactSupport_nonneg_nonzero hFcs hFn hFx
  have hFi : Integrable F volume := hFc.integrable_of_hasCompactSupport hFcs
  have H (n : ℕ) : (n : ℝ) ^ 2 * I ≤ M ^ 2 * ((n : ℝ) * C) := by
    let η := cutoff R n
    have he : ContDiff ℝ 1 η := cutoff_smooth R n
    have hc : HasCompactSupport η := cutoff_compact hR n
    have hl : (n : ℝ) ^ 2 * I ≤ ∫ p, f p * v p ^ 2 * η p ^ 2 := by
      change (n : ℝ) ^ 2 * (∫ p, F p) ≤ _
      rw [← integral_const_mul]
      apply integral_mono (hFi.const_mul _) (weighted_integrable
        (hfcont.mul (hv.continuous.pow 2)) (he.continuous.pow 2) (compact_sq hc))
      intro p
      change (n : ℝ) ^ 2 * F p ≤ f p * v p ^ 2 * η p ^ 2
      have hb₀ : 0 ≤ scaled R p := bump.nonneg
      have hb₁ : 0 ≤ (n : ℝ) * scaled R p := mul_nonneg (Nat.cast_nonneg _) hb₀
      calc
        (n : ℝ) ^ 2 * F p = (f p * v p ^ 2) * ((n : ℝ) * scaled R p) ^ 2 := by
          dsimp only [F]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hb₁ (cutoff_lower hR n p) 2) (mul_nonneg (hf p) (sq_nonneg _))
    have hr : (∫ p, v p ^ 2 * energy η p) ≤ M ^ 2 * ((n : ℝ) * C) := by
      change _ ≤ M ^ 2 * ((n : ℝ) * ∫ p, energy bump p)
      rw [← cutoff_energy hR n, ← integral_const_mul]
      apply integral_mono
        (weighted_integrable (hv.continuous.pow 2) (energy_continuous he) (energy_compact hc))
        ((energy_integrable he hc).const_mul _)
      intro p
      change v p ^ 2 * energy η p ≤ M ^ 2 * energy η p
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hvp p).le (hbound p) 2)
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hl.trans ((estimate hfcont hu hv hup hlu hlv he hc).trans hr)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (M ^ 2 * C / I))
  have hnpos : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hnlarge : M ^ 2 * C < (n : ℝ) * I :=
    (div_lt_iff₀ hI).mp ((le_max_right _ _).trans_lt hn)
  have hbad := mul_lt_mul_of_pos_left hnlarge hnpos
  nlinarith only [H n, hbad]
