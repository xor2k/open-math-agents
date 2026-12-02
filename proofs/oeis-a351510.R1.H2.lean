import OMAReductions.R_oeis_a351510_R1
import Mathlib

open Complex Filter Metric Set MeasureTheory
open scoped Topology FourierTransform NNReal ENNReal

private noncomputable def iter (t : ℂ) : ℕ → ℂ :=
  Nat.rec 0 (fun _ v => (1 + t * (v - 1)) ^ (-(1 : ℂ) / 2))

private noncomputable def rad (t : ℂ) (k : ℕ) : ℂ := 1 - t + t * iter t k

private lemma sqrt_sq' (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt, ← Complex.cpow_nat_mul]
  norm_num

private lemma sqrt_re_pos' {z : ℂ} (hz : z ∈ slitPlane) : 0 < z.sqrt.re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re, Real.sqrt_pos]
  have h := Complex.abs_re_le_norm z
  rw [abs_le] at h
  suffices -‖z‖ ≠ z.re by linarith [lt_of_le_of_ne h.1 this]
  intro he
  have hzsq := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at hzsq
  have him : z.im = 0 := by nlinarith
  rcases Complex.mem_slitPlane_iff.mp hz with h | h
  · linarith [norm_nonneg z]
  · contradiction

private lemma rad_step (t : ℂ) (k : ℕ) :
    rad t (k + 1) = 1 - t + t / (rad t k).sqrt := by
  have ha : 1 + t * (iter t k - 1) = rad t k := by unfold rad; ring
  unfold rad
  change 1 - t + t * (1 + t * (iter t k - 1)) ^ (-(1:ℂ)/2) = _
  rw [ha, neg_div, Complex.cpow_neg, Complex.sqrt, div_eq_mul_inv, one_mul, div_eq_mul_inv]
  rfl

private lemma disk_iterates {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1))
    (hf : F 0 = 0) (hder : ‖deriv F 0‖ < 1)
    {x : ℂ} (hx : ‖x‖ < 1) :
    Tendsto (fun k : ℕ => F^[k] x) atTop (𝓝 0) := by
  let D := dslope F 0
  have hD : ∀ z ∈ ball (0 : ℂ) 1, ‖D z‖ ≤ 1 := by
    intro z hz
    have hm' : MapsTo F (ball 0 1) (closedBall (F 0) 1) := by
      rw [hf]
      exact fun _ hw => ball_subset_closedBall (hm hw)
    simpa [D] using Complex.norm_dslope_le_div_of_mapsTo_ball hd hm' hz
  have hDd : DifferentiableOn ℂ D (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).2 hd
  have hstrict : ∀ z ∈ ball (0 : ℂ) 1, ‖D z‖ < 1 := by
    intro z hz
    by_contra! hn
    have hmax : IsMaxOn (norm ∘ D) (ball 0 1) z :=
      isMaxOn_iff.mpr fun w hw => (hD w hw).trans hn
    have he := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hDd hz hmax
      (mem_ball_self zero_lt_one)
    have hzero : ‖D 0‖ < 1 := by simpa [D] using hder
    change ‖D 0‖ = ‖D z‖ at he
    linarith
  have hxd : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖x‖ := mem_closedBall_self (norm_nonneg x)
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).exists_isMaxOn
    ⟨0, hxd⟩ (hDd.continuousOn.norm.mono (closedBall_subset_ball hx))
  let q := ‖D y‖
  have hq : q < 1 := hstrict y (closedBall_subset_ball hx hy)
  have hstep : ∀ z : ℂ, ‖z‖ ≤ ‖x‖ → ‖F z‖ ≤ q * ‖z‖ := by
    intro z hz
    by_cases h : z = 0
    · simp [h, hf]
    have he : D z = z⁻¹ * F z := by simp [D, dslope_of_ne _ h, hf, slope_def_module]
    have hh := isMaxOn_iff.mp hymax z (by simpa using hz)
    change ‖D z‖ ≤ q at hh
    rw [he, norm_mul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr h)] at hh
    exact hh
  have hbound (k : ℕ) : ‖F^[k] x‖ ≤ q ^ k * ‖x‖ ∧ ‖F^[k] x‖ ≤ ‖x‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hb := hstep _ ih.2
      have hqn : 0 ≤ q := norm_nonneg _
      rw [Function.iterate_succ_apply'] 
      constructor
      · calc
          _ ≤ q * ‖F^[k] x‖ := hb
          _ ≤ q * (q ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih.1 hqn
          _ = _ := by ring
      · exact hb.trans (by nlinarith [norm_nonneg (F^[k] x), ih.2, hq.le])
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun k => (hbound k).1)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).mul_const ‖x‖

private lemma halfPlane_iterates {F : ℂ → ℂ} {u x : ℂ}
    (hu : 0 < u.re) (hx : 0 < x.re)
    (hd : DifferentiableOn ℂ F {z | 0 < z.re})
    (hm : MapsTo F {z | 0 < z.re} {z | 0 < z.re})
    (hf : F u = u) (hder : ‖deriv F u‖ < 1) :
    Tendsto (fun k : ℕ => F^[k] x) atTop (𝓝 u) := by
  let A := fun z : ℂ => (z - u) / (z + star u)
  let B := fun w : ℂ => (u + w * star u) / (1 - w)
  have hplus : ∀ z : ℂ, 0 < z.re → z + star u ≠ 0 := by
    intro z hz he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hminus : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ≠ 0 := by
    intro w hw he
    have e : w = 1 := by exact (sub_eq_zero.mp he).symm
    simp [e] at hw
  have hAB : ∀ z : ℂ, 0 < z.re → B (A z) = z := by
    intro z hz
    have hsum := hplus z hz
    have hsum' := hplus u hu
    have hn : 1 - A z ≠ 0 := by
      intro he
      have he' : 1 = A z := sub_eq_zero.mp he
      have := (eq_div_iff hsum).mp he'
      simp only [one_mul] at this
      apply hsum'
      linear_combination this
    change (u + A z * star u) / (1 - A z) = z
    apply (div_eq_iff hn).mpr
    dsimp [A]
    field_simp [show z + (starRingEnd ℂ) u ≠ 0 from hsum]
    ring
  have hA : ∀ z : ℂ, 0 < z.re → ‖A z‖ < 1 := by
    intro z hz
    change ‖(z - u) / (z + star u)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hplus z hz))]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, star_def, conj_re, conj_im]
    nlinarith [mul_pos hz hu]
  have hB : ∀ w : ℂ, ‖w‖ < 1 → 0 < (B w).re := by
    intro w hw
    have hw2 : w.re * w.re + w.im * w.im < 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    have e : (B w).re = (u.re * (1 - (w.re * w.re + w.im * w.im))) /
        Complex.normSq (1 - w) := by
      dsimp [B]
      rw [Complex.div_re, ← add_div]
      congr 1
      simp only [sub_re, sub_im, one_re, one_im, add_re, mul_re, mul_im, add_im,
        conj_re, conj_im]
      ring
    rw [e]
    exact div_pos (mul_pos hu (by linarith)) (Complex.normSq_pos.mpr (hminus w hw))
  have hAu : A u = 0 := by simp [A]
  have hB0 : B 0 = u := by simp [B]
  have hdA : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ A z := by
    intro z hz
    exact (differentiableAt_id.sub_const u).div (differentiableAt_id.add_const _) (hplus z hz)
  have hdB : ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ B w := by
    intro w hw
    exact ((differentiableAt_id.mul_const _).const_add _).div
      (differentiableAt_id.const_sub _) (hminus w hw)
  have hdo : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  let G := A ∘ F ∘ B
  have hG0 : G 0 = 0 := by simp [G, hB0, hf, hAu]
  have hGm : MapsTo G (ball 0 1) (ball 0 1) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hFw : 0 < (F (B w)).re := hm (hB w hw')
    simpa [G] using hA (F (B w)) hFw
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hBw := hB w hw'
    exact ((hdA _ (hm hBw)).comp w (((hd (B w) hBw).differentiableAt
      (hdo.mem_nhds hBw)).comp w (hdB w hw'))).differentiableWithinAt
  have hprod : deriv B 0 * deriv A u = 1 := by
    have e : B ∘ A =ᶠ[𝓝 u] id := by
      filter_upwards [hdo.mem_nhds hu] with z hz
      exact hAB z hz
    have hh := (hdB 0 (by simp)).hasDerivAt
    have hh' := (hdA u hu).hasDerivAt
    rw [← hAu] at hh
    have he := ((hh.comp u hh').congr_of_eventuallyEq e.symm).deriv
    rw [hAu, (hasDerivAt_id u).deriv] at he
    exact he.symm
  have hGder : deriv G 0 = deriv F u := by
    have hFd := (hd u hu).differentiableAt (hdo.mem_nhds hu)
    have hBd := (hdB 0 (by simp)).hasDerivAt
    have hAd := (hdA u hu).hasDerivAt
    have hh : HasDerivAt (F ∘ B) (deriv F u * deriv B 0) 0 := by
      exact (hB0 ▸ hFd.hasDerivAt : HasDerivAt F (deriv F u) (B 0)).comp 0 hBd
    have ha : HasDerivAt A (deriv A u) ((F ∘ B) 0) := by
      simpa [hB0, hf] using hAd
    rw [(ha.comp 0 hh).deriv]
    linear_combination deriv F u * hprod
  have hmem (n : ℕ) : 0 < (F^[n] x).re := hm.iterate n hx
  have hiter (n : ℕ) : G^[n] (A x) = A (F^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, G, Function.comp_apply, hAB _ (hmem n)]
  have ht := disk_iterates hGd hGm hG0 (hGder ▸ hder) (hA x hx)
  have hc := ((hdB 0 (by simp)).continuousAt.tendsto.comp ht).congr
    (fun n => show B (G^[n] (A x)) = F^[n] x by rw [hiter, hAB _ (hmem n)])
  simpa [hB0] using hc

private lemma rad_zero (t : ℂ) : rad t 0 = 1 - t := by simp [rad, iter]

private lemma rad_first_slit {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    rad t 0 ∈ slitPlane := by
  rw [rad_zero]
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hle := (le_abs_self t.re).trans ((Complex.abs_re_le_norm t).trans ht)
  simp only [sub_re, one_re]
  by_contra! he
  have hre : t.re = 1 := by linarith
  have hs := Complex.normSq_eq_norm_sq t
  rw [Complex.normSq_apply, hre] at hs
  have hi : t.im = 0 := by nlinarith [norm_nonneg t]
  apply hne
  apply Complex.ext <;> simp [hre, hi]

/-- Division by the square root of the parameter puts the radicand map in a right half-plane. -/
private lemma rad_convergence {t : ℂ} (ht : ‖t‖ ≤ 1) (ht1 : t ≠ 1) :
    (∀ k : ℕ, rad t k ∈ slitPlane) ∧ Tendsto (rad t) atTop (𝓝 1) := by
  have hz0 := rad_first_slit ht ht1
  by_cases htSlit : t ∈ slitPlane
  · let q := t.sqrt
    have hq : 0 < q.re := sqrt_re_pos' htSlit
    have hq0 : q ≠ 0 := by intro e; simp [e] at hq
    have hqq : q * q = t := by simpa [q, pow_two] using sqrt_sq' t
    have hq2 : Complex.normSq q ≤ 1 := by
      simpa [← norm_mul, hqq, Complex.normSq_eq_norm_sq, pow_two] using ht
    have hqin : 0 < (1 / q).re := by
      rw [one_div, Complex.inv_re]
      exact div_pos hq (Complex.normSq_pos.mpr hq0)
    have heps : 0 ≤ ((1 - t) / q).re := by
      have h : (1 - t) / q = 1 / q - q := by
        rw [← hqq, sub_div, mul_div_cancel_right₀ _ hq0]
      rw [h, sub_re, one_div, Complex.inv_re, sub_nonneg]
      exact (le_div_iff₀ (Complex.normSq_pos.mpr hq0)).mpr
        (by nlinarith)
    have hslit : ∀ w : ℂ, 0 < w.re → q * w ∈ slitPlane := by
      intro w hw
      by_contra! hn
      rcases (not_or.mp (Complex.mem_slitPlane_iff.not.mp hn)) with ⟨hr, hi⟩
      rw [not_not] at hi
      have eq : q * w / q = w := by rw [mul_comm, mul_div_cancel_right₀ _ hq0]
      have he := congrArg Complex.re eq
      rw [Complex.div_re, hi, zero_mul, zero_div, add_zero] at he
      exact hw.not_ge (he ▸ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt hr) hq.le) (Complex.normSq_nonneg _))
    have hpos : ∀ z : ℂ, z ∈ slitPlane → 0 ≤ (z / q).re →
        0 < (q / z.sqrt).re := by
      intro z hz hr
      have hs := sqrt_re_pos' hz
      have hs0 : z.sqrt ≠ 0 := by intro e; simp [e] at hs
      have h := (sqrt_sq' z).symm
      rw [Complex.div_re, ← add_div] at hr ⊢
      have he : 0 ≤ z.re * q.re + z.im * q.im :=
        (div_nonneg_iff.mp hr).elim And.left (fun h => False.elim
          ((Complex.normSq_pos.mpr hq0).not_ge h.2))
      rw [h, pow_two, mul_re, mul_im] at he
      apply div_pos _ (Complex.normSq_pos.mpr hs0)
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hn,
        mul_pos hq (Complex.normSq_pos.mpr hs0), Complex.normSq_apply z.sqrt]
    let F := fun w : ℂ => (1 - t) / q + q / (q * w).sqrt
    have hFstep (k : ℕ) : rad t (k + 1) / q = F (rad t k / q) := by
      rw [rad_step, add_div]
      dsimp [F]
      have e : q * (rad t k / q) = rad t k := by field_simp
      rw [e]
      have ee : t / (rad t k).sqrt / q = q / (rad t k).sqrt := by
        conv_lhs => rw [← hqq]
        rw [div_right_comm, mul_div_cancel_left₀ _ hq0]
        rw [hqq]
      rw [ee]
    have hFm : MapsTo F {z | 0 < z.re} {z | 0 < z.re} := by
      intro w hw
      change 0 < w.re at hw
      have h : q * w / q = w := by rw [mul_comm, mul_div_cancel_right₀ _ hq0]
      exact add_pos_of_nonneg_of_pos heps (hpos _ (hslit w hw) (by simpa [h] using hw.le))
    have hFd : DifferentiableOn ℂ F {z | 0 < z.re} := by
      intro w hw
      have hz := hslit w hw
      have hn : (q * w).sqrt ≠ 0 := by
        have hp := sqrt_re_pos' hz
        intro e
        simp [e] at hp
      exact ((differentiableAt_const _).div
        ((Complex.differentiableAt_sqrt hz).comp w (differentiableAt_id.const_mul q))
        hn).const_add _ |>.differentiableWithinAt
    have hpart : q * (1 / q) = 1 := by field_simp
    have hFfix : F (1 / q) = 1 / q := by
      dsimp [F]
      rw [hpart, Complex.sqrt_one, div_one, ← hqq]
      field_simp
      ring
    have hFder : HasDerivAt F (-t / 2) (1 / q) := by
      have hs := Complex.hasDerivAt_sqrt (show (1 : ℂ) ∈ slitPlane from one_mem_slitPlane)
      have hs' : HasDerivAt Complex.sqrt (1 / 2) (q * (1 / q)) := by
        rw [hpart]
        simpa using hs
      have hh := hs'.comp (1 / q) ((hasDerivAt_id (1 / q)).const_mul q)
      have hn : (q * (1 / q)).sqrt ≠ 0 := by rw [hpart]; simp
      have hc := (hasDerivAt_const (1 / q) q).div hh hn
      convert hc.const_add ((1 - t) / q) using 1 <;> try rfl
      simp only [Function.comp_apply, hpart, Complex.sqrt_one, mul_one,
        zero_sub, one_pow, div_one]
      rw [← hqq]
      ring
    have hx : 0 < (rad t 1 / q).re := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, hFstep]
      change 0 < ((1 - t) / q + q / (q * (rad t 0 / q)).sqrt).re
      have eq : q * (rad t 0 / q) = rad t 0 := by field_simp
      rw [eq, add_re]
      exact add_pos_of_nonneg_of_pos heps
        (hpos _ hz0 (by simpa only [rad_zero] using heps))
    have hiterate (k : ℕ) : rad t (k + 1) / q = F^[k] (rad t 1 / q) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [hFstep, ih, Function.iterate_succ_apply']
    have harg (k : ℕ) : 0 < (rad t (k + 1) / q).re := by
      rw [hiterate]
      exact hFm.iterate k hx
    constructor
    · intro k
      cases k with
      | zero => exact hz0
      | succ k =>
        have eq : q * (rad t (k + 1) / q) = rad t (k + 1) := by field_simp
        simpa only [eq] using hslit _ (harg k)
    · have hd : ‖deriv F (1 / q)‖ < 1 := by
        rw [hFder.deriv, norm_div, norm_neg]
        norm_num
        linarith
      have hf := halfPlane_iterates hqin hx hFd hFm hFfix hd
      apply (tendsto_add_atTop_iff_nat 1).mp
      have hf' := (hf.congr fun k => (hiterate k).symm).const_mul q
      rw [hpart] at hf'
      exact hf'.congr (fun k => by field_simp)
  · have hre : t.re ≤ 0 := le_of_not_gt ((not_or.mp (Complex.mem_slitPlane_iff.not.mp htSlit)).1)
    have him : t.im = 0 := not_not.mp ((not_or.mp (Complex.mem_slitPlane_iff.not.mp htSlit)).2)
    let a := -t.re
    have ha : 0 ≤ a := neg_nonneg.mpr hre
    have ha1 : a ≤ 1 := by linarith [(Complex.abs_re_le_norm t).trans ht, neg_le_abs t.re]
    have hta : t = (-a : ℝ) := by apply Complex.ext <;> simp [a, him]
    have hrec (k : ℕ) : ∃ x : ℝ, rad t k = (x : ℂ) ∧ 1 ≤ x ∧
        x - 1 ≤ (1 / 2 : ℝ) ^ k * a := by
      induction k with
      | zero =>
        refine ⟨1 + a, ?_, by linarith, by simp⟩
        rw [rad_zero, hta]
        push_cast
        ring
      | succ k ih =>
        obtain ⟨x, hx, hx1, hxb⟩ := ih
        have hr : 1 ≤ Real.sqrt x := by
          simpa using Real.sqrt_le_sqrt hx1
        have hsr : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
        have hs : (rad t k).sqrt = (Real.sqrt x : ℂ) := by
          rw [hx, Complex.sqrt_of_nonneg]
          · simp
          · exact RCLike.nonneg_iff_exists_ofReal.mpr ⟨x, by linarith, rfl⟩
        refine ⟨1 + a - a / Real.sqrt x, ?_, ?_, ?_⟩
        · rw [rad_step, hs, hta]
          push_cast
          ring
        · have h : a / Real.sqrt x ≤ a := (div_le_iff₀ (by linarith)).mpr
              (by nlinarith)
          linarith
        · have h : 1 + a - a / Real.sqrt x - 1 =
              a * (x - 1) / (Real.sqrt x * (Real.sqrt x + 1)) := by
            conv_rhs => rw [show x - 1 = (Real.sqrt x) ^ 2 - 1 by rw [hsr]]
            field_simp [show Real.sqrt x ≠ 0 by linarith,
              show Real.sqrt x + 1 ≠ 0 by linarith]
            ring
          rw [h, pow_succ]
          calc
            _ ≤ (x - 1) / 2 := by
              apply (div_le_iff₀ (by positivity : 0 < Real.sqrt x * (Real.sqrt x + 1))).mpr
              have hden : 2 ≤ Real.sqrt x * (Real.sqrt x + 1) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hx1),
                mul_le_mul_of_nonneg_left hden (show 0 ≤ (x - 1) / 2 by positivity)]
            _ ≤ _ := by nlinarith
    have hn (k : ℕ) : ‖rad t k - 1‖ ≤ (1 / 2 : ℝ) ^ k * a := by
      obtain ⟨x, hx, hx1, hb⟩ := hrec k
      rw [hx, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx1)]
      exact hb
    refine ⟨fun k => ?_, ?_⟩
    · obtain ⟨x, hx, hx1, _⟩ := hrec k
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [hx] using zero_lt_one.trans_le hx1))
    · rw [tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_eq_norm]
      apply squeeze_zero (fun _ => norm_nonneg _) hn
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const a

private noncomputable def lam (t : ℂ) : ℂ := -t / 2

private noncomputable def normalized (k : ℕ) (t : ℂ) : ℂ := (1 - iter t k) / lam t ^ k

private noncomputable def B (b : ℕ → ℂ) (t : ℂ) : ℂ :=
  if t = 0 then b 0 else limUnder atTop (fun k => normalized k t)

private lemma B_of_tendsto (b : ℕ → ℂ) {t L : ℂ} (ht : t ≠ 0)
    (hL : Tendsto (fun k => normalized k t) atTop (𝓝 L)) : B b t = L := by
  rw [B, if_neg ht]
  exact hL.limUnder_eq

private lemma norm_lam (t : ℂ) : ‖lam t‖ = ‖t‖ / 2 := by
  simp [lam]

private lemma lam_ne_zero {t : ℂ} (ht : t ≠ 0) : lam t ≠ 0 := by
  simp [lam, ht]

private lemma iter_step (t : ℂ) (k : ℕ) :
    iter t (k + 1) = (1 + t * (iter t k - 1)) ^ (-(1 : ℂ) / 2) := rfl

private lemma rad_form (t : ℂ) (k : ℕ) :
    rad t k = 1 + t * (iter t k - 1) := by unfold rad; ring

private lemma iter_diff {t : ℂ} {n : ℕ} (h : ∀ k < n, rad t k ∈ slitPlane) :
    DifferentiableAt ℂ (fun z => iter z n) t := by
  induction n with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    have hd := ih (fun k hk => h k (by omega))
    have hh := ((differentiableAt_id.mul (hd.sub_const 1)).const_add 1)
    exact hh.cpow_const (rad_form t n ▸ h n (by omega))

private lemma one_add_slit {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by
    simp only [add_re, one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]))

private lemma local_radical :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ δ < 1 ∧ ∀ w : ℂ, ‖w‖ < δ →
      ‖(1 + w) ^ (-(1 : ℂ) / 2) - 1‖ ≤ (3/5 : ℝ) * ‖w‖ ∧
      ‖(1 + w) ^ (-(1 : ℂ) / 2) - 1 + w / 2‖ ≤ M * ‖w‖ ^ 2 := by
  let f : ℂ → ℂ := fun w => (1 + w) ^ (-(1 : ℂ) / 2) - 1
  let g := dslope f 0
  let h := dslope g 0
  have hf0 : f 0 = 0 := by simp [f]
  have hd : DifferentiableOn ℂ f (ball 0 1) := by
    intro w hw
    exact ((differentiableWithinAt_id.const_add 1).cpow_const
      (one_add_slit (by simpa using hw))).sub_const 1
  have hdf : HasDerivAt f (-(1 : ℂ) / 2) 0 := by
    have hh := ((hasDerivAt_id (0 : ℂ)).const_add 1).cpow_const (c := -(1 : ℂ) / 2)
      (show (1 : ℂ) + id 0 ∈ slitPlane by simp)
    simpa [f] using hh.sub_const 1
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).2 hd
  have hh : DifferentiableOn ℂ h (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).2 hg
  have hg0 : g 0 = -(1 : ℂ) / 2 := by simp [g, hdf.deriv]
  let M := ‖h 0‖ + 1
  have hgC := (hg.differentiableAt (ball_mem_nhds _ zero_lt_one)).continuousAt.norm
  have hhC := (hh.differentiableAt (ball_mem_nhds _ zero_lt_one)).continuousAt.norm
  have hG : ∀ᶠ w in 𝓝 (0 : ℂ), ‖g w‖ < 3 / 5 :=
    (tendsto_order.1 hgC.tendsto).2 _ (by rw [hg0, norm_div, norm_neg]; norm_num)
  have hH : ∀ᶠ w in 𝓝 (0 : ℂ), ‖h w‖ < M :=
    (tendsto_order.1 hhC.tendsto).2 _ (by dsimp [M]; linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hG.and hH)
  refine ⟨min δ (1/2), M, lt_min hδ (by norm_num), by dsimp [M]; positivity,
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro w hw
  have ⟨hgB, hhB⟩ := hball w (by simpa using hw.trans_le (min_le_left _ _))
  have hf : f w = w * g w := by
    have e := sub_smul_dslope f 0 w
    simpa [g, hf0, smul_eq_mul] using e.symm
  have hgh : g w = g 0 + w * h w := by
    have e : w * h w = g w - g 0 := by
      simpa [h, smul_eq_mul] using sub_smul_dslope g 0 w
    linear_combination -e
  change ‖f w‖ ≤ _ ∧ ‖f w + w / 2‖ ≤ _
  constructor
  · rw [hf, norm_mul, mul_comm]
    gcongr
  · have eq : f w + w / 2 = w ^ 2 * h w := by rw [hf, hgh, hg0]; ring
    rw [eq, norm_mul, norm_pow, mul_comm]
    gcongr

private lemma normalized_sums {a : ℕ → ℂ} {m : ℕ}
    (hs : Summable fun j : ℕ => a (m + j + 1) - a (m + j)) :
    Tendsto a atTop (𝓝 (a m + ∑' j : ℕ, (a (m+j+1) - a (m+j)))) := by
  have hf := hs.hasSum.tendsto_sum_nat
  have htel (k : ℕ) : a m + (∑ j ∈ Finset.range k, (a (m+j+1) - a (m+j))) =
      a (k + m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      rw [show m + k = k + m by omega, show k + m + 1 = k + 1 + m by omega]
      ring
  exact (tendsto_add_atTop_iff_nat m).mp ((hf.const_add _).congr htel)

/-- Quadratic errors give a locally uniform sum after the orbit enters a neighborhood of 1. -/
private lemma normalized_analytic (b : ℕ → ℂ) {t : ℂ} (ht : t ≠ 0)
    (htn : ‖t‖ < 11 / 10) (hs : ∀ k, rad t k ∈ slitPlane)
    (hc : Tendsto (iter t) atTop (𝓝 1)) :
    AnalyticAt ℂ (B b) t ∧ Tendsto (fun k => normalized k t) atTop (𝓝 (B b t)) := by
  obtain ⟨δ, M, hδ, hM, hδ1, hlocal⟩ := local_radical
  let C : ℝ := 11 / 10
  have hC : 0 < C := by norm_num [C]
  obtain ⟨m, hm⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hc (δ / C) (by positivity))
  have hm' : ‖iter t m - 1‖ < δ / C := by simpa [dist_eq_norm] using hm m le_rfl
  let c : ℝ := ‖t‖ / 2
  have hc0 : 0 < c := by dsimp [c]; exact div_pos (norm_pos_iff.mpr ht) (by norm_num)
  let U := {z : ℂ | c < ‖z‖ ∧ ‖z‖ < C ∧ ‖iter z m - 1‖ < δ / C ∧
    ∀ k < m, rad z k ∈ slitPlane}
  have hU : U ∈ 𝓝 t := by
    have hn' := tendsto_order.1 (continuous_norm.continuousAt (x := t)).tendsto
    have ht1 : c < ‖t‖ := by dsimp [c]; linarith [norm_pos_iff.mpr ht]
    have hmC := ((iter_diff (fun k _ => hs k) (n := m)).continuousAt.sub
      (continuousAt_const (y := (1 : ℂ)))).norm
    have hprev : ∀ᶠ z in 𝓝 t, ∀ k < m, rad z k ∈ slitPlane := by
      clear hm hm' hmC U
      induction m with
      | zero => simp
      | succ m ih =>
        have hd : ContinuousAt (fun z => rad z m) t :=
          ((continuousAt_const.sub continuousAt_id).add
            (continuousAt_id.mul (iter_diff (fun k _ => hs k)).continuousAt))
        filter_upwards [ih, hd.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (hs m))] with z hz hzr
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact hz k h
        · exact hzr
    filter_upwards [hn'.1 _ ht1, hn'.2 _ htn, (tendsto_order.1 hmC.tendsto).2 _ hm', hprev]
      with z hz hzn hzm hzp
    exact ⟨hz, hzn, hzm, hzp⟩
  let W := interior U
  have htW : t ∈ W := mem_interior_iff_mem_nhds.mpr hU
  have hW : IsOpen W := isOpen_interior
  have hδC : 0 < δ / C := by positivity
  have hmul (z : ℂ) (hz : z ∈ U) (y : ℂ) (hy : ‖y‖ < δ/C) : ‖z*y‖ < δ := by
    rw [norm_mul]
    calc
      _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right hz.2.1.le (norm_nonneg _)
      _ < C * (δ/C) := mul_lt_mul_of_pos_left hy hC
      _ = δ := by field_simp
  have hseq (z : ℂ) (hz : z ∈ U) (j : ℕ) :
      ‖iter z (m + j) - 1‖ ≤ ((3/5 : ℝ) * ‖z‖) ^ j * (δ / C) ∧
      ‖iter z (m + j) - 1‖ < δ / C := by
    have hzn : ‖z‖ < 11/10 := hz.2.1
    have hq : (3/5 : ℝ) * ‖z‖ < 1 := by linarith
    have hqn : 0 ≤ (3/5 : ℝ) * ‖z‖ := by positivity
    induction j with
    | zero => exact ⟨by simpa using hz.2.2.1.le, by simpa using hz.2.2.1⟩
    | succ j ih =>
      have hstep := (hlocal _ (hmul z hz _ ih.2)).1
      rw [norm_mul, ← mul_assoc, ← iter_step] at hstep
      rw [← Nat.add_assoc]
      refine ⟨hstep.trans ?_, hstep.trans_lt ?_⟩
      · rw [pow_succ']
        calc
          _ ≤ ((3/5 : ℝ) * ‖z‖) * (((3/5 : ℝ) * ‖z‖) ^ j * (δ / C)) :=
            mul_le_mul_of_nonneg_left ih.1 hqn
          _ = _ := by ring
      · exact (mul_le_of_le_one_left (norm_nonneg _) hq.le).trans_lt ih.2
  have hslit (z : ℂ) (hz : z ∈ U) (k : ℕ) : rad z k ∈ slitPlane := by
    by_cases hk : k < m
    · exact hz.2.2.2 k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
    rw [rad_form]
    exact one_add_slit ((hmul z hz _ (hseq z hz j).2).trans hδ1)
  let D := fun j z => normalized (m+j+1) z - normalized (m+j) z
  let K := M * C^2 * (δ / C)^2 * (2/c)^(m+1)
  have hbound (j : ℕ) (z : ℂ) (hz : z ∈ W) : ‖D j z‖ ≤ K * (4/5 : ℝ)^j := by
    have hzU : z ∈ U := interior_subset hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hc0.trans hzU.1)
    let l := lam z
    have hl : l ≠ 0 := lam_ne_zero hz0
    have hlp : 0 < ‖l‖ := norm_pos_iff.mpr hl
    have hcl : c / 2 < ‖l‖ := by change c/2 < ‖lam z‖; rw [norm_lam]; linarith [hzU.1]
    let w := z * (iter z (m+j) - 1)
    have he : D j z = -((1 + w) ^ (-(1 : ℂ) / 2) - 1 + w / 2) / l^(m+j+1) := by
      change (1 - iter z (m+j+1)) / (l ^ (m+j+1)) -
        (1 - iter z (m+j)) / l ^ (m+j) = _
      rw [iter_step, pow_succ]
      field_simp [hl]
      dsimp [w, l, lam]
      ring
    have hQ : (((3/5 : ℝ) * ‖z‖)^2 / ‖l‖) ≤ 4/5 := by
      change _ / ‖lam z‖ ≤ _
      rw [div_le_iff₀ hlp, norm_lam]
      have hzn : ‖z‖ < 11/10 := hzU.2.1
      nlinarith [mul_le_mul_of_nonneg_right hzn.le (norm_nonneg z)]
    have hInv : ‖l‖⁻¹ ≤ 2 / c := by
      rw [show (2 / c) = (c / 2)⁻¹ by field_simp]
      exact (inv_le_inv₀ hlp (show 0 < c / 2 by positivity)).2 hcl.le
    have hwb : ‖w‖ ≤ C * (((3/5 : ℝ) * ‖z‖)^j * (δ/C)) := by
      dsimp [w]
      rw [norm_mul]
      exact mul_le_mul hzU.2.1.le (hseq z hzU j).1 (norm_nonneg _) hC.le
    rw [he, norm_div, norm_neg, norm_pow]
    calc
      _ ≤ M * ‖w‖ ^ 2 / ‖l‖ ^ (m + j + 1) :=
        div_le_div_of_nonneg_right (hlocal _ (hmul z hzU _ (hseq z hzU j).2)).2 (by positivity)
      _ ≤ M * (C * (((3/5 : ℝ) * ‖z‖)^j * (δ/C)))^2 / ‖l‖ ^ (m+j+1) := by gcongr
      _ = (M * C^2 * (δ/C)^2) * (‖l‖⁻¹)^(m+1) *
          ((((3/5 : ℝ) * ‖z‖)^2 / ‖l‖)^j) := by
        rw [show m + j + 1 = m + 1 + j by omega, pow_add, inv_pow, mul_pow, mul_pow]
        rw [show (((3/5 : ℝ) * ‖z‖)^j)^2 = (((3/5 : ℝ) * ‖z‖)^2)^j by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2], div_pow]
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        ring
      _ ≤ _ := by dsimp [K]; gcongr
  have hdiffN (k : ℕ) : DifferentiableOn ℂ (normalized k) W := by
    intro z hz
    have hzU : z ∈ U := interior_subset hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hc0.trans hzU.1)
    exact (((iter_diff (fun j _ => hslit z hzU j)).const_sub 1).div
      (((differentiableAt_id.neg).div_const 2).pow k) (pow_ne_zero _ (lam_ne_zero hz0))).differentiableWithinAt
  have hS : Summable (fun j : ℕ => K * (4/5 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  let L := fun z => normalized m z + ∑' j, D j z
  have hLd : DifferentiableOn ℂ L W := (hdiffN m).add
    (Complex.differentiableOn_tsum_of_summable_norm hS
      (fun j => (hdiffN _).sub (hdiffN _)) hW hbound)
  have hlim (z : ℂ) (hz : z ∈ W) :
      Tendsto (fun k => normalized k z) atTop (𝓝 (L z)) :=
    normalized_sums (hS.of_norm_bounded (fun j => hbound j z hz))
  have hEq : B b =ᶠ[𝓝 t] L := by
    filter_upwards [hW.mem_nhds htW] with z hz
    have hzU : z ∈ U := interior_subset hz
    exact B_of_tendsto b (norm_pos_iff.mp (hc0.trans hzU.1)) (hlim z hz)
  exact ⟨(hLd.analyticOnNhd hW t htW).congr hEq.symm,
    hEq.eq_of_nhds ▸ hlim t htW⟩

private lemma exp_mem_slit' {z : ℂ} (h : |z.im| < Real.pi) : exp z ∈ slitPlane := by
  have ha := abs_lt.mp h
  have he : (exp z).arg = z.im := by
    rw [← log_im, log_exp ha.1 ha.2.le]
  exact mem_slitPlane_iff_arg.mpr ⟨by rw [he]; exact ha.2.ne, exp_ne_zero _⟩

/-- In logarithmic coordinates, subtracting the linear part bounds the normalized remainder. -/
private lemma near_one (b : ℕ → ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, 1 - t ∈ slitPlane → ‖1-t‖ < δ →
      AnalyticAt ℂ (B b) t ∧ ‖B b t + log (1-t)‖ ≤ 60 * ‖1-t‖ ^ (1/4 : ℝ) := by
  have hepsC : ContinuousAt (fun x : ℝ => x ^ (1/4 : ℝ)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have heps : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), x ^ (1/4 : ℝ) < 1/100 := by
    apply (tendsto_order.1 hepsC.tendsto).2
    norm_num
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.eventually_nhds_iff_ball.mp heps
  let δ := min δ₁ (min (1/20) (Real.exp (-8 * Real.pi)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro t hsl hsmall
  let e := 1 - t
  let d := ‖e‖
  let η := d ^ (1/4 : ℝ)
  let R := -(3/4 : ℝ) * Real.log d
  have hd : 0 < d := norm_pos_iff.mpr (slitPlane_ne_zero hsl)
  have hη : 0 < η := Real.rpow_pos_of_pos hd _
  have hηb : η < 1/100 := by
    apply hδ₁b d
    simpa [abs_of_nonneg hd.le] using hsmall.trans_le (min_le_left _ _)
  have hds : d < 1/20 := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlog : Real.log d < -8 * Real.pi := by
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact (Real.log_lt_iff_lt_exp hd).mpr h
  have hR : 1 < R := by dsimp [R]; nlinarith [Real.pi_gt_three]
  have hηeq : d * Real.exp R = η := by
    rw [show d * Real.exp R = Real.exp (Real.log d + R) by
      rw [Real.exp_add, Real.exp_log hd]]
    rw [show η = Real.exp (Real.log d * (1/4)) from Real.rpow_def_of_pos hd _]
    congr 1
    dsimp [R]
    ring
  have hdη : d ≤ η := by
    rw [← hηeq]
    exact le_mul_of_one_le_right hd.le (Real.one_le_exp (by linarith))
  have hdR : d * R ≤ η := by
    rw [← hηeq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp R]) hd.le
  have htLow : 19/20 < ‖t‖ := by
    have h := norm_add_le t e
    rw [show t + e = 1 by dsimp [e]; ring, norm_one] at h
    linarith
  have htHigh : ‖t‖ < 11/10 := by
    have h := norm_sub_le (1 : ℂ) e
    rw [show 1 - e = t by dsimp [e]; ring, norm_one] at h
    linarith
  have ht0 : t ≠ 0 := norm_pos_iff.mp (by linarith)
  let l := lam t
  have hl0 : l ≠ 0 := lam_ne_zero ht0
  have hl : 19/40 < ‖l‖ := by change _ < ‖lam t‖; rw [norm_lam]; linarith
  let v := fun u : ℂ => e * (exp (-u) - 1)
  let A := fun u : ℂ => log (1 + v u)
  let T := fun u : ℂ => -(u + A u) / 2
  let D := fun u : ℂ => T u - l * u
  have hv : ∀ u : ℂ, ‖u‖ < R → ‖v u‖ ≤ 2 * η := by
    intro u hu
    have he : ‖exp (-u)‖ ≤ Real.exp R := by
      rw [norm_exp, neg_re]
      exact Real.exp_le_exp.mpr ((neg_le_abs u.re).trans
        ((Complex.abs_re_le_norm u).trans hu.le))
    dsimp [v]
    rw [norm_mul]
    calc
      _ ≤ d * (‖exp (-u)‖ + 1) := by gcongr; simpa using norm_sub_le (exp (-u)) 1
      _ ≤ d * Real.exp R + d := by nlinarith [mul_le_mul_of_nonneg_left he hd.le]
      _ ≤ _ := by rw [hηeq]; linarith
  have hA : ∀ u : ℂ, ‖u‖ < R → ‖A u‖ ≤ 3 * η := by
    intro u hu
    exact (norm_log_one_add_half_le_self (show ‖v u‖ ≤ 1/2 by
      linarith [hv u hu])).trans (by linarith [hv u hu])
  have hAd : DifferentiableOn ℂ A (ball 0 R) := by
    intro u hu
    have hu' : ‖u‖ < R := by simpa using hu
    have hvs : 1 + v u ∈ slitPlane := one_add_slit (by linarith [hv u hu'])
    exact ((Complex.differentiableAt_log hvs).comp u (show DifferentiableAt ℂ
      (fun w : ℂ => 1 + e * (exp (-w) - 1)) u by fun_prop)).differentiableWithinAt
  have ha0 : A 0 = 0 := by simp [A, v]
  have hAd0 : HasDerivAt A (-e) 0 := by
    have hExp : HasDerivAt (fun w : ℂ => exp (-w)) (-1) 0 := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_exp (-(0 : ℂ))).comp 0 (hasDerivAt_id (0 : ℂ)).neg
    have H := ((hExp.sub_const 1).const_mul e).const_add 1
    have hs : 1 + e * (exp (-(0 : ℂ)) - 1) ∈ slitPlane := by simp
    have hH : HasDerivAt (fun w : ℂ => 1 + e * (exp (-w) - 1)) (-e) 0 := by
      simpa using H
    have hs' : HasDerivAt log 1 (1 + e * (exp (-(0 : ℂ)) - 1)) := by
      simpa using Complex.hasDerivAt_log hs
    simpa only [A, v, Function.comp_def, one_mul] using hs'.comp 0 hH
  have hd0 : D 0 = 0 := by simp [D, T, ha0]
  have hdD : DifferentiableOn ℂ D (ball 0 R) := by
    exact ((differentiableOn_id.add hAd).neg.div_const 2).sub (differentiableOn_id.const_mul l)
  have hdD0 : HasDerivAt D 0 0 := by
    convert (((hasDerivAt_id (0 : ℂ)).add hAd0).neg.div_const 2).sub
      ((hasDerivAt_id (0 : ℂ)).const_mul l) using 1 <;> try rfl
    dsimp [l, lam, e]
    ring
  have hLinear (u : ℂ) (hu : ‖u‖ < R) : ‖T u‖ ≤ (3/5 : ℝ) * ‖u‖ := by
    have hmap : MapsTo A (ball 0 R) (closedBall (A 0) (3 * η)) := by
      intro w hw
      simpa [ha0] using hA w (by simpa using hw)
    have hb := Complex.dist_le_div_mul_dist_of_mapsTo_ball hAd hmap
      (show u ∈ ball 0 R by simpa using hu)
    have hj : (3 * η) / R ≤ 1/5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hAu : ‖A u‖ ≤ (1/5 : ℝ) * ‖u‖ := by
      simp only [ha0, dist_zero_right] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    dsimp [T]
    rw [norm_div, norm_neg]
    norm_num
    linarith [norm_add_le u (A u)]
  have hQuad (u : ℂ) (hu : ‖u‖ < R) : ‖D u‖ ≤ (2 * η) * (‖u‖ / R)^2 := by
    have hmap : MapsTo D (ball 0 R) (closedBall (D 0) (2 * η)) := by
      intro w hw
      have hw' : ‖w‖ < R := by simpa using hw
      have heq : D w = -(A w + e * w) / 2 := by dsimp [D, T, l, lam, e]; ring
      have hb := norm_add_le (A w) (e * w)
      rw [norm_mul] at hb
      change ‖A w + e * w‖ ≤ ‖A w‖ + d * ‖w‖ at hb
      rw [mem_closedBall, hd0, dist_zero_right, heq, norm_div, norm_neg]
      norm_num
      nlinarith [hA w hw', mul_le_mul_of_nonneg_left hw'.le hd.le]
    have ho : (fun w => D w - D 0) =o[𝓝 0] (fun w : ℂ => ‖w - 0‖ ^ (1 : ℕ)) := by
      simpa using hdD0.isLittleO.norm_right
    simpa [hd0, dist_eq_norm] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hdD hmap ho (show u ∈ ball 0 R by simpa using hu)
  let u : ℕ → ℂ := Nat.rec (-log e / 2) (fun _ w => T w)
  have hu0 : ‖u 0‖ < R ∧ |(u 0).im| ≤ Real.pi / 2 := by
    have him : (u 0).im = -e.arg / 2 := by
      change (-log e / 2).im = _
      rw [show -log e / 2 = -log e * ((1/2 : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    have hre : (u 0).re = -Real.log d / 2 := by
      change (-log e / 2).re = _
      rw [show -log e / 2 = -log e * ((1/2 : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.mul_re, Complex.log_re, div_eq_mul_inv, d]
    have habs : |(u 0).im| ≤ Real.pi / 2 := by
      rw [him, abs_div, abs_neg, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_, habs⟩
    rw [hre, abs_of_pos (by linarith [Real.pi_pos])]
    dsimp [R]
    linarith [Real.pi_pos]
  have hu (k : ℕ) : ‖u k‖ < R ∧ ‖u k‖ ≤ (3/5 : ℝ)^k * R ∧
      |(u k).im| ≤ Real.pi / 2 := by
    induction k with
    | zero => exact ⟨hu0.1, by simpa using hu0.1.le, hu0.2⟩
    | succ k ih =>
      have hlin := hLinear (u k) ih.1
      have h := hA (u k) ih.1
      change ‖T (u k)‖ < R ∧ ‖T (u k)‖ ≤ _ ∧ |(T (u k)).im| ≤ _
      refine ⟨hlin.trans_lt (by linarith [norm_nonneg (u k)]), ?_, ?_⟩
      · rw [pow_succ']
        exact hlin.trans (by rw [mul_assoc]; gcongr; exact ih.2.1)
      · have heq (z : ℂ) : (-z / 2).im = -z.im / 2 := by
          rw [show -z / 2 = -z * ((1/2 : ℝ) : ℂ) by push_cast; ring]
          simp [Complex.mul_im, div_eq_mul_inv]
        rw [show T (u k) = -(u k + A (u k)) / 2 by rfl, heq, abs_div, abs_neg,
          abs_of_pos (by norm_num : 0 < (2 : ℝ)), add_im]
        linarith [abs_add_le (u k).im (A (u k)).im, Complex.abs_im_le_norm (A (u k)),
          ih.2.2, Real.pi_gt_three]
  have hfactor (w : ℂ) (hw : ‖w‖ < R) :
      exp (w + A w) = e + t * exp w := by
    have hs : 1 + v w ∈ slitPlane := one_add_slit (by linarith [hv w hw])
    rw [Complex.exp_add, show A w = log (1 + v w) by rfl,
      Complex.exp_log (slitPlane_ne_zero hs)]
    dsimp [v, e]
    have hex : exp w * exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (1-t) * hex
  have hIm (k : ℕ) : |(u k + A (u k)).im| < Real.pi := by
    rw [add_im]
    linarith [abs_add_le (u k).im (A (u k)).im, (hu k).2.2,
      abs_im_le_norm (A (u k)), hA (u k) (hu k).1, Real.pi_gt_three]
  have hp (k : ℕ) : iter t (k+1) = exp (u k) := by
    induction k with
    | zero =>
      rw [iter_step]
      have h0 : iter t 0 = 0 := rfl
      rw [h0, zero_sub, mul_neg_one, ← sub_eq_add_neg,
        Complex.cpow_def_of_ne_zero (slitPlane_ne_zero hsl)]
      congr 1
      change log e * (-(1:ℂ)/2) = -log e / 2
      ring
    | succ k ih =>
      have hE : exp (u k + A (u k)) = rad t (k+1) := by rw [hfactor _ (hu k).1, rad, ih]
      rw [iter_step, ← rad_form, ← hE, Complex.cpow_def_of_ne_zero (exp_ne_zero _),
        Complex.log_exp (abs_lt.mp (hIm k)).1 (abs_lt.mp (hIm k)).2.le]
      congr 1
      change (u k + A (u k)) * (-(1:ℂ)/2) = -(u k + A (u k)) / 2
      ring
  have hrad (k : ℕ) : rad t (k+1) = exp (u k + A (u k)) := by
    rw [hfactor _ (hu k).1, rad, hp]
  have hRs (k : ℕ) : rad t k ∈ slitPlane := by
    cases k with
    | zero => rwa [rad_zero]
    | succ k =>
      rw [hrad]
      apply exp_mem_slit'
      rw [add_im]
      linarith [abs_add_le (u k).im (A (u k)).im, (hu k).2.2,
        abs_im_le_norm (A (u k)), hA (u k) (hu k).1, Real.pi_gt_three]
  have huLim : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => (hu k).2.1)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3/5 : ℝ))
      (by norm_num : (3/5 : ℝ) < 1)).mul_const R
  have hRlim : Tendsto (rad t) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hAc : ContinuousAt A 0 := (hAd0.continuousAt)
    have hlim := (continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp
      (show Tendsto (fun k => u k + A (u k)) atTop (𝓝 0) by
        simpa [ha0] using huLim.add (hAc.tendsto.comp huLim))
    simpa using hlim.congr (fun k => (hrad k).symm)
  have hitStep (k : ℕ) : iter t (k+1) = ((rad t k).sqrt)⁻¹ := by
    rw [iter_step, ← rad_form, neg_div, Complex.cpow_neg, Complex.sqrt, one_div]
  have hitLim : Tendsto (iter t) atTop (𝓝 1) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h := (Complex.differentiableAt_sqrt one_mem_slitPlane).continuousAt.tendsto.comp hRlim
    simpa using (h.inv₀ (by simp)).congr fun k => (hitStep k).symm
  have hAna := normalized_analytic b ht0 htHigh hRs hitLim
  refine ⟨hAna.1, ?_⟩
  let a := fun k : ℕ => -u k / l^(k+1)
  let Q := fun k : ℕ => a (k+1) - a k
  have hratio : (3/5 : ℝ)^2 / ‖l‖ ≤ 4/5 := by
    apply (div_le_iff₀ (by linarith : 0 < ‖l‖)).mpr
    linarith
  have hb (k : ℕ) : ‖Q k‖ ≤ (10 * η) * (4/5 : ℝ)^k := by
    have eq : Q k = -D (u k) / l^(k+2) := by
      dsimp only [Q, a, D]
      change -T (u k) / l^(k+1+1) - -u k / l^(k+1) = _
      rw [show k+2 = k+1+1 by omega, pow_succ _ (k+1)]
      field_simp [hl0]
      ring
    have hrw : ‖u k‖ / R ≤ (3/5 : ℝ)^k :=
      (div_le_iff₀ (by linarith)).mpr (hu k).2.1
    have hd' : 2 * η / ‖l‖^2 ≤ 10 * η := by
      apply (div_le_iff₀ (by positivity : 0 < ‖l‖^2)).mpr
      have hsq : (19/40 : ℝ)^2 ≤ ‖l‖^2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left hsq hη.le]
    rw [eq, norm_div, norm_neg, norm_pow]
    calc
      _ ≤ (2 * η) * ((3/5 : ℝ)^k)^2 / ‖l‖^(k+2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (hQuad _ (hu k).1).trans (by gcongr)
      _ = (2 * η / ‖l‖^2) * (((3/5 : ℝ)^2 / ‖l‖)^k) := by
        rw [pow_add, show (((3/5 : ℝ)^k)^2) = ((3/5 : ℝ)^2)^k by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]]
        simp only [div_pow]
        field_simp [show ‖l‖ ≠ 0 by positivity]
      _ ≤ _ := by gcongr
  have hsG : Summable (fun k : ℕ => (10 * η) * (4/5 : ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsQ := hsG.of_norm_bounded hb
  have ha := normalized_sums (m := 0) (by simpa [Q] using hsQ)
  have ha' : Tendsto a atTop (𝓝 (a 0 + ∑' k, Q k)) := by simpa [Q] using ha
  have herror : Tendsto (fun k => normalized (k+1) t - a k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hev : ∀ᶠ k in atTop, ‖u k‖ ≤ 1 :=
      (tendsto_order.1 (continuous_norm.continuousAt.tendsto.comp huLim)).2 1 (by simp) |>.mono
        (fun _ h => h.le)
    have hbd : ∀ᶠ k in atTop, ‖normalized (k+1) t - a k‖ ≤
        (R^2 / ‖l‖) * (4/5 : ℝ)^k := by
      filter_upwards [hev] with k hk
      have eq : normalized (k+1) t - a k =
          -(exp (u k) - 1 - u k) / l^(k+1) := by
        unfold normalized
        rw [hp]
        change (1 - exp (u k)) / l^(k+1) - -u k / l^(k+1) = _
        ring
      rw [eq, norm_div, norm_neg, norm_pow]
      calc
        _ ≤ (((3/5 : ℝ)^k)*R)^2 / ‖l‖^(k+1) :=
          div_le_div_of_nonneg_right ((norm_exp_sub_one_sub_id_le hk).trans
            (by gcongr; exact (hu k).2.1)) (by positivity)
        _ = (R^2 / ‖l‖) * (((3/5 : ℝ)^2 / ‖l‖)^k) := by
          rw [pow_succ ‖l‖ k, mul_pow, show (((3/5 : ℝ)^k)^2) = ((3/5 : ℝ)^2)^k by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]]
          simp only [div_pow]
          field_simp [show ‖l‖ ≠ 0 by positivity]
        _ ≤ _ := by gcongr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (4/5 : ℝ))
      (by norm_num : (4/5 : ℝ) < 1)).const_mul (R^2 / ‖l‖)
  have heq : B b t = a 0 + ∑' k, Q k := by
    have hlim := herror.add ha'
    have htL := hAna.2.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique htL (by
      simpa only [Function.comp_def, zero_add, sub_add_cancel] using hlim)
  have hsum : ‖∑' k, Q k‖ ≤ 50 * η := by
    calc
      _ ≤ ∑' k, ‖Q k‖ := norm_tsum_le_tsum_norm (hsQ.norm)
      _ ≤ ∑' k : ℕ, (10 * η) * (4/5 : ℝ)^k :=
        Summable.tsum_le_tsum hb hsQ.norm hsG
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hmain : ‖a 0 + log e‖ ≤ 3 * η := by
    have eq : a 0 + log e = -(e * log e) / t := by
      dsimp [a, u, l, lam, e]
      field_simp [ht0]
      ring
    have hL : ‖log e‖ ≤ 2 * R := by
      have : ‖u 0‖ = ‖log e‖ / 2 := by
        change ‖- log e / 2‖ = _
        rw [norm_div, norm_neg]
        norm_num
      linarith [hu0.1]
    rw [eq, norm_div, norm_neg, norm_mul]
    change d * ‖log e‖ / ‖t‖ ≤ _
    apply (div_le_iff₀ (norm_pos_iff.mpr ht0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL hd.le,
      mul_le_mul_of_nonneg_left htLow.le hη.le]
  rw [heq, add_right_comm]
  change ‖a 0 + log e + (∑' k, Q k)‖ ≤ 60 * η
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def E (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  if z = 1 then 0 else B b z + log (1-z)

private lemma B_series (b : ℕ → ℂ)
    (hb : ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
      ∃ S : ℂ, HasSum (fun n : ℕ => b n*t^n) S ∧
        Tendsto (fun k : ℕ => normalized k t) atTop (𝓝 S)) :
    HasFPowerSeriesAt (B b) (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
  let r : ℝ≥0 := ⟨1/16, by norm_num⟩
  have hr : 0 < r := by change (0 : ℝ) < 1/16; norm_num
  have hrn : ‖(1/16 : ℂ)‖ = (r : ℝ) := by change ‖(1/16 : ℂ)‖ = (1/16 : ℝ); norm_num
  obtain ⟨S, hS, _⟩ := hb (1/16) (by rw [hrn]; exact hr) (by rw [hrn]; change (1/16 : ℝ) < 1/8; norm_num)
  let p := FormalMultilinearSeries.ofScalars ℂ b
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    apply hS.summable.norm.congr
    intro n
    rw [norm_mul, norm_pow, hrn, FormalMultilinearSeries.ofScalars_norm]
  refine ⟨r, hrad, ENNReal.coe_pos.mpr hr, ?_⟩
  intro y hy
  have hyn : ‖y‖ < (r : ℝ) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg _)).1 hy
  rw [zero_add]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  by_cases hy0 : y = 0
  · subst y
    rw [B, if_pos rfl]
    have h := hasSum_single (f := fun n : ℕ => b n * (0 : ℂ)^n) 0
      (fun n hn => by simp [zero_pow hn])
    simpa using h
  · obtain ⟨T, hT, hlim⟩ := hb y (norm_pos_iff.mpr hy0)
      (hyn.trans (by change (1/16 : ℝ) < 1/8; norm_num))
    rw [B_of_tendsto b hy0 hlim]
    exact hT

private lemma E_series (b : ℕ → ℂ)
    (hb : HasFPowerSeriesAt (B b) (FormalMultilinearSeries.ofScalars ℂ b) 0) :
    HasFPowerSeriesAt (E b) (FormalMultilinearSeries.ofScalars ℂ
      (fun n => b n - 1 / (n : ℂ))) 0 := by
  have hlog : HasFPowerSeriesAt (fun z : ℂ => log (1-z))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => -1 / (n : ℂ))) 0 := by
    let u : ℂ →L[ℂ] ℂ := -(ContinuousLinearMap.id ℂ ℂ)
    have h : HasFPowerSeriesAt (fun x : ℂ => log (1+x))
        (FormalMultilinearSeries.ofScalars ℂ (fun n => -(-1 : ℂ)^n / (n : ℂ))) (u 0) := by
      simpa only [map_zero] using hasFPowerSeriesAt_clog_one_add
    have h' := h.compContinuousLinearMap
    have hp (n : ℕ) : (-1 : ℂ)^n * (-(-1 : ℂ)^n / (n : ℂ)) = -1 / (n : ℂ) := by
      rw [← mul_div_assoc, mul_neg, ← mul_pow]
      norm_num
    simpa only [u, FormalMultilinearSeries.ofScalars_comp_neg_id, Pi.smul_apply,
      smul_eq_mul, Function.comp_def, neg_apply,
      ContinuousLinearMap.id_apply, ← sub_eq_add_neg, hp] using h'
  have h := hb.add hlog
  have he : (fun z : ℂ => B b z + log (1-z)) =ᶠ[𝓝 0] E b := by
    filter_upwards [eventually_ne_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with z hz
    simp [E, hz]
  convert h.congr he using 1
  rw [← FormalMultilinearSeries.ofScalars_add]
  congr
  funext n
  simp [sub_eq_add_neg, neg_div]

private noncomputable def arcPoint (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)

private lemma unit_exp (x : ℝ) : arcPoint x = exp ((↑(2 * Real.pi * x) : ℂ) * I) := by
  simp [arcPoint, circleMap]

private lemma unit_norm (x : ℝ) : ‖arcPoint x‖ = 1 := by simp [arcPoint]

private lemma unit_chord (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    4 * min x (1-x) ≤ ‖1 - arcPoint x‖ := by
  rw [← norm_neg, neg_sub, unit_exp, mul_comm (↑(2 * Real.pi * x) : ℂ) I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs]
  have hsin : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1.le) (by nlinarith [Real.pi_pos, hx.2])
  rw [abs_of_nonneg (by positivity)]
  have aux (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
      2 * y ≤ Real.sin (Real.pi * y) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * y by positivity)
      (show Real.pi * y ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp [Real.pi_ne_zero]
  by_cases hx2 : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    linarith [aux x hx.1.le hx2]
  · rw [min_eq_right (by linarith)]
    have heq : Real.sin (Real.pi * (1-x)) = Real.sin (Real.pi*x) := by
      rw [show Real.pi * (1-x) = Real.pi - Real.pi*x by ring, Real.sin_pi_sub]
    linarith [aux (1-x) (by linarith [hx.2]) (by linarith)]

private lemma unit_ne_one (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : arcPoint x ≠ 1 := by
  intro h
  have hc := unit_chord x hx
  rw [h, sub_self, norm_zero] at hc
  exact (not_le_of_gt (by have := hx.1; have := hx.2; positivity :
    0 < 4 * min x (1-x))) hc

private lemma phase_eq (x : ℝ) (n : ℕ) :
    exp ((↑(-2 * Real.pi * (x * n)) : ℂ) * I) = (arcPoint x)⁻¹ ^ n := by
  rw [unit_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma circle_coefficient (f : ℂ → ℂ) (n : ℕ) :
    (cauchyPowerSeries f 0 1 n fun _ => 1) =
      ∫ x : ℝ in 0..1, (arcPoint x)⁻¹ ^ n * f (arcPoint x) := by
  let W := fun θ : ℝ => (circleMap 0 1 θ)⁻¹ ^ n * f (circleMap 0 1 θ)
  have hW := intervalIntegral.smul_integral_comp_mul_left (f := W)
    (a := (0 : ℝ)) (b := 1) (2 * Real.pi)
  have hI : ∀ θ : ℝ, deriv (circleMap 0 1) θ *
      ((1 / (circleMap 0 1 θ - 0)) ^ n * ((circleMap 0 1 θ - 0)⁻¹ * f (circleMap 0 1 θ))) =
        I * W θ := by
    intro θ
    have hn : circleMap 0 1 θ ≠ 0 := by
      intro h
      have hc := norm_circleMap_zero (R := (1 : ℝ)) θ
      simp [h] at hc
    simp only [deriv_circleMap, sub_zero, one_div, W]
    field_simp
  rw [cauchyPowerSeries_apply, circleIntegral]
  simp only [smul_eq_mul]
  simp_rw [hI]
  rw [intervalIntegral.integral_const_mul]
  change (2 * ↑Real.pi * I : ℂ)⁻¹ * (I * (∫ θ : ℝ in 0..2*Real.pi, W θ)) = _
  rw [← show (2 * Real.pi) • (∫ x : ℝ in 0..1, W (2*Real.pi*x)) =
    (∫ θ : ℝ in 0..2*Real.pi, W θ) by simpa using hW, Complex.real_smul]
  change _ = (∫ x : ℝ in 0..1, W (2*Real.pi*x))
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- The Cauchy coefficient formula and integration by parts identify the Fourier trace. -/
private lemma trace_of_boundary (f : ℂ → ℂ) (c : ℕ → ℂ)
    (hs : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0)
    (hc : ContinuousOn f (closedBall 0 1))
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → AnalyticAt ℂ f z)
    (h0 : f 1 = 0)
    (hint : IntegrableOn (fun x => arcPoint x * deriv f (arcPoint x)) (Ioo (0 : ℝ) 1)) :
    ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 0<n → (𝓕 g) (n:ℝ) = (n:ℂ)*c n := by
  let g := (Ioo (0 : ℝ) 1).indicator (fun x => arcPoint x * deriv f (arcPoint x))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioo).2 hint
  refine ⟨g, hg, ?_⟩
  intro n hn
  have hd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f z := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    exact (ha z hz'.le (fun e => by simp [e] at hz')).differentiableAt
  have hC := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := (1 : ℝ≥0)) (s := (∅ : Set ℂ)) countable_empty hc
    (fun z hz => hd z hz.1) (by norm_num)
  have hseries := hC.hasFPowerSeriesAt.eq_formalMultilinearSeries hs
  have hcoeff : c n = ∫ x : ℝ in 0..1, (arcPoint x)⁻¹ ^ n * f (arcPoint x) := by
    rw [← circle_coefficient]
    change c n = (cauchyPowerSeries f 0 (↑(1 : ℝ≥0)) n fun _ => 1)
    rw [hseries, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
  let P := fun x : ℝ => exp ((↑(-2 * Real.pi * (x * n)) : ℂ) * I)
  let W := fun x : ℝ => P x * f (arcPoint x)
  let L : ℂ := 2 * Real.pi * I
  have hP (x : ℝ) : P x = (arcPoint x)⁻¹ ^ n := phase_eq x n
  have hnW : ∀ x : ℝ, ‖P x‖ = 1 := by intro x; simp [hP, unit_norm]
  have hPU : Continuous P := by dsimp [P]; fun_prop
  have hU : Continuous arcPoint := by rw [show arcPoint = fun x => exp ((↑(2*Real.pi*x) : ℂ)*I) from funext unit_exp]; fun_prop
  have hfc : ContinuousOn (f ∘ arcPoint) (Icc (0 : ℝ) 1) :=
    hc.comp hU.continuousOn (fun x _ => by simp [unit_norm])
  have hWc : ContinuousOn W (Icc (0 : ℝ) 1) := hPU.continuousOn.mul hfc
  have hIntW : IntervalIntegrable W volume 0 1 := hWc.intervalIntegrable_of_Icc (by norm_num)
  let V := fun x : ℝ => P x * (arcPoint x * deriv f (arcPoint x))
  have hIntV : IntervalIntegrable V volume 0 1 := by
    have hV : IntegrableOn V (Ioo (0 : ℝ) 1) := by
      refine (show Integrable _ (volume.restrict (Ioo (0 : ℝ) 1)) from hint).mono
        (hPU.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
      filter_upwards with x
      simp [V, hnW]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact hV
  have hUn (x : ℝ) : HasDerivAt arcPoint (L * arcPoint x) x := by
    have h := (hasDerivAt_circleMap 0 1 (2 * Real.pi * x)).scomp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))
    convert h using 1 <;> try rfl
    simp [arcPoint, L, Algebra.smul_def]
    ring
  have hPn (x : ℝ) : HasDerivAt P (-L * (n : ℂ) * P x) x := by
    have harg : HasDerivAt (fun y : ℝ => (↑(-2 * Real.pi * (y * n)) : ℂ) * I)
        (-L * (n : ℂ)) x := by
      have h := (((hasDerivAt_id x).mul_const (n : ℝ)).const_mul (-2 * Real.pi)).ofReal_comp.mul_const I
      convert h using 1 <;> try rfl
      dsimp [L]
      push_cast
      ring
    simpa [P, mul_comm] using harg.cexp
  have hder (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt W (L * V x - (L * (n : ℂ)) * W x) x := by
    have hfd := ((ha (arcPoint x) (by simp [unit_norm]) (unit_ne_one x hx)).differentiableAt).hasDerivAt
    convert (hPn x).mul ((hfd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (hUn x)) using 1 <;> try rfl
    dsimp [V, W, Function.comp_def]
    ring
  have hEnds : W 1 - W 0 = 0 := by
    have h1 : arcPoint 1 = 1 := by rw [unit_exp]; simp
    have hh : arcPoint 0 = 1 := by simp [unit_exp]
    simp [W, h1, hh, h0]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) hWc hder
    ((hIntV.const_mul L).sub (hIntW.const_mul (L * (n : ℂ))))
  have hWint : (∫ x : ℝ in 0..1, W x) = c n := by
    simpa only [W, hP] using hcoeff.symm
  have hL : L ≠ 0 := by
    dsimp [L]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [hEnds, intervalIntegral.integral_sub (hIntV.const_mul L)
    (hIntW.const_mul (L * (n : ℂ))), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hWint, sub_eq_zero] at hFTC
  have hFTC' : (∫ x : ℝ in 0..1, V x) = (n : ℂ) * c n :=
    mul_left_cancel₀ hL (by simpa only [mul_assoc] using hFTC)
  rw [Real.fourier_eq']
  simp_rw [RCLike.inner_apply, conj_trivial, mul_comm (n : ℝ), smul_eq_mul]
  have he : (fun x : ℝ => exp ((↑(-2 * Real.pi * (x*n)) : ℂ) * I) * g x) =
      (Ioo (0 : ℝ) 1).indicator V := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [g, V, P, hx]
  rw [he, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hFTC'

private lemma E_analytic_slit (b : ℕ → ℂ) {z : ℂ}
    (hz : 1-z ∈ slitPlane) (hb : AnalyticAt ℂ (B b) z) :
    AnalyticAt ℂ (E b) z := by
  have hz1 : z ≠ 1 := by
    intro he
    exact slitPlane_ne_zero hz (by simp [he])
  have hh : AnalyticAt ℂ (fun w : ℂ => log (1-w)) z :=
    (analyticAt_clog hz).comp (analyticAt_const.sub analyticAt_id)
  apply (hb.add hh).congr
  filter_upwards [eventually_ne_nhds hz1] with w hw
  simp [E, hw]

private lemma ball_slit {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : ‖w-z‖ < ‖1-z‖) : 1-w ∈ slitPlane := by
  by_contra! hn
  obtain ⟨hr, hi⟩ := not_or.mp (Complex.mem_slitPlane_iff.not.mp hn)
  simp only [sub_re, sub_im, one_re, one_im, zero_sub, neg_eq_zero, not_not] at hr hi
  have hzre : z.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hz)
  have hnorm := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hw
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im,
    one_re, one_im, hi, zero_sub] at hnorm
  have hwr : 1 ≤ w.re := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hwr : 0 ≤ w.re - 1)
    (show 0 ≤ (w.re-z.re)+(1-z.re) by linarith)]

private lemma boundary_deriv_integrable (f : ℂ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → AnalyticAt ℂ f z)
    (hnear : ∀ z : ℂ, 1-z ∈ slitPlane → ‖1-z‖ < δ →
      AnalyticAt ℂ f z ∧ ‖f z‖ ≤ 60 * ‖1-z‖ ^ (1/4 : ℝ)) :
    IntegrableOn (fun x : ℝ => arcPoint x * deriv f (arcPoint x)) (Ioo 0 1) := by
  let C : ℝ := 240 * (2 : ℝ) ^ (1/4 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hclose (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (hzδ : ‖1-z‖ < δ/2) :
      ‖deriv f z‖ ≤ C * ‖1-z‖ ^ (-3/4 : ℝ) := by
    let d := ‖1-z‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
    have hpoint (w : ℂ) (hw : w ∈ ball z (d/2)) :
        AnalyticAt ℂ f w ∧ ‖f w‖ ≤ 60 * (2*d) ^ (1/4 : ℝ) := by
      have hw' : ‖w-z‖ < d/2 := by simpa [dist_eq_norm] using hw
      have hs : 1-w ∈ slitPlane := ball_slit hz (by linarith)
      have hn : ‖1-w‖ < 2*d := by
        have h := norm_sub_le (1-z) (w-z)
        rw [show 1-z-(w-z) = 1-w by ring] at h
        linarith
      have h := hnear w hs (hn.trans (by linarith))
      exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hn.le (by norm_num)) (by norm_num))⟩
    have hfz := (hpoint z (mem_ball_self (by positivity))).2
    have hdiff : DifferentiableOn ℂ f (ball z (d/2)) := fun w hw =>
      (hpoint w hw).1.differentiableAt.differentiableWithinAt
    have hmaps : MapsTo f (ball z (d/2)) (closedBall (f z) (120 * (2*d)^(1/4 : ℝ))) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (f w) (f z), (hpoint w hw).2]
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball hdiff hmaps (by positivity)
    refine h.trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le]
    change _ = C * d ^ (-3/4 : ℝ)
    rw [show (-3/4 : ℝ) = 1/4 - 1 by norm_num, Real.rpow_sub hd, Real.rpow_one]
    dsimp [C]
    ring
  let K := closedBall (0 : ℂ) 1 ∩ {z : ℂ | δ/2 ≤ ‖1-z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const (by fun_prop))
  have hKc : ContinuousOn (fun z => ‖deriv f z‖) K := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa using hz.1
    have hs : z ≠ 1 := by
      intro e
      have hh := hz.2
      simp [e] at hh
      linarith
    exact (ha z hn hs).deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hKc
  let H := fun x : ℝ => max M 0 + C * (x ^ (-3/4 : ℝ) + (1-x)^(-3/4 : ℝ))
  have hInt : IntegrableOn H (Ioo (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hpow := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := (-3/4 : ℝ)) (by norm_num)
    have hreflect : IntervalIntegrable (fun x : ℝ => (1-x)^(-3/4 : ℝ)) volume 0 1 := by
      simpa using (hpow.comp_sub_left 1).symm
    exact (intervalIntegrable_const).add ((hpow.add hreflect).const_mul C)
  have hcont : ContinuousOn (fun x : ℝ => arcPoint x * deriv f (arcPoint x)) (Ioo 0 1) := by
    have hU : Continuous arcPoint := by rw [show arcPoint = _ from funext unit_exp]; fun_prop
    intro x hx
    exact (hU.continuousAt.mul
      ((ha _ (by simp [unit_norm]) (unit_ne_one x hx)).deriv.continuousAt.comp
        hU.continuousAt)).continuousWithinAt
  refine hInt.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul, unit_norm, one_mul]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1-x := sub_pos.mpr hx.2
  have hsum : 0 ≤ x ^ (-3/4 : ℝ) + (1-x)^(-3/4 : ℝ) := by positivity
  by_cases h : ‖1-arcPoint x‖ < δ/2
  · have hd := hclose _ (by simp [unit_norm]) (unit_ne_one x hx) h
    have hmin : min x (1-x) ≤ ‖1-arcPoint x‖ := by
      linarith [unit_chord x hx, (lt_min hx0 hx1).le]
    have hp := Real.rpow_le_rpow_of_nonpos (lt_min hx0 hx1) hmin
      (by norm_num : (-3/4 : ℝ) ≤ 0)
    have hs : (min x (1-x))^(-3/4 : ℝ) ≤ x ^ (-3/4 : ℝ) + (1-x)^(-3/4 : ℝ) := by
      by_cases h : x ≤ 1-x
      · rw [min_eq_left h]; linarith [Real.rpow_nonneg hx1.le (-3/4 : ℝ)]
      · rw [min_eq_right (le_of_not_ge h)]; linarith [Real.rpow_nonneg hx0.le (-3/4 : ℝ)]
    exact hd.trans ((mul_le_mul_of_nonneg_left (hp.trans hs) hC).trans (by dsimp [H]; linarith [le_max_right M 0]))
  · have hmem : arcPoint x ∈ K := ⟨by simp [unit_norm], le_of_not_gt h⟩
    have hb := hM (mem_image_of_mem _ hmem)
    exact hb.trans (by dsimp [H]; linarith [le_max_left M 0, mul_nonneg hC hsum])

theorem OMA.solution : OMA.R_oeis_a351510_R1.H2 := by
  intro b hb
  have hb' := B_series b hb
  have hEs := E_series b hb'
  obtain ⟨δ, hδ, hnear⟩ := near_one b
  have hN (z : ℂ) (hz : 1-z ∈ slitPlane) (h : ‖1-z‖ < δ) :
      AnalyticAt ℂ (E b) z ∧ ‖E b z‖ ≤ 60 * ‖1-z‖ ^ (1/4 : ℝ) := by
    have hbz := hnear z hz h
    have hz1 : z ≠ 1 := fun eq => slitPlane_ne_zero hz (by simp [eq])
    exact ⟨E_analytic_slit b hz hbz.1, by simpa [E, hz1] using hbz.2⟩
  have hA (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : AnalyticAt ℂ (E b) z := by
    by_cases hz0 : z = 0
    · exact hz0 ▸ hEs.analyticAt
    obtain ⟨hsl, hrad⟩ := rad_convergence hz hz1
    have hitS (k : ℕ) : iter z (k+1) = ((rad z k).sqrt)⁻¹ := by
      rw [iter_step, ← rad_form, neg_div, Complex.cpow_neg, Complex.sqrt, one_div]
    have hit : Tendsto (iter z) atTop (𝓝 1) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      have h := (Complex.differentiableAt_sqrt one_mem_slitPlane).continuousAt.tendsto.comp hrad
      simpa using (h.inv₀ (by simp)).congr fun k => (hitS k).symm
    apply E_analytic_slit b (by simpa [rad_zero] using hsl 0)
    exact (normalized_analytic b hz0 (hz.trans_lt (by norm_num)) hsl hit).1
  have hE1 : E b 1 = 0 := by simp [E]
  have hEc : ContinuousOn (E b) (closedBall 0 1) := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa using hz
    by_cases h : z = 1
    · subst z
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let d := min δ ((ε/60) ^ (4 : ℝ))
      have hd : 0 < d := lt_min hδ (Real.rpow_pos_of_pos (by positivity) _)
      refine ⟨d, hd, ?_⟩
      intro w hw hdw
      rw [hE1, dist_zero_right]
      by_cases hw1 : w = 1
      · simpa [hw1, hE1]
      have hwn : ‖w‖ ≤ 1 := by simpa using hw
      have hsw := rad_first_slit hwn hw1
      rw [rad_zero] at hsw
      have hwd : ‖1-w‖ < d := by simpa [dist_eq_norm, norm_sub_rev] using hdw
      refine (hN w hsw (hwd.trans_le (min_le_left _ _))).2.trans_lt ?_
      have hh := Real.rpow_lt_rpow (norm_nonneg _) (hwd.trans_le (min_le_right _ _))
        (by norm_num : 0 < (1/4 : ℝ))
      rw [← Real.rpow_mul (by positivity : 0 ≤ ε / 60), show (4 : ℝ) * (1/4) = 1 by norm_num,
        Real.rpow_one] at hh
      linarith
    · exact (hA z hzn h).continuousAt.continuousWithinAt
  obtain ⟨g, hg, hcoeff⟩ := trace_of_boundary (E b) (fun n => b n - 1/(n:ℂ))
    hEs hEc hA hE1 (boundary_deriv_integrable _ hδ hA hN)
  refine ⟨g, hg, fun n hn => ?_⟩
  rw [hcoeff n hn]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
