import OMAStatements.S_mo_291143

namespace OMA.S_mo_291143_aux

open OMA.S_mo_291143 Set
open scoped ENNReal

private lemma circle_re_sq_add_im_sq (u : Circle) :
    (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have h2 : Complex.normSq (u : ℂ) = ‖(u : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [h1, one_pow, Complex.normSq_apply] at h2
  linarith [sq ((u : ℂ).re), sq ((u : ℂ).im)]

private lemma projection_add_right (u z₁ z₂ : ℂ) :
    projection u (z₁ + z₂) = projection u z₁ + projection u z₂ := by
  unfold projection
  simp only [Complex.add_re, Complex.add_im]
  ring

private lemma projection_sub_right (u z₁ z₂ : ℂ) :
    projection u (z₁ - z₂) = projection u z₁ - projection u z₂ := by
  unfold projection
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma projection_smul_right (u : ℂ) (c : ℝ) (z : ℂ) :
    projection u (c • z) = c * projection u z := by
  unfold projection
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma projection_sub_left (u v z : ℂ) :
    projection (u - v) z = projection u z - projection v z := by
  unfold projection
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma projection_neg_left (u z : ℂ) :
    projection (-u) z = -projection u z := by
  unfold projection
  simp only [Complex.neg_re, Complex.neg_im]
  ring

private lemma projection_self (u : Circle) : projection u u = 1 := by
  unfold projection
  have h := circle_re_sq_add_im_sq u
  linarith [sq ((u : ℂ).re), sq ((u : ℂ).im)]

private lemma projection_le_mul_norm (u z : ℂ) :
    projection u z ≤ ‖u‖ * ‖z‖ := by
  have hnu : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hsq : (projection u z) ^ 2 ≤ (‖u‖ * ‖z‖) ^ 2 := by
    unfold projection
    nlinarith [sq_nonneg (u.re * z.im - u.im * z.re), hnu, hnz]
  have hnn : 0 ≤ ‖u‖ * ‖z‖ := mul_nonneg (norm_nonneg u) (norm_nonneg z)
  exact (abs_le_of_sq_le_sq' hsq hnn).2

private lemma projection_circle_le_norm (u : Circle) (z : ℂ) :
    projection u z ≤ ‖z‖ := by
  have h := projection_le_mul_norm u z
  rwa [Circle.norm_coe, one_mul] at h

private lemma continuous_projection_right (u : ℂ) :
    Continuous (fun z => projection u z) := by
  unfold projection
  exact (continuous_const.mul Complex.continuous_re).add
    (continuous_const.mul Complex.continuous_im)

private lemma continuous_projection_left_circle (z : ℂ) :
    Continuous (fun u : Circle => projection u z) := by
  unfold projection
  exact ((Complex.continuous_re.comp continuous_subtype_val).mul continuous_const).add
    ((Complex.continuous_im.comp continuous_subtype_val).mul continuous_const)

private lemma projection_contact (h k : Circle → ℝ) (u : Circle) :
    projection u (contact h k u) = h u := by
  unfold projection contact
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := circle_re_sq_add_im_sq u
  linear_combination (h u) * h1

private lemma contact_of_projection (p : Circle → ℂ) (u : Circle) :
    contact (fun v => projection v (p v))
      (fun v => projection (Complex.I * (v : ℂ)) (p v)) u = p u := by
  have h1 := circle_re_sq_add_im_sq u
  apply Complex.ext
  · simp only [contact, projection, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (p u).re * h1
  · simp only [contact, projection, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (p u).im * h1

private lemma circle_exp_add_pi (t : ℝ) : Circle.exp (t + Real.pi) = -Circle.exp t := by
  ext
  simp [Circle.exp_add]

private lemma circle_exp_add_two_pi (t : ℝ) :
    Circle.exp (t + 2 * Real.pi) = Circle.exp t := by
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one]

private lemma realized_to_scalar {f : ℝ → ℝ} (hf : Realized f) :
    ScalarCriterion f := by
  rcases hf with ⟨K, p, hK_comp, hK_sc, hK_int, hp, hprof⟩
  let h : Circle → ℝ := fun u => projection u (p u)
  let k : Circle → ℝ := fun u => projection (Complex.I * (u : ℂ)) (p u)
  have hcp : contact h k = p := funext (contact_of_projection p)
  obtain ⟨M₀, hM₀⟩ := hK_comp.isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz => (hM₀ z hz).trans (le_max_left M₀ 0)
  obtain ⟨c, hc⟩ := hK_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  refine ⟨h, k, ⟨M, hM_nn, fun u => ?_⟩, ⟨c, r / 2, half_pos hr, fun u => ?_⟩,
    fun u v => ?_, fun u ε hε => ?_, ?_, ?_, ?_⟩
  · rw [hcp]
    exact hM_bound (p u) (hp u).1
  · have hmem : c + (r / 2) • (u : ℂ) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
        Circle.norm_coe, mul_one]
      exact half_lt_self hr
    have hle := (hp u).2 _ hmem
    rw [projection_add_right, projection_smul_right, projection_self, mul_one] at hle
    exact hle
  · rw [hcp]
    exact (hp u).2 (p v) (hp v).1
  · rw [hcp]
    let K' : Set ℂ := K \ Metric.ball (p u) ε
    have hK'_comp : IsCompact K' := hK_comp.diff Metric.isOpen_ball
    by_cases hne : K'.Nonempty
    · have hpos : ∀ z ∈ K', 0 < h u - projection u z := by
        intro z hz
        have hzK : z ∈ K := hz.1
        have hzne : z ≠ p u := by
          intro heq
          apply hz.2
          rw [heq]
          exact Metric.mem_ball_self hε
        have hle : projection u z ≤ h u := (hp u).2 z hzK
        by_contra hnot
        have heq : projection u z = h u := le_antisymm hle (by linarith)
        have hmid_int : midpoint ℝ z (p u) ∈ interior K :=
          hK_sc.openSegment_subset hzK (hp u).1 hzne (midpoint_mem_openSegment (𝕜 := ℝ) z (p u))
        obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hmid_int)
        have hwK : midpoint ℝ z (p u) + (δ / 2) • (u : ℂ) ∈ K := by
          apply hδball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (half_pos hδ).le, Circle.norm_coe, mul_one]
          exact half_lt_self hδ
        have hmid_proj : projection u (midpoint ℝ z (p u)) = h u := by
          rw [midpoint_eq_smul_add, projection_smul_right, projection_add_right, heq]
          change (2 : ℝ)⁻¹ * (h u + h u) = h u
          ring
        have hw_proj := (hp u).2 _ hwK
        rw [projection_add_right, projection_smul_right, projection_self, mul_one, hmid_proj] at hw_proj
        linarith
      have hcont : ContinuousOn (fun z => h u - projection u z) K' :=
        (continuous_const.sub (continuous_projection_right u)).continuousOn
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK'_comp.exists_isMinOn hne hcont
      let m : ℝ := h u - projection u z₀
      have hm_pos : 0 < m := hpos z₀ hz₀_mem
      refine ⟨(2 * M) / m, div_nonneg (mul_nonneg (by norm_num) hM_nn) hm_pos.le, fun v => ?_⟩
      by_cases hv : p v ∈ Metric.ball (p u) ε
      · rw [Metric.mem_ball, dist_eq_norm] at hv
        have hnn : 0 ≤ h u - projection u (p v) := sub_nonneg.2 ((hp u).2 (p v) (hp v).1)
        have hCnn : 0 ≤ (2 * M) / m := div_nonneg (mul_nonneg (by norm_num) hM_nn) hm_pos.le
        nlinarith [mul_nonneg hCnn hnn]
      · have hvK' : p v ∈ K' := ⟨(hp v).1, hv⟩
        have hm_le : m ≤ h u - projection u (p v) := hz₀_min hvK'
        have hnorm_le : ‖p v - p u‖ ≤ 2 * M := by
          calc ‖p v - p u‖ ≤ ‖p v‖ + ‖p u‖ := norm_sub_le _ _
            _ ≤ M + M := add_le_add (hM_bound _ (hp v).1) (hM_bound _ (hp u).1)
            _ = 2 * M := by ring
        have hmul : 2 * M ≤ ((2 * M) / m) * (h u - projection u (p v)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
          rw [← mul_comm m]
          nlinarith
        linarith
    · refine ⟨0, le_rfl, fun v => ?_⟩
      have hv : p v ∈ Metric.ball (p u) ε := by
        by_contra hnot
        exact hne ⟨p v, (hp v).1, hnot⟩
      rw [Metric.mem_ball, dist_eq_norm] at hv
      linarith
  · rw [hcp]; exact hprof.1
  · rw [hcp]; exact hprof.2.1
  · intro t ht
    rw [hcp]
    exact hprof.2.2 t ht

private lemma scalar_to_realized {f : ℝ → ℝ} (hf : ScalarCriterion f) :
    Realized f := by
  rcases hf with ⟨h, k, ⟨M, hM, h_bound⟩, ⟨c, r, hr, h_ball⟩, h_supp, h_iso, h_arc, h_surj, h_prof⟩
  let p : Circle → ℂ := contact h k
  let K : Set ℂ := closure (convexHull ℝ (range p))
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ (range p)).closure
  have hK_closed : IsClosed K := isClosed_closure
  have hK_sub_ball : K ⊆ Metric.closedBall 0 M := by
    apply closure_minimal
    · apply convexHull_min _ (convex_closedBall 0 M)
      rintro z ⟨u, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h_bound u
    · exact Metric.isClosed_closedBall
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 M).of_isClosed_subset hK_closed hK_sub_ball
  have hp_mem : ∀ u, p u ∈ K := fun u =>
    subset_closure (subset_convexHull ℝ (range p) ⟨u, rfl⟩)
  have hK_le : ∀ z ∈ K, ∀ u : Circle, projection u z ≤ h u := by
    intro z hz u
    let H : Set ℂ := {w | projection u w ≤ h u}
    have hH_closed : IsClosed H := isClosed_le (continuous_projection_right u) continuous_const
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change projection u (a • x + b • y) ≤ h u
      rw [projection_add_right, projection_smul_right, projection_smul_right]
      have hx' : projection u x ≤ h u := hx
      have hy' : projection u y ≤ h u := hy
      have e : a * h u + b * h u = h u := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hb]
    have h_sub : K ⊆ H := by
      apply closure_minimal _ hH_closed
      apply convexHull_min _ hH_conv
      rintro w ⟨v, rfl⟩
      exact h_supp u v
    exact h_sub hz
  have h_mem_of_le : ∀ z : ℂ, (∀ u : Circle, projection u z ≤ h u) → z ∈ K := by
    intro z hz_le
    by_contra hzK
    obtain ⟨L, b, hLz, hLK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hzK
    let w : ℂ := ⟨-L 1, -L Complex.I⟩
    have hL_eq : ∀ y : ℂ, L y = -projection w y := by
      intro y
      have hy : y = y.re • (1 : ℂ) + y.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hy]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change y.re * L 1 + y.im * L Complex.I = -((-L 1) * y.re + (-L Complex.I) * y.im)
      ring
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 := hLK (p 1) (hp_mem 1)
      have h2 := hLz
      rw [hL_eq, hw0] at h1 h2
      simp [projection] at h1 h2
      linarith
    have hnw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    let u : Circle := ⟨‖w‖⁻¹ • w, by
      show ‖w‖⁻¹ • w ∈ Metric.sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw_pos.ne']⟩
    have hu_proj : ∀ y : ℂ, projection w y = ‖w‖ * projection u y := by
      intro y
      have hwu : w = ‖w‖ • (u : ℂ) := by
        change w = ‖w‖ • (‖w‖⁻¹ • w)
        rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
      conv_lhs => rw [hwu]
      unfold projection
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hpu : projection u (p u) = h u := projection_contact h k u
    have h1 := hLK (p u) (hp_mem u)
    have h2 := hLz
    rw [hL_eq, hu_proj, hpu] at h1
    rw [hL_eq, hu_proj] at h2
    have hlt : ‖w‖ * h u < ‖w‖ * projection u z := by linarith
    have hlt' : h u < projection u z := lt_of_mul_lt_mul_left hlt hnw_pos.le
    linarith [hz_le u]
  have hK_int : (interior K).Nonempty := by
    refine ⟨c, mem_interior.2 ⟨Metric.ball c r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
    intro z hz
    apply h_mem_of_le
    intro u
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : projection u z = projection u c + projection u (z - c) := by
      rw [← projection_add_right, add_sub_cancel]
    have h2 : projection u (z - c) ≤ ‖z - c‖ := projection_circle_le_norm u (z - c)
    linarith [h_ball u]
  have hlip : ∀ u v : Circle, h v - h u ≤ M * ‖(v : ℂ) - (u : ℂ)‖ := by
    intro u v
    have hle : projection u (p v) ≤ h u := h_supp u v
    have heq : h v - projection u (p v) = projection ((v : ℂ) - (u : ℂ)) (p v) := by
      rw [projection_sub_left, projection_contact]
    have hbd := projection_le_mul_norm ((v : ℂ) - (u : ℂ)) (p v)
    have hpv : ‖p v‖ ≤ M := h_bound v
    have hm := mul_le_mul_of_nonneg_left hpv (norm_nonneg ((v : ℂ) - (u : ℂ)))
    nlinarith
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro u ε hε
    have hM1 : 0 < M + 1 := by linarith
    refine ⟨ε / (M + 1), div_pos hε hM1, fun v huv => ?_⟩
    have hd : dist v u = ‖(v : ℂ) - (u : ℂ)‖ := by rw [← dist_eq_norm]; rfl
    rw [hd] at huv
    have hsym : ‖(u : ℂ) - (v : ℂ)‖ = ‖(v : ℂ) - (u : ℂ)‖ := norm_sub_rev _ _
    have h1 := hlip u v
    have h2 := hlip v u
    rw [hsym] at h2
    have hdn : 0 ≤ ‖(v : ℂ) - (u : ℂ)‖ := norm_nonneg _
    rw [lt_div_iff₀ hM1] at huv
    have h3 : M * ‖(v : ℂ) - (u : ℂ)‖ < ε := by nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hK_sc : StrictConvex ℝ K := by
    rw [strictConvex_iff_openSegment_subset]
    intro x hx y hy hxy w hw
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    have hw_lt : ∀ u : Circle, projection u (a • x + b • y) < h u := by
      intro u
      have hx_le := hK_le x hx u
      have hy_le := hK_le y hy u
      by_contra hnot
      have h_ge : h u ≤ projection u (a • x + b • y) := not_lt.1 hnot
      rw [projection_add_right, projection_smul_right, projection_smul_right] at h_ge
      have h_zero : a * (h u - projection u x) + b * (h u - projection u y) ≤ 0 := by
        have e : a * (h u - projection u x) + b * (h u - projection u y) =
            (a + b) * h u - (a * projection u x + b * projection u y) := by ring
        rw [e, hab]
        linarith
      have hax : 0 ≤ a * (h u - projection u x) := mul_nonneg ha.le (sub_nonneg.2 hx_le)
      have hby : 0 ≤ b * (h u - projection u y) := mul_nonneg hb.le (sub_nonneg.2 hy_le)
      have hx_eq : projection u x = h u := by
        have h0 : a * (h u - projection u x) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · linarith
        · linarith
      have hy_eq : projection u y = h u := by
        have h0 : b * (h u - projection u y) = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · linarith
        · linarith
      have h_close : ∀ ε : ℝ, 0 < ε → ‖x - p u‖ ≤ ε ∧ ‖y - p u‖ ≤ ε := by
        intro ε hε
        obtain ⟨C, hC, hC_ineq⟩ := h_iso u ε hε
        let T : Set ℂ := {z | ‖z - p u‖ ≤ ε + C * (h u - projection u z)}
        have hT_closed : IsClosed T :=
          isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
            (continuous_const.add (continuous_const.mul (continuous_const.sub (continuous_projection_right u))))
        have hT_conv : Convex ℝ T := by
          intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12
          change ‖(t₁ • z₁ + t₂ • z₂) - p u‖ ≤ ε + C * (h u - projection u (t₁ • z₁ + t₂ • z₂))
          have hsub : (t₁ • z₁ + t₂ • z₂) - p u = t₁ • (z₁ - p u) + t₂ • (z₂ - p u) := by
            rw [smul_sub, smul_sub]
            have : t₁ • p u + t₂ • p u = p u := by
              rw [← add_smul, ht12, one_smul]
            calc t₁ • z₁ + t₂ • z₂ - p u
                = t₁ • z₁ + t₂ • z₂ - (t₁ • p u + t₂ • p u) := by rw [this]
              _ = t₁ • z₁ - t₁ • p u + (t₂ • z₂ - t₂ • p u) := by abel
          have hnorm : ‖(t₁ • z₁ + t₂ • z₂) - p u‖ ≤ t₁ * ‖z₁ - p u‖ + t₂ * ‖z₂ - p u‖ := by
            rw [hsub]
            calc ‖t₁ • (z₁ - p u) + t₂ • (z₂ - p u)‖
                ≤ ‖t₁ • (z₁ - p u)‖ + ‖t₂ • (z₂ - p u)‖ := norm_add_le _ _
              _ = t₁ * ‖z₁ - p u‖ + t₂ * ‖z₂ - p u‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
          have hproj : projection u (t₁ • z₁ + t₂ • z₂) = t₁ * projection u z₁ + t₂ * projection u z₂ := by
            rw [projection_add_right, projection_smul_right, projection_smul_right]
          have hz₁' : ‖z₁ - p u‖ ≤ ε + C * (h u - projection u z₁) := hz₁
          have hz₂' : ‖z₂ - p u‖ ≤ ε + C * (h u - projection u z₂) := hz₂
          have m1 := mul_le_mul_of_nonneg_left hz₁' ht₁
          have m2 := mul_le_mul_of_nonneg_left hz₂' ht₂
          have e : t₁ * (ε + C * (h u - projection u z₁)) + t₂ * (ε + C * (h u - projection u z₂))
              = ε + C * (h u - (t₁ * projection u z₁ + t₂ * projection u z₂)) := by
            obtain rfl : t₂ = 1 - t₁ := by linarith
            ring
          rw [hproj]
          linarith
        have hKT : K ⊆ T := by
          apply closure_minimal _ hT_closed
          apply convexHull_min _ hT_conv
          rintro z ⟨v, rfl⟩
          exact hC_ineq v
        have hxT : ‖x - p u‖ ≤ ε + C * (h u - projection u x) := hKT hx
        have hyT : ‖y - p u‖ ≤ ε + C * (h u - projection u y) := hKT hy
        rw [hx_eq, sub_self, mul_zero, add_zero] at hxT
        rw [hy_eq, sub_self, mul_zero, add_zero] at hyT
        exact ⟨hxT, hyT⟩
      have hx_eq_p : x = p u := by
        rw [← sub_eq_zero, ← norm_eq_zero]
        exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by
          simpa using (h_close ε hε).1) (norm_nonneg _)
      have hy_eq_p : y = p u := by
        rw [← sub_eq_zero, ← norm_eq_zero]
        exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by
          simpa using (h_close ε hε).2) (norm_nonneg _)
      exact hxy (hx_eq_p.trans hy_eq_p.symm)
    have hcont_diff : ContinuousOn (fun u : Circle => h u - projection u (a • x + b • y)) univ :=
      (hh_cont.sub (continuous_projection_left_circle (a • x + b • y))).continuousOn
    obtain ⟨u₀, -, hu₀_min⟩ := isCompact_univ.exists_isMinOn ⟨1, mem_univ 1⟩ hcont_diff
    let δ : ℝ := h u₀ - projection u₀ (a • x + b • y)
    have hδ : 0 < δ := sub_pos.2 (hw_lt u₀)
    refine mem_interior.2 ⟨Metric.ball (a • x + b • y) δ, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hδ⟩
    intro z hz
    apply h_mem_of_le
    intro u
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : projection u z = projection u (a • x + b • y) + projection u (z - (a • x + b • y)) := by
      rw [← projection_add_right, add_sub_cancel]
    have h2 : projection u (z - (a • x + b • y)) ≤ ‖z - (a • x + b • y)‖ :=
      projection_circle_le_norm u _
    have h3 : δ ≤ h u - projection u (a • x + b • y) := hu₀_min (mem_univ u)
    linarith
  refine ⟨K, p, hK_comp, hK_sc, hK_int, fun u => ⟨hp_mem u, fun z hz => ?_⟩, h_arc, h_surj, fun t ht => ?_⟩
  · rw [projection_contact]
    exact hK_le z hz u
  · rw [h_prof t ht, projection_contact, projection_contact]

private lemma realized_double_point {f : ℝ → ℝ} (hf : Realized f) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, x ≠ y ∧ f x = f y := by
  rcases hf with ⟨K, p, _, _, hK_int, hp, h_arc, h_surj, h_prof⟩
  obtain ⟨c, hc⟩ := hK_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have h_pos_dist : ∀ u : Circle, r ≤ dist (p u) (p (-u)) := by
    intro u
    have hmem1 : c + (r / 2) • (u : ℂ) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, Circle.norm_coe, mul_one]
      exact half_lt_self hr
    have hmem2 : c + (r / 2) • ((-u : Circle) : ℂ) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, Circle.norm_coe, mul_one]
      exact half_lt_self hr
    have h1 := (hp u).2 _ hmem1
    have h2 := (hp (-u)).2 _ hmem2
    rw [projection_add_right, projection_smul_right, projection_self, mul_one] at h1
    rw [projection_add_right, projection_smul_right, projection_self, mul_one] at h2
    have h2' : projection (-(u : ℂ)) c + r / 2 ≤ projection (-(u : ℂ)) (p (-u)) := h2
    rw [projection_neg_left, projection_neg_left] at h2'
    have h3 : r ≤ projection u (p u - p (-u)) := by
      rw [projection_sub_right]
      linarith
    have h4 : projection u (p u - p (-u)) ≤ ‖p u - p (-u)‖ :=
      projection_circle_le_norm u _
    rw [dist_eq_norm]
    linarith
  let s : ℝ → ℝ := fun t => (arc p t).toReal
  have hs_lt : ∀ t ∈ Icc (0 : ℝ) Real.pi, s t < s (t + Real.pi) := by
    intro t ht
    have h0t : 0 ≤ t := ht.1
    have htp : t ≤ t + Real.pi := le_add_of_nonneg_right Real.pi_pos.le
    have hadd : arc p (t + Real.pi) =
        arc p t + eVariationOn (fun a => p (Circle.exp a)) (Icc t (t + Real.pi)) := by
      have := eVariationOn.Icc_add_Icc (fun a => p (Circle.exp a)) (s := univ) h0t htp (mem_univ _)
      simp only [univ_inter] at this
      exact this.symm
    have hle_one : arc p (t + Real.pi) ≤ 1 := by
      calc arc p (t + Real.pi) ≤ arc p (2 * Real.pi) :=
            eVariationOn.mono _ (Icc_subset_Icc_right (by linarith [ht.2]))
        _ = 1 := h_arc
    have hfin : arc p (t + Real.pi) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle_one
    have hed_pos : 0 < edist (p (Circle.exp t)) (p (Circle.exp (t + Real.pi))) := by
      rw [edist_pos]
      intro heq
      have hd := h_pos_dist (Circle.exp t)
      rw [← circle_exp_add_pi t, heq, dist_self] at hd
      linarith
    have hvar_pos : 0 < eVariationOn (fun a => p (Circle.exp a)) (Icc t (t + Real.pi)) :=
      lt_of_lt_of_le hed_pos (eVariationOn.edist_le _ (left_mem_Icc.2 htp) (right_mem_Icc.2 htp))
    have hlt_arc : arc p t < arc p (t + Real.pi) := by
      rw [hadd]
      exact ENNReal.lt_add_right (ne_top_of_le_ne_top hfin (by rw [hadd]; exact le_self_add)) hvar_pos.ne'
    exact ENNReal.toReal_strict_mono hfin hlt_arc
  have hs_mem : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), s t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : arc p t ≤ 1 := by
      calc arc p t ≤ arc p (2 * Real.pi) := eVariationOn.mono _ (Icc_subset_Icc_right ht.2)
        _ = 1 := h_arc
    calc (arc p t).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
      _ = 1 := ENNReal.toReal_one
  have hf_eq : ∀ t ∈ Icc (0 : ℝ) Real.pi, f (s t) = f (s (t + Real.pi)) := by
    intro t ht
    have ht1 : t ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have ht2 : t + Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    rw [h_prof t ht1, h_prof (t + Real.pi) ht2,
      show t + Real.pi + Real.pi = t + 2 * Real.pi by ring, circle_exp_add_two_pi]
    ring
  intro x hx
  obtain ⟨t, ht, hst⟩ := h_surj hx
  by_cases htp : t ≤ Real.pi
  · have ht_pi : t ∈ Icc (0 : ℝ) Real.pi := ⟨ht.1, htp⟩
    refine ⟨s (t + Real.pi), hs_mem _ ⟨by linarith [ht.1, Real.pi_pos], by linarith [htp]⟩, ?_, ?_⟩
    · rw [← hst]
      exact (hs_lt t ht_pi).ne
    · rw [← hst]
      exact hf_eq t ht_pi
  · have htp' : Real.pi < t := lt_of_not_ge htp
    have ht_pi : t - Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [ht.2]⟩
    refine ⟨s (t - Real.pi), hs_mem _ ⟨by linarith, by linarith [ht.2, Real.pi_pos]⟩, ?_, ?_⟩
    · rw [← hst]
      have hlt := hs_lt (t - Real.pi) ht_pi
      rw [sub_add_cancel] at hlt
      exact hlt.ne'
    · rw [← hst]
      have heq := hf_eq (t - Real.pi) ht_pi
      rw [sub_add_cancel] at heq
      exact heq.symm

end OMA.S_mo_291143_aux

theorem OMA.solution : type_of% @OMA.S_mo_291143.main := by
  intro f
  exact ⟨⟨OMA.S_mo_291143_aux.realized_to_scalar, OMA.S_mo_291143_aux.scalar_to_realized⟩,
    OMA.S_mo_291143_aux.realized_double_point⟩
