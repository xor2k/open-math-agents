import OMAStatements.S_mo_288335
import Mathlib

namespace OMA.Mo288335Proof

open S_mo_288335 MeasureTheory Set
open scoped ENNReal NNReal

private def weight (t : ℝ) : ℝ := 1 - t ^ 2

private theorem weight_nonneg {t : ℝ} (ht : t ∈ timeInterval) : 0 ≤ weight t := by
  change -1 ≤ t ∧ t ≤ 1 at ht
  dsimp [weight]
  nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
    (show 0 ≤ 1 + t by linarith [ht.1])]

private theorem weight_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < weight t := by
  dsimp [weight]
  nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1 + t by linarith [ht.1])]

private theorem weight_left {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) : t + 1 ≤ weight t := by
  dsimp [weight]
  nlinarith [mul_nonneg (neg_nonneg.mpr ht.2) (show 0 ≤ t + 1 by linarith [ht.1])]

private theorem poly_zero (K t : ℝ) : polynomial K t 0 0 = weight t ^ 4 / 16 := by
  unfold polynomial weight
  ring

private theorem poly_nonneg {K : ℝ} (hK : 0 ≤ K) (t x v : ℝ) :
    0 ≤ polynomial K t x v := by
  let w := weight t
  let z := x ^ 3 - w
  change 0 ≤ (z^4 / 4 + (15/8)*w*z^3/3 + (7/8)*w^2*z^2/2) * (K*v^8+1)
  have he : z^4 / 4 + (15/8)*w*z^3/3 + (7/8)*w^2*z^2/2 =
      z^2 * ((z + 5*w/4)^2/4 + 3*w^2/64) := by ring
  rw [he]
  positivity

/-- Below the threshold $x^3 = w/8$, the polynomial retains the zero-path density
and the full derivative multiplier. -/
private theorem poly_barrier {K t x v : ℝ} (hK : 0 ≤ K) (ht : t ∈ timeInterval)
    (hx : x^3 ≤ weight t / 8) :
    weight t ^ 4 / 16 * (K * v^8 + 1) ≤ polynomial K t x v := by
  let w := weight t
  let u := x ^ 3
  have hw : 0 ≤ w := weight_nonneg ht
  change u ≤ w / 8 at hx
  have hq : 0 ≤ 4*u^2 - 6*u*w + w^2 := by
    nlinarith [mul_nonneg hw (show 0 ≤ w / 8 - u by linarith), sq_nonneg u, sq_nonneg w]
  change w^4/16 * (K*v^8+1) ≤
    ((u-w)^4/4 + (15/8)*w*(u-w)^3/3 + (7/8)*w^2*(u-w)^2/2) * (K*v^8+1)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hd : (u-w)^4/4 + (15/8)*w*(u-w)^3/3 + (7/8)*w^2*(u-w)^2/2 =
      w^4/16 + u^2 * (4*u^2 - 6*u*w + w^2) / 16 := by ring
  rw [hd]
  exact le_add_of_nonneg_right (by positivity)

private theorem cube_rpow {s : ℝ} (hs : 0 ≤ s) : (s ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

private theorem profile_cube {t : ℝ} (ht : t ∈ timeInterval) :
    profile t ^ 3 = weight t := cube_rpow (weight_nonneg ht)

private theorem profile_nonneg {t : ℝ} (ht : t ∈ timeInterval) : 0 ≤ profile t :=
  Real.rpow_nonneg (weight_nonneg ht) _

private theorem profile_cont : Continuous profile :=
  (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/3)).comp (by
    unfold weight
    fun_prop : Continuous weight)

private theorem profile_hasDeriv {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt profile (profileDeriv t) t := by
  have hd : HasDerivAt weight (-(2 * t)) t := by
    unfold weight
    have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)
    change HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1) t at h
    simpa using h
  have he : (-(2 * t)) * (1/3 : ℝ) * weight t ^ ((1/3 : ℝ) - 1) = profileDeriv t := by
    change -(2*t) * (1/3 : ℝ) * (1-t^2) ^ ((1/3 : ℝ) - 1) = -(2*t/3) * (1-t^2) ^ (-(2/3) : ℝ)
    rw [show (1/3 : ℝ) - 1 = -(2/3) by norm_num]
    ring
  exact he ▸ hd.rpow_const (Or.inl (weight_pos ht).ne')

private theorem deriv_left_integrable : IntegrableOn profileDeriv (Icc (-1 : ℝ) 0) := by
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume))]
  have hi : IntervalIntegrable (fun t : ℝ => (t + 1) ^ (-(2/3) : ℝ)) volume (-1) 0 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(2/3 : ℝ)) (by norm_num)).comp_add_right 1
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mp hi
  refine hj.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    change ContinuousOn (fun t : ℝ => -(2*t/3) * weight t ^ (-(2/3) : ℝ)) _
    refine (by fun_prop : Continuous (fun t : ℝ => -(2*t/3))).continuousOn.mul ?_
    refine (by unfold weight; fun_prop : Continuous weight).continuousOn.rpow_const ?_
    exact fun t ht => Or.inl (weight_pos ⟨ht.1, ht.2.trans (by norm_num)⟩).ne'
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-1 : ℝ) 0) measurableSet_Ioo] with t ht
    have h1 : 0 < t + 1 := by linarith [ht.1]
    have h2 := weight_left ⟨ht.1.le, ht.2.le⟩
    have h3 := Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num : (-(2/3) : ℝ) ≤ 0)
    have h4 : 0 ≤ weight t ^ (-(2/3) : ℝ) := Real.rpow_nonneg (h1.le.trans h2) _
    have h5 : 0 ≤ -(2*t/3) := by linarith [ht.2]
    have h6 : -(2*t/3) ≤ 1 := by linarith [ht.1]
    rw [Real.norm_eq_abs]
    change |-(2*t/3) * weight t ^ (-(2/3) : ℝ)| ≤ _
    rw [abs_of_nonneg (mul_nonneg h5 h4)]
    exact (mul_le_of_le_one_left h4 h6).trans h3

private theorem profile_admissible : Admissible profile profileDeriv := by
  have hleft := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr
    deriv_left_integrable
  have hright : IntervalIntegrable profileDeriv volume 0 1 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := profileDeriv)).mp hleft
    have he : (fun x : ℝ => profileDeriv (-x)) = fun x => -profileDeriv x := by
      funext x
      simp only [profileDeriv, neg_sq]
      ring
    rw [he, neg_zero, neg_neg] at h
    have hn := h.symm.neg
    change IntervalIntegrable (fun x => -(-profileDeriv x)) volume 0 1 at hn
    simpa using hn
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (hleft.trans hright)
  refine ⟨hi, fun t ht => ?_⟩
  have hsub : Icc (-1 : ℝ) t ⊆ timeInterval := Icc_subset_Icc le_rfl ht.2
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (profile_cont.continuousOn : ContinuousOn profile (Icc (-1) t))
    (fun s hs => profile_hasDeriv ⟨hs.1, hs.2.trans_le ht.2⟩)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set hsub))
  linarith

private theorem left_subset : Icc (-1 : ℝ) 0 ⊆ timeInterval :=
  Icc_subset_Icc le_rfl (by norm_num)

/-- A Lipschitz path vanishing at the left endpoint satisfies $y(t)^3 = O((t+1)^3)$
there, so any strict threshold violation is preceded by a first equality in the interior. -/
private theorem left_crossing {y : ℝ → ℝ} (hy : Regular y) (hy0 : y (-1) = 0)
    {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 0) (hbad : weight b / 8 < y b ^ 3) :
    ∃ c ∈ Ioc (-1 : ℝ) 0, y c ^ 3 = weight c / 8 ∧
      ∀ t ∈ Icc (-1 : ℝ) c, y t ^ 3 ≤ weight t / 8 := by
  obtain ⟨L, hL⟩ := hy
  have hb' : -1 < b := lt_of_le_of_ne hb.1 (by
    rintro rfl
    norm_num [hy0, weight] at hbad)
  let d := (b + 1) / (2 * (8 * (L : ℝ)^3 + 1))
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have he : d * (2 * (8 * (L : ℝ)^3 + 1)) = b + 1 :=
    div_mul_cancel₀ _ (by positivity)
  have hl : 0 ≤ (L : ℝ)^3 := by positivity
  have hp := mul_nonneg hd.le hl
  have hd' : d < b + 1 := by nlinarith
  have hsmall : 8 * (L : ℝ)^3 * d < 1 := by nlinarith [hb.2]
  let a := -1 + d
  have ha : a ∈ Icc (-1 : ℝ) 0 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith [hb.2]⟩
  have hab : a < b := by dsimp [a]; linarith
  have hnear (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) a) : y t ^ 3 ≤ weight t / 8 := by
    have hleft : t ∈ Icc (-1 : ℝ) 0 := ⟨ht.1, ht.2.trans ha.2⟩
    have hdist := hL.dist_le_mul t (left_subset hleft) (-1) (by norm_num [timeInterval] : (-1 : ℝ) ∈ timeInterval)
    rw [Real.dist_eq, Real.dist_eq, hy0, sub_zero, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - -1)] at hdist
    have hyt : y t ≤ (L : ℝ) * (t + 1) := by
      simpa only [sub_neg_eq_add] using (le_abs_self (y t)).trans hdist
    have hcub := (Odd.pow_le_pow (by decide : Odd 3)).2 hyt
    have hs : 0 ≤ t + 1 := by linarith [ht.1]
    have hsd : t + 1 ≤ d := by linarith [ht.2, show a = -1 + d from rfl]
    have hs1 : t + 1 ≤ 1 := by linarith [hleft.2]
    have hmul := mul_le_mul_of_nonneg_left hsd (show 0 ≤ 8 * (L : ℝ)^3 by positivity)
    have hprod := mul_le_mul hs1 (hmul.trans hsmall.le)
      (mul_nonneg (by positivity : 0 ≤ 8 * (L : ℝ)^3) hs) (by norm_num : (0 : ℝ) ≤ 1)
    have hprod' := mul_le_mul_of_nonneg_right hprod hs
    have hw := weight_left hleft
    rw [mul_pow] at hcub
    nlinarith only [hcub, hw, hprod']
  let gap : ℝ → ℝ := fun t => y t ^ 3 - weight t / 8
  have hg : ContinuousOn gap (Icc (-1 : ℝ) 0) :=
    ((hL.continuousOn.mono left_subset).pow 3).sub
      (by unfold weight; fun_prop : Continuous (fun t => weight t / 8)).continuousOn
  have hga : gap a ≤ 0 := sub_nonpos.mpr (hnear a ⟨ha.1, le_rfl⟩)
  have hgb : 0 < gap b := sub_pos.mpr hbad
  let S := Icc a b ∩ gap ⁻¹' ({0} : Set ℝ)
  have hS : IsCompact S := by
    apply isCompact_Icc.of_isClosed_subset _ inter_subset_left
    exact (hg.mono (Icc_subset_Icc ha.1 hb.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty :=
    intermediate_value_Icc hab.le (hg.mono (Icc_subset_Icc ha.1 hb.2)) ⟨hga, hgb.le⟩
  have hc := hS.sInf_mem hSne
  refine ⟨sInf S, ⟨by linarith [hc.1.1, show a = -1 + d from rfl], hc.1.2.trans hb.2⟩,
    sub_eq_zero.mp hc.2, fun t ht => ?_⟩
  by_cases hta : t ≤ a
  · exact hnear t ⟨ht.1, hta⟩
  by_contra! hbt
  have hz0 : (0 : ℝ) ∈ gap '' Icc a t := intermediate_value_Icc (le_of_not_ge hta)
    (hg.mono (Icc_subset_Icc ha.1 (ht.2.trans (hc.1.2.trans hb.2))))
    ⟨hga, (sub_pos.mpr hbt).le⟩
  obtain ⟨z, hz, hz0⟩ := hz0
  have hzS : z ∈ S := ⟨⟨hz.1, hz.2.trans (ht.2.trans hc.1.2)⟩, hz0⟩
  have hzt : z < t := lt_of_le_of_ne hz.2 (by
    rintro rfl
    exact (sub_pos.mpr hbt).ne' hz0)
  exact (not_lt_of_ge (csInf_le hS.bddBelow hzS)) (hzt.trans_le ht.2)

/-- Splitting at $|v| = s^{-2/3}/12$ bounds the slope by an integrable
power and the weighted eighth power measured by the action. -/
private theorem slope_bound {s R v : ℝ} (hs : 0 < s) (hR : s ^ (1/3 : ℝ) ≤ R) :
    |v| ≤ (1/12 : ℝ) * s ^ (-(2/3) : ℝ) + 12^7 * R^2 * s^4 * v^8 := by
  let r := s ^ (1/3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hs _
  have hcube : r^3 = s := cube_rpow hs.le
  have hrpow : s ^ (-(2/3) : ℝ) = (r^2)⁻¹ := by
    rw [show -(2/3 : ℝ) = -((1/3 : ℝ) * (2 : ℕ)) by norm_num,
      Real.rpow_neg hs.le, Real.rpow_mul hs.le, Real.rpow_natCast]
  rw [hrpow]
  have hR' : r ≤ R := hR
  by_cases hv : |v| ≤ 1 / 12 * (r^2)⁻¹
  · exact hv.trans (le_add_of_nonneg_right (by positivity))
  · have hh : 1/12 ≤ r^2 * |v| := by
      rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < r^2), div_eq_mul_inv]
      exact le_of_not_ge hv
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/12) hh 7
    have hm := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 12^7 * |v| by positivity)
    have hsq := pow_le_pow_left₀ hr.le hR' 2
    have hh' := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ 12^7 * s^4 * |v|^8 by positivity)
    have h1 : (1 / 12 : ℝ)^7 * (12^7 * |v|) = |v| := by ring
    have h2 : (r^2 * |v|)^7 * (12^7 * |v|) = r^2 * (12^7 * s^4 * |v|^8) := by
      rw [← hcube]
      ring
    rw [h1, h2] at hm
    have hv8 : |v|^8 = v^8 := (by decide : Even 8).pow_abs _
    rw [hv8] at hm hh'
    have hb : |v| ≤ 12^7 * R^2 * s^4 * v^8 := (hm.trans hh').trans_eq (by ring)
    exact hb.trans (le_add_of_nonneg_left (by positivity))

private def coefficient : ℝ := 16 * 12^7

private theorem coefficient_pos : 0 < coefficient := by norm_num [coefficient]

private theorem left_crossing_energy {y v : ℝ → ℝ} (hy : Admissible y v)
    (hy0 : y (-1) = 0)
    {c : ℝ} (hc : c ∈ Ioc (-1 : ℝ) 0) (hcross : y c ^ 3 = weight c / 8)
    (hbelow : ∀ t ∈ Icc (-1 : ℝ) c, y t ^ 3 ≤ weight t / 8) :
    ENNReal.ofReal (1/4) ≤ action (polynomial coefficient) y v := by
  let P := fun t => polynomial coefficient t (y t) (v t)
  let μ := volume.restrict (Ioc (-1 : ℝ) c)
  have hc' : c ∈ timeInterval := left_subset ⟨hc.1.le, hc.2⟩
  have hsub : Ioc (-1 : ℝ) c ⊆ timeInterval := fun t ht =>
    left_subset ⟨ht.1.le, ht.2.trans hc.2⟩
  have hbound : (∫⁻ t, ENNReal.ofReal (P t) ∂μ) ≤ action (polynomial coefficient) y v :=
    lintegral_mono_set hsub
  by_cases htop : action (polynomial coefficient) y v = ⊤
  · rw [htop]
    exact le_top
  have hv : Integrable v μ := hy.1.mono_set hsub
  let J := ∫⁻ t, ENNReal.ofReal (P t) ∂μ
  have hJ : J ≠ ⊤ := (hbound.trans_lt (lt_top_iff_ne_top.mpr htop)).ne
  let R := (c + 1) ^ (1/3 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith [hc.1]) _
  have hR1 : R ≤ 1 := by
    dsimp [R]
    exact Real.rpow_le_one (by linarith [hc.1]) (by linarith [hc.2]) (by norm_num)
  have hRy : R / 2 ≤ y c := by
    apply (Odd.pow_le_pow (by decide : Odd 3)).mp
    have hw := weight_left ⟨hc.1.le, hc.2⟩
    have hr : R^3 = c + 1 := cube_rpow (by linarith [hc.1])
    rw [div_pow, hr, hcross]
    linarith
  let g := fun t : ℝ => (1/12 : ℝ) * (t + 1) ^ (-(2/3) : ℝ)
  have hgi : IntervalIntegrable g volume (-1) c := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c + 1)
      (r := -(2/3 : ℝ)) (by norm_num)).comp_add_right 1
    have he : c + 1 - 1 = c := by ring
    rw [he] at h
    simpa [g] using h.const_mul (1/12)
  have hg : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.1.le).mp hgi
  have hgval : (∫ t, g t ∂μ) = R / 4 := by
    change (∫ t in Ioc (-1 : ℝ) c, g t) = _
    rw [← intervalIntegral.integral_of_le hc.1.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ (-(2/3) : ℝ)) 1,
      show (-1 : ℝ) + 1 = 0 by norm_num,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2/3)))]
    norm_num [R]
    ring
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (-1 : ℝ) c) measurableSet_Ioc] with t ht
    have : 0 ≤ t + 1 := by linarith [ht.1]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg this _)
  have hpoint : (fun t => ENNReal.ofReal |v t|) ≤ᵐ[μ]
      fun t => ENNReal.ofReal (g t) + ENNReal.ofReal (R^2) * ENNReal.ofReal (P t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (-1 : ℝ) c) measurableSet_Ioc,
      hg_nonneg] with t ht hgt
    have hs : 0 < t + 1 := by linarith [ht.1]
    have hRc : (t + 1) ^ (1/3 : ℝ) ≤ R :=
      Real.rpow_le_rpow hs.le (by linarith [ht.2]) (by norm_num)
    have hwt := weight_left ⟨ht.1.le, ht.2.trans hc.2⟩
    have hpow := pow_le_pow_left₀ hs.le hwt 4
    have hp := poly_barrier (v := v t) coefficient_pos.le (hsub ht) (hbelow t ⟨ht.1.le, ht.2⟩)
    have hcoef : 12^7 * (t + 1)^4 * v t ^ 8 ≤ P t := by
      have hd := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (12 : ℝ)^7 * v t ^ 8 by positivity)
      calc
        _ = (t + 1)^4 * (12^7 * v t ^ 8) := by ring
        _ ≤ weight t ^ 4 * (12^7 * v t ^ 8) := hd
        _ ≤ weight t ^ 4 / 16 * (coefficient * v t ^ 8 + 1) := by
          have he : weight t ^ 4 / 16 * (coefficient * v t ^ 8 + 1) =
              weight t ^ 4 * (12^7 * v t ^ 8) + weight t ^ 4 / 16 := by
            unfold coefficient
            ring
          rw [he]
          exact le_add_of_nonneg_right (by positivity)
        _ ≤ P t := hp
    rw [← ENNReal.ofReal_mul (sq_nonneg R),
      ← ENNReal.ofReal_add hgt (mul_nonneg (sq_nonneg R) (poly_nonneg coefficient_pos.le _ _ _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      |v t| ≤ g t + 12^7 * R^2 * (t + 1)^4 * v t ^ 8 := slope_bound hs hRc
      _ = g t + R^2 * (12^7 * (t + 1)^4 * v t ^ 8) := by ring
      _ ≤ g t + R^2 * P t := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoef (sq_nonneg R))
  have hine := lintegral_mono_ae hpoint
  rw [← ofReal_integral_eq_lintegral_ofReal hv.abs (Filter.Eventually.of_forall fun t => abs_nonneg (v t)),
    lintegral_add_left' hg.aemeasurable.ennreal_ofReal,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hg hg_nonneg, hgval] at hine
  change ENNReal.ofReal (∫ t, |v t| ∂μ) ≤ ENNReal.ofReal (R / 4) + ENNReal.ofReal (R^2) * J at hine
  rw [← ENNReal.ofReal_toReal hJ, ← ENNReal.ofReal_mul (sq_nonneg R),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ R / 4) (by positivity)] at hine
  have hine' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hine
  have hvalue : (∫ t, v t ∂μ) = y c := by
    rw [hy.2 c hc', hy0, zero_add, intervalIntegral.integral_of_le hc.1.le]
  have hvabs := integral_mono hv hv.abs (fun t => le_abs_self (v t))
  rw [hvalue] at hvabs
  have hlarge : (1 / 4 : ℝ) ≤ J.toReal := by
    have h := show R * (1/4) ≤ R * (R * J.toReal) by linarith only [hvabs.trans hine', hRy]
    have hh := le_of_mul_le_mul_left h hR
    exact hh.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg hR1)
  exact ((ENNReal.ofReal_le_ofReal hlarge).trans_eq (ENNReal.ofReal_toReal hJ)).trans hbound


private theorem neg_mem {t : ℝ} (ht : t ∈ timeInterval) : -t ∈ timeInterval :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem reflect_measure :
    MeasurePreserving (fun t : ℝ => -t) (volume.restrict timeInterval)
      (volume.restrict timeInterval) := by
  have he : (fun t : ℝ => -t) ⁻¹' timeInterval = timeInterval := by
    ext t
    exact ⟨fun h => neg_neg t ▸ neg_mem h, neg_mem⟩
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
    measurableEmbedding_neg timeInterval
  rwa [he] at h

private theorem reflect_regular {y : ℝ → ℝ} (hy : Regular y) : Regular (fun t => y (-t)) := by
  obtain ⟨L, hL⟩ := hy
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx z hz => ?_⟩
  simpa only [dist_neg_neg] using hL.dist_le_mul (-x) (neg_mem hx) (-z) (neg_mem hz)

private theorem reflect_admissible {y v : ℝ → ℝ} (hy : Admissible y v) :
    Admissible (fun t => y (-t)) (fun t => -v (-t)) := by
  refine ⟨((reflect_measure.integrable_comp_emb measurableEmbedding_neg).2 hy.1).neg,
    fun t ht => ?_⟩
  have h1 : (1 : ℝ) ∈ timeInterval := by norm_num [timeInterval]
  have hneg := neg_mem ht
  have hleft := (intervalIntegrable_iff_integrableOn_Icc_of_le hneg.1).2
    (hy.1.mono_set (Icc_subset_Icc le_rfl hneg.2))
  have hright := (intervalIntegrable_iff_integrableOn_Icc_of_le hneg.2).2
    (hy.1.mono_set (Icc_subset_Icc hneg.1 le_rfl))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  dsimp only
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_neg]
  linarith [hy.2 (-t) hneg, hy.2 1 h1]

private theorem poly_reflection (K t x v : ℝ) : polynomial K (-t) x (-v) = polynomial K t x v := by
  simp [polynomial, (by decide : Even 8).neg_pow]

private theorem free_reflection (K t x v : ℝ) :
    freeIntegrand K (-t) x (-v) = freeIntegrand K t x v := by
  simp [freeIntegrand, profile, poly_reflection]

private theorem reflect_action (L : ℝ → ℝ → ℝ → ℝ)
    (hL : ∀ t x v, L (-t) x (-v) = L t x v) (y v : ℝ → ℝ) :
    action L (fun t => y (-t)) (fun t => -v (-t)) = action L y v := by
  unfold action
  convert reflect_measure.lintegral_comp_emb measurableEmbedding_neg
    (fun t => ENNReal.ofReal (L t (y t) (v t))) using 2
  funext t
  rw [← hL t, neg_neg]

private theorem free_ge_poly (K : ℝ) (y v : ℝ → ℝ) :
    action (polynomial K) y v ≤ action (freeIntegrand K) y v := by
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  apply ENNReal.ofReal_le_ofReal
  unfold freeIntegrand
  apply le_add_of_nonneg_right
  split_ifs
  · exact div_nonneg zero_le_one (weight_nonneg ht)
  · exact le_rfl

/-- A nonzero endpoint activates the penalty throughout a one-sided neighborhood,
where it dominates the nonintegrable function $1/(2(t+1))$. -/
private theorem endpoint_energy {y v : ℝ → ℝ} (hcont : ContinuousOn y timeInterval)
    (hy : y (-1) ≠ 0) : action (freeIntegrand coefficient) y v = ⊤ := by
  let gap := fun t => profile t - |y t|
  have he : gap (-1) = -|y (-1)| := by
    have hz : profile (-1) = 0 := by
      unfold profile
      norm_num [Real.zero_rpow]
    simp [gap, hz]
  have hgap : ContinuousOn gap timeInterval := profile_cont.continuousOn.sub hcont.abs
  have hmem : (-1 : ℝ) ∈ timeInterval := by norm_num [timeInterval]
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousWithinAt_iff.mp (hgap (-1) hmem))
    |y (-1)| (abs_pos.mpr hy)
  let c := min 0 (-1 + δ / 2)
  have hc : -1 < c := lt_min (by norm_num) (by linarith)
  have hc0 : c ≤ 0 := min_le_left _ _
  let f := fun t : ℝ => (1 / 2) * (t + 1)⁻¹
  have hsub : Ioo (-1 : ℝ) c ⊆ timeInterval := fun t ht =>
    left_subset ⟨ht.1.le, ht.2.le.trans hc0⟩
  have hbound : (∫⁻ t in Ioo (-1 : ℝ) c, ENNReal.ofReal (f t)) ≤
      action (freeIntegrand coefficient) y v := by
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun t =>
      ENNReal.ofReal (freeIntegrand coefficient t (y t) (v t))) ?_).trans (lintegral_mono_set hsub)
    intro t ht
    have htδ : dist t (-1) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - -1)]
      linarith [ht.2, min_le_right 0 (-1 + δ / 2)]
    have htg := hclose (hsub ht) htδ
    rw [Real.dist_eq, he] at htg
    have hlt : profile t < |y t| := by
      have hh := (abs_lt.mp htg).2
      dsimp [gap] at hh
      linarith
    have hw : weight t ≤ 2 * (t + 1) := by
      unfold weight
      nlinarith [sq_nonneg (t + 1)]
    have hwp := weight_pos ⟨ht.1, by linarith [ht.2]⟩
    have hh := (inv_le_inv₀ (by linarith [ht.1] : 0 < 2 * (t + 1)) hwp).2 (by
      linarith only [hw])
    apply ENNReal.ofReal_le_ofReal
    unfold freeIntegrand
    rw [if_pos hlt]
    change f t ≤ polynomial coefficient t (y t) (v t) + 1 / weight t
    have hf : f t = (2 * (t + 1))⁻¹ := by simp [f, one_div, mul_comm]
    rw [hf]
    exact (by simpa only [one_div] using hh : (2 * (t + 1))⁻¹ ≤ 1 / weight t).trans
      (le_add_of_nonneg_left (poly_nonneg coefficient_pos.le _ _ _))
  by_contra htop
  have hi : IntegrableOn f (Ioo (-1 : ℝ) c) := by
    refine ⟨(by fun_prop : Measurable f).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal ?_).2 (hbound.trans_lt (lt_top_iff_ne_top.mpr htop))
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (-1 : ℝ) c) measurableSet_Ioo] with t ht
    have : 0 < t + 1 := by linarith [ht.1]
    change 0 ≤ (1 / 2) * (t + 1)⁻¹
    positivity
  have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).2 hi
  have hs : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (c + 1) := by
    have h := (hi'.comp_add_right (-1)).const_mul 2
    have he : (fun x : ℝ => 2 * f (x + -1)) = fun x => x⁻¹ := by
      funext x
      dsimp [f]
      rw [show x + -1 + 1 = x by ring]
      ring
    rw [he] at h
    simpa [sub_neg_eq_add] using h
  have hr : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 (c + 1)) := by
    simpa only [Real.rpow_neg_one] using
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : 0 ≤ c + 1)).1 hs
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by linarith : 0 < c + 1)).1 hr
  exact (lt_irrefl (-1 : ℝ)) this

private theorem zero_energy_bounds :
    let E := action (polynomial coefficient) (fun _ => 0) (fun _ => 0)
    0 < E ∧ E ≤ ENNReal.ofReal (1/8) := by
  change 0 < (∫⁻ t in timeInterval, ENNReal.ofReal (polynomial coefficient t 0 0)) ∧
    (∫⁻ t in timeInterval, ENNReal.ofReal (polynomial coefficient t 0 0)) ≤ ENNReal.ofReal (1/8)
  simp_rw [poly_zero]
  constructor
  · have hm : Measurable (fun t => ENNReal.ofReal (weight t ^ 4 / 16)) := by
      unfold weight
      fun_prop
    rw [lintegral_pos_iff_support hm]
    have hs : Ioo (-1 : ℝ) 1 ⊆ Function.support (fun t => ENNReal.ofReal (weight t ^ 4 / 16)) := by
      intro t ht
      exact (ENNReal.ofReal_pos.mpr (div_pos (pow_pos (weight_pos ht) _) (by norm_num))).ne'
    have hpos : 0 < volume.restrict timeInterval (Ioo (-1 : ℝ) 1) := by
      rw [Measure.restrict_apply measurableSet_Ioo, timeInterval, inter_eq_left.mpr Ioo_subset_Icc_self, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.trans_le (measure_mono hs)
  · calc
      _ ≤ ∫⁻ _ in timeInterval, ENNReal.ofReal (1/16) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hwt : weight t ≤ 1 := by unfold weight; linarith [sq_nonneg t]
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_right (pow_le_one₀ (weight_nonneg ht) hwt) (by norm_num)
      _ = ENNReal.ofReal (1/8) := by
        rw [lintegral_const, Measure.restrict_apply_univ, timeInterval, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/16)]
        congr 1
        norm_num

private theorem fixed_endpoints_min {y v : ℝ → ℝ} (hy : Admissible y v)
    (hreg : Regular y) (hy0 : y (-1) = 0) (hy1 : y 1 = 0) :
    action (polynomial coefficient) (fun _ => 0) (fun _ => 0) ≤
      action (polynomial coefficient) y v := by
  by_cases hb : ∃ t ∈ timeInterval, weight t / 8 < y t ^ 3
  · obtain ⟨b, hb, hbad⟩ := hb
    have hE : action (polynomial coefficient) (fun _ => 0) (fun _ => 0) ≤
        ENNReal.ofReal (1/4) :=
      zero_energy_bounds.2.trans (ENNReal.ofReal_le_ofReal (by norm_num))
    by_cases h : b ≤ 0
    · obtain ⟨c, hc, he, hbelow⟩ := left_crossing hreg hy0 ⟨hb.1, h⟩ hbad
      exact hE.trans (left_crossing_energy hy hy0 hc he hbelow)
    · have hreg' := reflect_regular hreg
      have hy0' : (fun t : ℝ => y (-t)) (-1) = 0 := by simpa using hy1
      have hb' : -b ∈ Icc (-1 : ℝ) 0 :=
        ⟨(neg_mem hb).1, neg_nonpos.mpr (le_of_not_ge h)⟩
      have hbad' : weight (-b) / 8 < (fun t : ℝ => y (-t)) (-b) ^ 3 := by
        simpa [weight, neg_sq] using hbad
      obtain ⟨c, hc, he, hbelow⟩ := left_crossing hreg' hy0' hb' hbad'
      have henergy := left_crossing_energy (reflect_admissible hy)
        hy0' hc he hbelow
      rw [reflect_action _ (poly_reflection coefficient)] at henergy
      exact hE.trans henergy
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    apply ENNReal.ofReal_le_ofReal
    rw [poly_zero]
    have hbar := poly_barrier (v := v t) coefficient_pos.le ht (le_of_not_gt fun h => hb ⟨t, ht, h⟩)
    exact (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (mul_nonneg coefficient_pos.le (by positivity : 0 ≤ v t ^ 8)))).trans hbar

private theorem free_endpoints_min {y v : ℝ → ℝ} (hy : Admissible y v) (hreg : Regular y) :
    action (polynomial coefficient) (fun _ => 0) (fun _ => 0) ≤
      action (freeIntegrand coefficient) y v := by
  have h := hreg
  obtain ⟨L, hL⟩ := h
  by_cases hy0 : y (-1) = 0
  · by_cases hy1 : y 1 = 0
    · exact (fixed_endpoints_min hy hreg hy0 hy1).trans (free_ge_poly _ _ _)
    · obtain ⟨L', hL'⟩ := reflect_regular hreg
      have hn : (fun t : ℝ => y (-t)) (-1) ≠ 0 := by simpa using hy1
      have ht := endpoint_energy (v := fun t => -v (-t)) hL'.continuousOn hn
      rw [reflect_action _ (free_reflection coefficient)] at ht
      rw [ht]
      exact le_top
  · rw [endpoint_energy hL.continuousOn hy0]
    exact le_top

private theorem profile_free_eq (K : ℝ) :
    action (freeIntegrand K) profile profileDeriv = action (polynomial K) profile profileDeriv := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp [freeIntegrand, abs_of_nonneg (profile_nonneg ht)]

private theorem profile_energy (K : ℝ) : action (polynomial K) profile profileDeriv = 0 := by
  unfold action
  rw [← lintegral_zero (μ := volume.restrict timeInterval)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have he : profile t ^ 3 - (1 - t ^ 2) = 0 := sub_eq_zero.mpr (profile_cube ht)
  simp [polynomial, he]

private theorem zero_free_eq (K : ℝ) :
    action (polynomial K) (fun _ => 0) (fun _ => 0) =
      action (freeIntegrand K) (fun _ => 0) (fun _ => 0) := by
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp [freeIntegrand, not_lt.mpr (profile_nonneg ht)]

end OMA.Mo288335Proof

open OMA.Mo288335Proof in
theorem OMA.solution : type_of% @OMA.S_mo_288335.main := by
  refine ⟨coefficient, coefficient_pos, profile_admissible, profile_energy _,
    (profile_free_eq _).trans (profile_energy _), zero_energy_bounds.1,
    zero_energy_bounds.2.trans_lt ENNReal.ofReal_lt_top, zero_free_eq _, ?_⟩
  intro y v hy hreg
  exact ⟨free_endpoints_min hy hreg, fixed_endpoints_min hy hreg⟩
