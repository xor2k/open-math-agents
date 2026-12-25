import OMAStatements.S_mo_215445
import Mathlib.Analysis.Complex.Trigonometric

open OMA.S_mo_215445
open Filter Set Metric
open scoped Topology BigOperators

namespace OMA.P_mo_215445

lemma no_extension (h : ℂ → ℂ) (hc : ContinuousAt h 0)
    (he : ∀ z : ℂ, z.im ≠ 0 → expInv z = h z) : False := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  obtain ⟨r, hr⟩ := exists_gt (max (1 / δ) (‖h 0‖ + 1))
  have h₁ := (le_max_left (1 / δ) (‖h 0‖ + 1)).trans_lt hr
  have h₂ := (le_max_right (1 / δ) (‖h 0‖ + 1)).trans_lt hr
  have hr0 : 0 < r := (div_pos zero_lt_one hδ).trans h₁
  let w : ℂ := (r : ℂ) + Complex.I
  have hre : w.re = r := by simp [w]
  have him : w.im = 1 := by simp [w]
  have hw : w ≠ 0 := by intro h0; simp [h0] at him
  have hwn : r ≤ ‖w‖ := by simpa [hre, abs_of_pos hr0] using Complex.abs_re_le_norm w
  have hz : dist w⁻¹ 0 < δ := by
    rw [dist_zero_right, norm_inv, ← one_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hw)).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp (h₁.trans_le hwn))
  have hi : (w⁻¹).im ≠ 0 := by
    rw [Complex.inv_im, him]
    exact div_ne_zero (by norm_num) (by simpa using hw)
  have hu := hnear hz
  have hnorm : ‖h w⁻¹‖ = Real.exp r := by
    rw [← he _ hi, expInv, one_div, inv_inv, Complex.norm_exp, hre]
  have htri := dist_triangle (h w⁻¹) (h 0) 0
  rw [dist_zero_right, dist_zero_right, hnorm] at htri
  linarith [Real.add_one_le_exp r]

lemma pairing (m : ℕ) :
    expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) ∧
      expInvPairing (fun z : ℂ => z ^ m) ≠ 0 := by
  have hn (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have he : expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) := by
    unfold expInvPairing
    rw [tsum_eq_single m]
    · rw [iteratedDeriv_fun_pow_zero, if_pos rfl]
      field_simp [hn]
    · intro k hk
      rw [iteratedDeriv_fun_pow_zero, if_neg hk, Nat.cast_zero, zero_div]
  exact ⟨he, he ▸ div_ne_zero one_ne_zero (hn (m + 1))⟩

lemma distribution_vanishes (T : DistributionSupportedAtZero) :
    ∃ N : ℕ, ∀ m : ℕ, N < m → ∀ χ : ℝ → ℂ, IsCutoffAtZero χ →
      T.toFun (fun x : ℝ => χ x * (x : ℂ) ^ m) = 0 := by
  let K := closedBall (0 : ℝ) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨N, C, hC, horder⟩ := T.exists_order_bound K hK
  refine ⟨N, ?_⟩
  intro m hm χ hχ
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : ℝ → ℂ := fun x => (b x : ℂ) * (x : ℂ) ^ m
  let u : ℝ → ℂ := fun x => χ x * (x : ℂ) ^ m
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (hc.comp b.contDiff).mul (hc.pow m)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := hχ.1.mul (hc.pow m)
  have huc : HasCompactSupport u := hχ.2.1.mul_right
  have hs (r : ℝ) (hr : 1 ≤ r) :
      tsupport (fun x : ℝ => f (r * x) / (r : ℂ) ^ m) ⊆ K := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hx1 : 1 < |x| := by simpa [K, Metric.mem_closedBall, Real.dist_eq] using hn
    have hb : b (r * x) = 0 := b.zero_of_le_dist (show 1 ≤ dist (r * x) 0 by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by linarith : 0 ≤ r)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg x)])
    exact hx (by simp [f, hb])
  have hfk : tsupport f ⊆ K := by simpa using hs 1 le_rfl
  have hdiff (j : ℕ) : ContDiff ℝ j f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hbound (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ B := by
    have hd := ((hdiff j).continuous_iteratedDeriv' j).norm
    obtain ⟨B, hB⟩ := hK.bddAbove_image hd.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hfk h))
      rw [hz.iteratedDeriv_eq j]
      simpa using (le_max_right B 0)
  choose A hA hAB using hbound
  let B := ∑ j ∈ Finset.range (N + 1), A j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hA j
  have hBN {j : ℕ} (hj : j ≤ N) (x : ℝ) : ‖iteratedDeriv j f x‖ ≤ B :=
    (hAB j x).trans (Finset.single_le_sum (fun k _ => hA k) (Finset.mem_range.mpr (by omega)))
  by_contra hz
  have hv : 0 < ‖T.toFun u‖ := norm_pos_iff.mpr hz
  obtain ⟨r, hr⟩ := exists_gt (max 1 (C * B / ‖T.toFun u‖))
  have hr1 : 1 ≤ r := ((le_max_left _ _).trans_lt hr).le
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let g : ℝ → ℂ := fun x => f (r * x) / (r : ℂ) ^ m
  have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => r * x) := contDiff_const.mul contDiff_id
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (hf.comp hscale).div_const _
  have hgk : tsupport g ⊆ K := hs r hr1
  have hgc : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hgk
  have hrg : (r : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr0.ne')
  have hb := b.eventuallyEq_one.comp_tendsto (show Tendsto (fun x : ℝ => r * x) (𝓝 0) (𝓝 0) by
    simpa [ContinuousAt] using hscale.continuous.continuousAt (x := 0))
  have hsame : u =ᶠ[𝓝 0] g := by
    filter_upwards [hχ.2.2, hb] with x hx hy
    change b (r * x) = 1 at hy
    simp [u, g, f, hx, hy, Complex.ofReal_mul, mul_pow, hrg]
  have hd : 0 ∉ tsupport (u - g) := notMem_tsupport_iff_eventuallyEq.mpr
    (hsame.mono fun x hx => by simp [Pi.sub_apply, hx])
  have he := T.map_add (u - g) g (hu.sub hg) (huc.sub hgc) hg hgc
  have hzero : T.toFun (u - g) = 0 := T.supp_zero _ (hu.sub hg) (huc.sub hgc) hd
  rw [sub_add_cancel, hzero, zero_add] at he
  have hest := horder g hg hgc hgk (B / r) (div_nonneg hB hr0.le)
  have hsmall : ‖T.toFun u‖ ≤ C * (B / r) := by
    rw [he]
    apply hest
    intro j hj x _
    have hjm : j + 1 ≤ m := by omega
    change ‖iteratedDeriv j (fun x => f (r * x) / (r : ℂ) ^ m) x‖ ≤ B / r
    rw [iteratedDeriv_div_const, iteratedDeriv_comp_const_smul (hdiff j), norm_div,
      norm_smul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    apply (div_le_iff₀ (pow_pos hr0 _)).mpr
    have hp : r ^ j * r ≤ r ^ m := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr1 hjm
    calc
      r ^ j * ‖iteratedDeriv j f (r * x)‖ ≤ r ^ j * B :=
        mul_le_mul_of_nonneg_left (hBN hj _) (pow_nonneg hr0.le _)
      _ = (B / r) * (r ^ j * r) := by field_simp
      _ ≤ (B / r) * r ^ m := mul_le_mul_of_nonneg_left hp (div_nonneg hB hr0.le)
  have hgt := (le_max_right 1 (C * B / ‖T.toFun u‖)).trans_lt hr
  rw [← mul_div_assoc] at hsmall
  linarith [(le_div_iff₀ hr0).mp hsmall, (div_lt_iff₀ hv).mp hgt]

end OMA.P_mo_215445

open OMA.P_mo_215445

theorem OMA.solution : type_of% @OMA.S_mo_215445.main := by
  have hd : DifferentiableOn ℂ expInv {z : ℂ | z ≠ 0} := fun z hz =>
    ((differentiableAt_const (c := (1 : ℂ))).div differentiableAt_id hz).cexp.differentiableWithinAt
  refine ⟨hd, ?_, pairing, distribution_vanishes, ?_⟩
  · refine ⟨hd.mono (fun z hz h => hz (by simp [h])), ?_⟩
    intro h
    rw [toHyperfunction, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨f, hf, he⟩ := h
    exact no_extension f (hf 0).continuousAt he
  · rintro ⟨T, χ, hχ, h⟩
    obtain ⟨N, hN⟩ := distribution_vanishes T
    exact (pairing (N + 1)).2 ((h (N + 1)).symm.trans (hN _ (Nat.lt_succ_self _) _ hχ))
