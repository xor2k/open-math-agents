import OMAStatements.S_arxiv_2402_08262
open OMA.S_arxiv_2402_08262

open scoped ENNReal Topology

namespace OMA.S_arxiv_2402_08262

lemma radius_ge_one (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) :
    1 ≤ (ordinaryHypergeometricSeries ℂ a b c).radius := by
  classical
  by_cases hab : ∀ n : ℕ, (n : ℂ) ≠ -a ∧ (n : ℂ) ≠ -b
  · rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c]
    intro n
    exact ⟨(hab n).1, (hab n).2, fun h => hc n (neg_eq_iff_eq_neg.mp h.symm)⟩
  · obtain ⟨n, hn⟩ := not_forall.mp hab
    have hn' : (n : ℂ) = -a ∨ (n : ℂ) = -b := by tauto
    have hr : (ordinaryHypergeometricSeries ℂ a b c).radius = ⊤ := by
      apply FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero _ (n + 1)
      intro m
      have hlt : n < m + (n + 1) := by omega
      change FormalMultilinearSeries.ofScalars ℂ (ordinaryHypergeometricCoefficient a b c)
        (m + (n + 1)) = 0
      rcases hn' with ha | hb
      · have h := (ascPochhammer_eval_eq_zero_iff _ _).mpr ⟨n, hlt, ha⟩
        ext
        simp [FormalMultilinearSeries.ofScalars, ordinaryHypergeometricCoefficient, h]
      · have h := (ascPochhammer_eval_eq_zero_iff _ _).mpr ⟨n, hlt, hb⟩
        ext
        simp [FormalMultilinearSeries.ofScalars, ordinaryHypergeometricCoefficient, h]
    rw [hr]
    exact le_top

lemma coeff_succ (a b c : ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a * b / c) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold ordinaryHypergeometricCoefficient
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  simp only [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one, mul_inv]
  rw [div_eq_mul_inv]
  calc
    _ = (((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ)⁻¹)) *
        (a * b * c⁻¹ * ((n.factorial : ℂ)⁻¹ *
          Polynomial.eval (a + 1) (ascPochhammer ℂ n) *
          Polynomial.eval (b + 1) (ascPochhammer ℂ n) *
          (Polynomial.eval (c + 1) (ascPochhammer ℂ n))⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

lemma hypergeometric_summable_norm (a b c z : ℂ) (hc : ∀ n : ℕ, c ≠ -(n : ℂ))
    (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖ordinaryHypergeometricCoefficient a b c n * z ^ n‖ := by
  have hzr : ‖z‖ₑ < (ordinaryHypergeometricSeries ℂ a b c).radius := by
    apply lt_of_lt_of_le _ (radius_ge_one a b c hc)
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr hz
  have hzball : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius := by
    simpa [edist_zero_right] using hzr
  have h := (ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hzball
  simpa only [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using h

lemma hypergeometric_tsum (a b c z : ℂ) :
    ordinaryHypergeometric a b c z =
      ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * z ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]

end OMA.S_arxiv_2402_08262

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_08262.main := by
  intro a b c z hc hz
  have hc' (n : ℕ) : c + 1 ≠ -(n : ℂ) := by
    intro h
    apply hc (n + 1)
    push_cast
    linear_combination h
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  let g (n : ℕ) (y : ℂ) := ordinaryHypergeometricCoefficient a b c (n + 1) * y ^ (n + 1)
  let d (n : ℕ) (y : ℂ) :=
    (a * b / c) * (ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n * y ^ n)
  have hnormr : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hu : Summable fun n : ℕ => ‖d n (r : ℂ)‖ := by
    simpa only [d, norm_mul] using
      (hypergeometric_summable_norm (a + 1) (b + 1) (c + 1) (r : ℂ) hc'
        (by rwa [hnormr])).mul_left ‖a * b / c‖
  have hg (n : ℕ) (y : ℂ) : HasDerivAt (g n) (d n y) y := by
    have hdval : d n y = ordinaryHypergeometricCoefficient a b c (n + 1) *
        (((n + 1 : ℕ) : ℂ) * y ^ (n + 1 - 1)) := by
      simp only [d, Nat.add_sub_cancel]
      rw [← mul_assoc, ← coeff_succ a b c n]
      ring
    rw [hdval]
    exact (hasDerivAt_pow (n + 1) y).const_mul
      (ordinaryHypergeometricCoefficient a b c (n + 1))
  have hb (n : ℕ) (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) r) :
      ‖d n y‖ ≤ ‖d n (r : ℂ)‖ := by
    have hyr : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    simp only [d, norm_mul, norm_pow, hnormr]
    gcongr
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr0
  have hzball : z ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  have hgzero : Summable fun n : ℕ => g n 0 := by
    simp [g, pow_succ]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (fun n y _ => hg n y) hb hzero hgzero hzball
  have heq : ordinaryHypergeometric a b c =ᶠ[𝓝 z]
      (fun y => ordinaryHypergeometricCoefficient a b c 0 + ∑' n : ℕ, g n y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
    have hyr : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [hypergeometric_tsum]
    simpa only [g, pow_zero, mul_one] using
      (hypergeometric_summable_norm a b c y hc (hyr.trans hr)).of_norm.tsum_eq_zero_add
  rw [(hd.const_add (ordinaryHypergeometricCoefficient a b c 0)
    |>.congr_of_eventuallyEq heq).deriv, hypergeometric_tsum]
  exact tsum_mul_left
