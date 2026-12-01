import OMAStatements.S_mo_230963

open OMA.S_mo_230963

private lemma endpoint_value (lam L α : ℝ) :
    u lam L α 0 = α / Real.sqrt lam *
      (Real.cosh (Real.sqrt lam * L / 2) / Real.sinh (Real.sqrt lam * L / 2)) := by
  unfold u
  rw [show Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) by ring,
    Real.cosh_neg, div_mul_eq_mul_div₀, mul_div_mul_comm]

private lemma endpoint_unbounded {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ M < α / Real.sqrt lam *
      (Real.cosh (Real.sqrt lam * L / 2) / Real.sinh (Real.sqrt lam * L / 2)) := by
  let s := Real.sqrt lam
  let A := α / s
  let B := max M 0 + 1
  have hs : 0 < s := Real.sqrt_pos.2 hlam
  have hA : 0 < A := div_pos hα hs
  have hB : 0 < B := add_pos_of_nonneg_of_pos (le_max_right M 0) zero_lt_one
  have hMB : M ≤ B := (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.continuousAt_iff.mp (Real.continuous_sinh.continuousAt (x := 0))
      (A / B) (div_pos hA hB)
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have hst : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hδ
  have hsmall' : Real.sinh t < A / B := by
    simpa only [Real.sinh_zero, Real.dist_eq, sub_zero, abs_of_pos hst] using hsmall htδ
  refine ⟨2 * t / s, div_pos (mul_pos two_pos ht) hs, ?_⟩
  change M < A * (Real.cosh (s * (2 * t / s) / 2) / Real.sinh (s * (2 * t / s) / 2))
  rw [show s * (2 * t / s) / 2 = t by field_simp, ← mul_div_assoc, lt_div_iff₀ hst]
  calc
    M * Real.sinh t ≤ B * Real.sinh t := mul_le_mul_of_nonneg_right hMB hst.le
    _ < B * (A / B) := mul_lt_mul_of_pos_left hsmall' hB
    _ = A := by field_simp
    _ ≤ A * Real.cosh t := le_mul_of_one_le_right hA.le (Real.one_le_cosh t)

theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  let s := Real.sqrt lam
  let c := α / (s * Real.sinh (s * L / 2))
  have hs : 0 < s := Real.sqrt_pos.2 hlam
  have hsq : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have ht : 0 < s * L / 2 := half_pos (mul_pos hs hL)
  have hSinh : 0 < Real.sinh (s * L / 2) := Real.sinh_pos_iff.2 ht
  have hc : 0 ≤ c := (div_pos hα (mul_pos hs hSinh)).le
  have harg (x : ℝ) : HasDerivAt (fun y : ℝ => s * (y - L / 2)) s x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const (L / 2)).const_mul s
  have hdu : deriv (u lam L α) = fun x => c * s * Real.sinh (s * (x - L / 2)) := by
    funext x
    exact (((harg x).cosh.const_mul c).congr_deriv (by ring)).deriv
  have hddu (x : ℝ) : deriv (deriv (u lam L α)) x = lam * u lam L α x := by
    rw [hdu]
    change deriv (fun y => c * s * Real.sinh (s * (y - L / 2))) x =
      lam * (c * Real.cosh (s * (x - L / 2)))
    exact (((harg x).sinh.const_mul (c * s)).congr_deriv (by rw [← hsq]; ring)).deriv
  have hleft : s * (0 - L / 2) = -(s * L / 2) := by ring
  have hright : s * (L - L / 2) = s * L / 2 := by ring
  have hflux : c * s * Real.sinh (s * L / 2) = α := by
    dsimp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ (mul_pos hs hSinh).ne']
  refine ⟨?_, ?_, ?_, ?_, endpoint_value lam L α, ?_, @endpoint_unbounded⟩
  · intro x
    rw [hddu, neg_add_cancel]
  · rw [hdu]
    change -(c * s * Real.sinh (s * (0 - L / 2))) = α
    rw [hleft, Real.sinh_neg, mul_neg, neg_neg, hflux]
  · rw [hdu]
    change c * s * Real.sinh (s * (L - L / 2)) = α
    rwa [hright]
  · intro x hx
    change c * Real.cosh (s * (x - L / 2)) ≤ c * Real.cosh (s * (0 - L / 2))
    rw [hleft, Real.cosh_neg]
    apply mul_le_mul_of_nonneg_left _ hc
    apply Real.cosh_le_cosh.2
    rw [abs_mul, abs_of_pos hs, abs_of_pos ht, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) hs.le
  · rw [endpoint_value]
    simp only [Real.sqrt_one, div_one, one_mul]
    have h : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.2 (by norm_num)
    exact (lt_div_iff₀ h).2 (by simpa only [one_mul] using Real.sinh_lt_cosh (1 / 2))
