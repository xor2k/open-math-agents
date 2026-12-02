import OMAStatements.S_arxiv_2112_01976

open Set Real OMA.S_arxiv_2112_01976

/-- A positive, nonincreasing power factor preserves the sign change of the
other factor and makes the derivative nonincreasing to the left of the zero. -/
private theorem shape_of_factored_deriv {f k : ℝ → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : r ≤ 0) (hk : StrictAntiOn k (Ioi 0)) (hka : k a = 0)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (t ^ r * k t) t) :
    IsMaxOn f (Ioi 0) a ∧ StrictMonoOn f (Ioo 0 a) ∧ ConcaveOn ℝ (Ioo 0 a) f := by
  have hpos : ∀ t ∈ Ioo 0 a, 0 < k t := by
    intro t ht
    simpa only [hka] using hk ht.1 ha ht.2
  have hleft : StrictMonoOn f (Ioc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 a)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro t ht
    rw [(hd t ht.1).deriv]
    exact mul_pos (rpow_pos_of_pos ht.1 r) (hpos t ht)
  have hright : StrictAntiOn f (Ici a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici a)
      (fun t ht => (hd t (ha.trans_le ht)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    have ht₀ := ha.trans ht
    rw [(hd t ht₀).deriv]
    apply mul_neg_of_pos_of_neg (rpow_pos_of_pos ht₀ r)
    simpa only [hka] using hk ha ht₀ ht
  refine ⟨?_, hleft.mono Ioo_subset_Ioc_self, ?_⟩
  · intro t ht
    rcases le_total t a with h | h
    · exact hleft.monotoneOn ⟨ht, h⟩ ⟨ha, le_rfl⟩ h
    · exact hright.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 a)
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun t ht => (hd t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx y hy hxy
      rw [(hd x hx.1).deriv, (hd y hy.1).deriv]
      exact mul_le_mul (rpow_le_rpow_of_nonpos hx.1 hxy hr)
        (hk.antitoneOn hx.1 hy.1 hxy) (hpos y hy).le (rpow_nonneg hx.1.le r)

private theorem sign_of_positive_mul {u : ℝ → ℝ} {c t : ℝ}
    (hu : StrictMonoOn u (Ioi 0)) (hu₁ : u 1 = 0) (hc : 0 < c) (ht : 0 < t) :
    SignType.sign (c * u t) = SignType.sign (t - 1) := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hneg : u t < 0 := by
      simpa only [hu₁] using hu ht (mem_Ioi.mpr zero_lt_one) h
    rw [sign_neg (mul_neg_of_pos_of_neg hc hneg), sign_neg (sub_neg.mpr h)]
  · rw [hu₁, mul_zero, sub_self]
  · have hpos : 0 < u t := by
      simpa only [hu₁] using hu (mem_Ioi.mpr zero_lt_one) ht h
    rw [sign_pos (mul_pos hc hpos), sign_pos (sub_pos.mpr h)]

private theorem g_swap (p q : ℝ) : g p q = g q p := by
  funext t
  rcases eq_or_ne p q with rfl | h
  · rfl
  · simp only [g, if_neg h, if_neg h.symm]
    rw [show t ^ p - t ^ q = -(t ^ q - t ^ p) by ring,
      show p - q = -(q - p) by ring, neg_div_neg_eq]

private theorem τ_swap (p q : ℝ) : τ p q = τ q p := by
  rcases eq_or_ne p q with rfl | h
  · rfl
  · simp only [τ, if_neg h, if_neg h.symm]
    rw [show 1 / (q - p) = -(1 / (p - q)) by rw [← div_neg, neg_sub],
      rpow_neg_eq_inv_rpow, inv_div]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01976.main := by
  intro p q hp hq
  wlog hpq : p ≤ q generalizing p q
  · simpa only [g_swap q p, τ_swap q p] using this q p hq hp (le_of_not_ge hpq)
  rcases hpq.eq_or_lt with rfl | hpq
  · have hτ : 1 < τ p p := by
      simpa [τ, one_lt_exp_iff] using
        (div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hp)
    let k (t : ℝ) := p * log t + 1
    have hk : StrictAntiOn k (Ioi 0) := by
      intro x hx y hy hxy
      exact add_lt_add_left (mul_lt_mul_of_neg_left (log_lt_log hx hxy) hp) 1
    have hkτ : k (τ p p) = 0 := by
      simp [k, τ]
      field_simp [hp.ne]
      ring
    have hg : g p p = fun t : ℝ => t ^ p * log t := by
      funext t
      simp [g]
    have hd (t : ℝ) (ht : 0 < t) :
        HasDerivAt (g p p) (t ^ (p - 1) * k t) t := by
      have hvalue : t ^ (p - 1) * k t = p * t ^ (p - 1) * log t + t ^ p * t⁻¹ := by
        dsimp only [k]
        rw [rpow_sub_one ht.ne', div_eq_mul_inv]
        ring
      rw [hg, hvalue]
      exact (hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).mul (hasDerivAt_log ht.ne')
    obtain ⟨hmax, hmono, hconc⟩ :=
      shape_of_factored_deriv (zero_lt_one.trans hτ) (by linarith : p - 1 ≤ 0) hk hkτ hd
    refine ⟨⟨hτ, hmax⟩, ?_, hmono, hconc⟩
    intro t ht
    simpa only [hg] using
      sign_of_positive_mul strictMonoOn_log log_one (rpow_pos_of_pos ht p) ht
  · have hdifference : 0 < q - p := sub_pos.mpr hpq
    have hbase : 1 < p / q := (one_lt_div_of_neg hq).mpr hpq
    have hτ : 1 < τ p q := by
      rw [τ, if_neg hpq.ne]
      exact one_lt_rpow hbase (one_div_pos.mpr hdifference)
    let k (t : ℝ) := (q * t ^ (q - p) - p) / (q - p)
    have hpower : StrictMonoOn (fun t : ℝ => t ^ (q - p)) (Ioi 0) :=
      fun _ hx _ _ hxy => rpow_lt_rpow (le_of_lt hx) hxy hdifference
    have hk : StrictAntiOn k (Ioi 0) := by
      intro x hx y hy hxy
      exact div_lt_div_of_pos_right
        (sub_lt_sub_right (mul_lt_mul_of_neg_left (hpower hx hy hxy) hq) p) hdifference
    have hkτ : k (τ p q) = 0 := by
      simp only [k, τ, if_neg hpq.ne, one_div,
        rpow_inv_rpow (zero_lt_one.trans hbase).le hdifference.ne']
      field_simp [hq.ne, hdifference.ne']
      ring
    have hg : g p q = fun t : ℝ => (t ^ q - t ^ p) / (q - p) := by
      rw [g_swap p q]
      funext t
      simp only [g, if_neg hpq.ne.symm]
    have hd (t : ℝ) (ht : 0 < t) :
        HasDerivAt (g p q) (t ^ (p - 1) * k t) t := by
      have hvalue : t ^ (p - 1) * k t =
          (q * t ^ (q - 1) - p * t ^ (p - 1)) / (q - p) := by
        dsimp only [k]
        rw [show q - 1 = (p - 1) + (q - p) by ring, rpow_add ht]
        ring
      rw [hg, hvalue]
      exact ((hasDerivAt_rpow_const (p := q) (Or.inl ht.ne')).sub
        (hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))).div_const (q - p)
    obtain ⟨hmax, hmono, hconc⟩ :=
      shape_of_factored_deriv (zero_lt_one.trans hτ) (by linarith : p - 1 ≤ 0) hk hkτ hd
    refine ⟨⟨hτ, hmax⟩, ?_, hmono, hconc⟩
    intro t ht
    have hfactor : g p q t = (t ^ p / (q - p)) * (t ^ (q - p) - 1) := by
      rw [hg]
      change (t ^ q - t ^ p) / (q - p) = _
      have hpow : t ^ q = t ^ p * t ^ (q - p) := by
        rw [← rpow_add ht, show p + (q - p) = q by ring]
      rw [hpow]
      ring
    rw [hfactor]
    exact sign_of_positive_mul (u := fun x => x ^ (q - p) - 1)
      (fun _ hx _ hy hxy => sub_lt_sub_right (hpower hx hy hxy) 1)
      (by simp) (div_pos (rpow_pos_of_pos ht p) hdifference) ht
