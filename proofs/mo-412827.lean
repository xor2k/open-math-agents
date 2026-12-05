import OMAStatements.S_mo_412827
open OMA.S_mo_412827
open scoped Manifold ContDiff BigOperators
open Filter MvPolynomial
lemma mo412827_ratio {i j k l : ℕ} (h : j < l ∨ j = l ∧ i < k) :
    Tendsto (fun t : ℝ => (t ^ i * Real.exp t ^ j) / (t ^ k * Real.exp t ^ l)) atTop (nhds 0) := by
  rcases h with hj | ⟨rfl, hi⟩
  · have hexp (t : ℝ) : Real.exp t ^ j / Real.exp t ^ l = Real.exp (-(↑(l - j) * t)) := by
      calc
        _ = Real.exp t ^ j / (Real.exp t ^ j * Real.exp t ^ (l - j)) := by
          rw [← pow_add, Nat.add_sub_of_le hj.le]
        _ = _ := by
          rw [Real.exp_neg, Real.exp_nat_mul]
          field_simp [Real.exp_ne_zero]
    refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 ≤ t := zero_le_one.trans ht
      have hcast : (1 : ℝ) ≤ ↑(l - j) := Nat.one_le_cast.mpr (by omega)
      have harg : -(↑(l - j) * t) ≤ -t := by
        simpa only [one_mul, neg_le_neg_iff] using
          (neg_le_neg (mul_le_mul_of_nonneg_right hcast ht0))
      rw [← div_mul_div_comm, hexp]
      exact mul_le_mul (div_le_self (pow_nonneg ht0 _) (one_le_pow₀ ht))
        (Real.exp_monotone harg) (Real.exp_pos _).le (pow_nonneg ht0 _)
  · have hlim : Tendsto (fun t : ℝ => (t ^ (k - i))⁻¹) atTop (nhds 0) :=
      (tendsto_pow_atTop (α := ℝ) (n := k - i) (by omega)).inv_tendsto_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← div_mul_div_comm, div_self (pow_ne_zero _ (Real.exp_ne_zero t)), mul_one]
    rw [show t ^ k = t ^ i * t ^ (k - i) by rw [← pow_add, Nat.add_sub_of_le hi.le]]
    field_simp [ne_of_gt ht]

theorem OMA.solution : type_of% @OMA.S_mo_412827.main := by
  intro x e hx he
  rw [algebraicIndependent_iff]
  intro p hp
  have heval (t : ℝ) :
      ∑ m ∈ p.support, coeff m p * (t ^ m 0 * Real.exp t ^ m 1) = 0 := by
    let ev : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom t
    have H := congrArg ev hp
    change ev (MvPolynomial.aeval ![x, e] p) = ev 0 at H
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_zero] at H
    have hC (r : ℝ) : ev (algebraMap ℝ _ r) = r := by
      rw [Algebra.algebraMap_eq_smul_one]
      change (r • (1 : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯)) t = r
      simp
    have hx' : ev x = t := hx t
    have he' : ev e = Real.exp t := he t
    simpa [map_mul, map_prod, map_pow, hC, hx', he', Fin.prod_univ_two] using H
  by_contra hn
  have hne : p.support.Nonempty := support_nonempty.mpr hn
  obtain ⟨d₁, hd₁, h₁⟩ := Finset.exists_max_image p.support (fun m => m 1) hne
  let s := p.support.filter fun m => m 1 = d₁ 1
  have hs : s.Nonempty := ⟨d₁, Finset.mem_filter.mpr ⟨hd₁, rfl⟩⟩
  obtain ⟨d, hds, h₀⟩ := Finset.exists_max_image s (fun m => m 0) hs
  obtain ⟨hd, hdj⟩ := Finset.mem_filter.mp hds
  have hlt : ∀ m ∈ p.support.erase d, m 1 < d 1 ∨ m 1 = d 1 ∧ m 0 < d 0 := by
    intro m hm
    obtain ⟨hmne, hm⟩ := Finset.mem_erase.mp hm
    have hb : m 1 ≤ d 1 := hdj ▸ h₁ m hm
    rcases lt_or_eq_of_le hb with hb | hb
    · exact Or.inl hb
    right
    refine ⟨hb, lt_of_le_of_ne (h₀ m (Finset.mem_filter.mpr ⟨hm, hb.trans hdj⟩)) ?_⟩
    intro ha
    apply hmne
    exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have hterm (m : Fin 2 →₀ ℕ) (hm : m ∈ p.support.erase d) :
      Tendsto (fun t : ℝ => coeff m p *
        ((t ^ m 0 * Real.exp t ^ m 1) / (t ^ d 0 * Real.exp t ^ d 1))) atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℝ => coeff m p) atTop (nhds (coeff m p)) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul (mo412827_ratio (hlt m hm))
  have hsum : Tendsto (fun t : ℝ => ∑ m ∈ p.support.erase d,
      coeff m p * ((t ^ m 0 * Real.exp t ^ m 1) / (t ^ d 0 * Real.exp t ^ d 1)))
      atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (p.support.erase d) hterm)
  have hconst : Tendsto (fun _ : ℝ => -(coeff d p)) atTop (nhds 0) :=
    hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hden : t ^ d 0 * Real.exp t ^ d 1 ≠ 0 := by positivity
      have hz := congrArg (fun z : ℝ => z / (t ^ d 0 * Real.exp t ^ d 1)) (heval t)
      simp only [Finset.sum_div, zero_div] at hz
      rw [← Finset.sum_erase_add _ _ hd, mul_div_assoc (coeff d p), div_self hden, mul_one] at hz
      simp only [mul_div_assoc] at hz ⊢
      linarith)
  have hc : -(coeff d p) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact mem_support_iff.mp hd (neg_eq_zero.mp hc)
