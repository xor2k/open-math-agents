import OMAStatements.S_arxiv_2009_03553

open Filter Topology BigOperators

private theorem choose_eq_falling_product (x : ℂ) (d : ℕ) :
    Ring.choose x d = (d.factorial : ℂ)⁻¹ * ∏ i ∈ Finset.range d, (x - i) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range]

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_03553.main := by
  intro k d ell _
  let a : ℂ := ((k + 1 : ℕ) : ℂ) / ell
  have hinv : Tendsto (fun m : ℝ => (m : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have hprod : Tendsto (fun m : ℝ => ∏ i ∈ Finset.range d, (a + (i : ℂ) * (m : ℂ)⁻¹))
      atTop (𝓝 (a ^ d)) := by
    simpa only [Finset.prod_const, Finset.card_range] using
      tendsto_finsetProd (a := fun _ => a) (Finset.range d) (fun i _ => by
        simpa only [mul_zero, add_zero] using (hinv.const_mul (i : ℂ)).const_add a)
  have hlim := (hprod.const_mul (d.factorial : ℂ)⁻¹).mul (hinv.pow (k * d))
  have heq : ∀ᶠ m : ℝ in atTop,
      (d.factorial : ℂ)⁻¹ * (∏ i ∈ Finset.range d, (a + (i : ℂ) * (m : ℂ)⁻¹)) *
        ((m : ℂ)⁻¹) ^ (k * d) =
      (-1 : ℂ) ^ d * Ring.choose (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell) d /
        (m : ℂ) ^ ((k + 1) * d) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hfactor (i : ℕ) : a + (i : ℂ) * (m : ℂ)⁻¹ =
        -(m : ℂ)⁻¹ * (-((k + 1 : ℕ) : ℂ) * (m : ℂ) / ell - i) := by
      dsimp [a]
      field_simp [hm']
      ring
    simp_rw [hfactor]
    rw [← Finset.pow_card_mul_prod, Finset.card_range, choose_eq_falling_product]
    simp only [div_eq_mul_inv, Nat.add_mul, one_mul, pow_add,
      show -(m : ℂ)⁻¹ = (-1 : ℂ) * (m : ℂ)⁻¹ by simp, mul_pow]
    ring
  have htarget : (d.factorial : ℂ)⁻¹ * a ^ d * (0 : ℂ) ^ (k * d) =
      if k = 0 then (ell⁻¹) ^ d / (d.factorial : ℂ) else if d = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst k
      simp [a, div_eq_mul_inv, mul_comm]
    · by_cases hd : d = 0
      · simp [hd, hk]
      · simp [hk, hd, zero_pow (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hd)).ne']
  rw [← htarget]
  exact hlim.congr' heq
