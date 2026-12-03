import OMAStatements.S_arxiv_2304_11368

open OMA.S_arxiv_2304_11368

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368.main := by
  intro k σ β hσ hβ
  have hσpos : 0 < σ := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  let A : ℝ := max 1 (4 * σ / β)
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨A ^ σ, Real.rpow_pos_of_pos hApos _, ?_⟩
  intro m ε hm hε hεm i ρ x hi hρ hρσ hx
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hεm ⊢
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hqpos : 0 < 2 * (m : ℝ) := by positivity
  have hε1 : ε < 1 := by
    refine lt_of_le_of_lt hεm ((inv_lt_one₀ hqpos).2 ?_)
    linarith
  have hic : (i : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hi
  let d : ℝ := (1 - ε) / (m : ℝ)
  let t : ℝ := 1 - (1 - ε) * (i : ℝ) / (m : ℝ)
  let u : ℝ := 1 - (1 - ε) * ((i + 1 : ℕ) : ℝ) / (m : ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr hε1) hmpos
  have htu : t = u + d := by
    simp only [t, u, d, Nat.cast_add, Nat.cast_one]
    ring
  have hu_eq : u = ε + ((m : ℝ) - (i : ℝ) - 1) * d := by
    simp only [u, d, Nat.cast_add, Nat.cast_one]
    field_simp [hmpos.ne']
    ring
  have hdu : d ≤ u := by
    rw [hu_eq]
    have hprod := mul_nonneg (show 0 ≤ (m : ℝ) - (i : ℝ) - 2 by linarith) hd.le
    linarith
  have hu : 0 < u := hd.trans_le hdu
  have ht : 0 < t := by rw [htu]; positivity
  have ht1 : t ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le)
      (Nat.cast_nonneg i)) hmpos.le)
  have hut : u ≤ t := by linarith
  have ht2u : t ≤ 2 * u := by linarith
  have hdub : d ≤ (m : ℝ)⁻¹ := by
    simpa only [one_div] using
      (div_le_div_of_nonneg_right (show 1 - ε ≤ 1 by linarith) hmpos.le)
  let p : ℝ := σ * ε / β
  have hp : 0 < p := div_pos (mul_pos hσpos hε) hβ
  let w : ℝ := fineNode σ ε β m (i + 1) - fineNode σ ε β m i
  have hn : fineNode σ ε β m i = -p * Real.log t := rfl
  have hn' : fineNode σ ε β m (i + 1) = -p * Real.log u := rfl
  have hw : w = p * Real.log (t / u) := by
    dsimp only [w]
    rw [hn, hn', Real.log_div ht.ne' hu.ne']
    ring
  have hw0 : 0 ≤ w := by
    rw [hw, Real.log_div ht.ne' hu.ne']
    exact mul_nonneg hp.le (sub_nonneg.mpr (Real.log_le_log hu hut))
  have hlog : Real.log (t / u) ≤ d / u := by
    calc
      Real.log (t / u) ≤ t / u - 1 := Real.log_le_sub_one_of_pos (div_pos ht hu)
      _ = d / u := by
        rw [htu, add_div, div_self hu.ne']
        ring
  have hq0 : 0 ≤ (2 * (m : ℝ))⁻¹ := (inv_pos.mpr hqpos).le
  have hbound : w * t ≤ A * (ε * (2 * (m : ℝ))⁻¹) := by
    calc
      w * t ≤ (p * (d / u)) * t :=
        mul_le_mul_of_nonneg_right
          (by rw [hw]; exact mul_le_mul_of_nonneg_left hlog hp.le) ht.le
      _ = (p * d) * (t / u) := by ring
      _ ≤ (p * d) * 2 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).2 ht2u) (mul_nonneg hp.le hd.le)
      _ = (2 * p) * d := by ring
      _ ≤ (2 * p) * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hdub (by positivity)
      _ = (4 * σ / β) * (ε * (2 * (m : ℝ))⁻¹) := by
        dsimp only [p]
        field_simp [hmpos.ne', hβ.ne']
        ring
      _ ≤ A * (ε * (2 * (m : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hε.le hq0)
  have hexp : Real.exp (-β * x / ε) ≤ t ^ σ := by
    rw [Real.rpow_def_of_pos ht]
    apply Real.exp_le_exp.mpr
    calc
      -β * x / ε ≤ -β * fineNode σ ε β m i / ε :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hβ.le)) hε.le
      _ = Real.log t * σ := by
        rw [hn]
        dsimp only [p]
        field_simp [hε.ne', hβ.ne']
  change w ^ ρ * Real.exp (-β * x / ε) ≤ A ^ σ * ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ
  calc
    _ ≤ w ^ ρ * t ^ ρ :=
      mul_le_mul_of_nonneg_left
        (hexp.trans (Real.rpow_le_rpow_of_exponent_ge ht ht1 hρσ))
        (Real.rpow_nonneg hw0 _)
    _ = (w * t) ^ ρ := (Real.mul_rpow hw0 ht.le).symm
    _ ≤ (A * (ε * (2 * (m : ℝ))⁻¹)) ^ ρ :=
      Real.rpow_le_rpow (mul_nonneg hw0 ht.le) hbound hρ
    _ = A ^ ρ * ε ^ ρ * ((2 * (m : ℝ))⁻¹) ^ ρ := by
      rw [Real.mul_rpow hApos.le (mul_nonneg hε.le hq0), Real.mul_rpow hε.le hq0, mul_assoc]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hA hρσ)
          (Real.rpow_nonneg hε.le _))
        (Real.rpow_nonneg hq0 _)
