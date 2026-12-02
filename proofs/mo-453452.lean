import OMAStatements.S_mo_453452

open Filter Finset PowerSeries OMA.S_mo_453452

-- Apply the Frobenius expansion as in oeis-a176827, using Fermat's theorem over ZMod.
private theorem pow_eq_expand {p : ℕ} [hp : Fact p.Prime] (f : PowerSeries (ZMod p)) :
    f ^ p = f.expand p hp.out.ne_zero := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod p) p hp.out.ne_zero (f := f)
  change PowerSeries.map (frobenius (ZMod p) p) (f.expand p hp.out.ne_zero) = f ^ p at h
  rw [← h]
  ext n
  simp only [coeff_map, frobenius_def, ZMod.pow_card]

private theorem coeff_geometric_mul_expand {p : ℕ} (hp : p ≠ 0)
    (f : PowerSeries (ZMod p)) (n : ℕ) :
    coeff n ((∑ j ∈ range p, X ^ j) * f.expand p hp) = coeff (n / p) f := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  rw [sum_mul, map_sum, sum_eq_single_of_mem (n % p) (mem_range.mpr (Nat.mod_lt n hp0))]
  · rw [coeff_X_pow_mul', if_pos (Nat.mod_le _ _),
      show n - n % p = p * (n / p) by have := Nat.mod_add_div n p; omega,
      coeff_expand_mul]
  · intro j hj hne
    rw [coeff_X_pow_mul']
    split_ifs with hjn
    · apply coeff_expand_of_not_dvd
      intro hd
      have hmod : (n - j) % p = 0 := Nat.mod_eq_zero_of_dvd hd
      apply hne
      calc
        j = j % p := (Nat.mod_eq_of_lt (mem_range.mp hj)).symm
        _ = n % p := by
          calc
            j % p = ((n - j) + j) % p := by rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod]
            _ = n % p := by rw [Nat.sub_add_cancel hjn]
    · rfl

private theorem equidistributed_of_repetition {p : ℕ} (hp : 0 < p)
    {f h : PowerSeries (ZMod p)} (hc : ∀ n : ℕ, h.coeff n = f.coeff (n / p))
    (hf : Equidistributed f) : Equidistributed h := by
  intro a
  let indicator : ℕ → ℝ := fun q => if f.coeff q = a then 1 else 0
  have hblock (q r : ℕ) (hr : r ≤ p) :
      (∑ j ∈ range r, if h.coeff (p * q + j) = a then (1 : ℝ) else 0) =
        (r : ℝ) * indicator q := by
    calc
      _ = ∑ _j ∈ range r, indicator q := by
        apply sum_congr rfl
        intro j hj
        have hjp : j < p := (mem_range.mp hj).trans_le hr
        have hdiv : (p * q + j) / p = q := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp,
            Nat.div_eq_of_lt hjp, zero_add]
        rw [hc, hdiv]
      _ = _ := by simp
  have hfull (q : ℕ) : countValue h a (p * q) = (p : ℝ) * countValue f a q := by
    induction q with
    | zero => simp [countValue]
    | succ q ih =>
      rw [Nat.mul_succ]
      simp only [countValue] at ih ⊢
      rw [sum_range_add, ih, hblock q p le_rfl, sum_range_succ, mul_add]
  have hcount (n : ℕ) :
      countValue h a n = (p : ℝ) * countValue f a (n / p) +
        (↑(n % p) : ℝ) * indicator (n / p) := by
    conv_lhs => rw [← Nat.div_add_mod n p]
    unfold countValue
    rw [sum_range_add, ← countValue, hfull, hblock _ _ (Nat.mod_lt n hp).le]
    rfl
  have hrest : Tendsto (fun n : ℕ => ((n % p : ℕ) : ℝ) * indicator (n / p) / (n : ℝ))
      atTop (nhds 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (p : ℝ)) _ _
      tendsto_natCast_atTop_atTop
    · exact Eventually.of_forall fun n => by
        dsimp [indicator]
        split_ifs <;> positivity
    · exact Eventually.of_forall fun n => by
        dsimp [indicator]
        split_ifs
        · rw [mul_one]
          exact_mod_cast (Nat.mod_lt n hp).le
        · rw [mul_zero]
          positivity
  have hquot : Tendsto (fun n : ℕ => countValue f a (n / p) / ((n / p : ℕ) : ℝ))
      atTop (nhds (1 / (p : ℝ))) :=
    (hf a).comp (Nat.tendsto_div_const_atTop hp.ne')
  have hscale : Tendsto (fun n : ℕ => 1 - ((n % p : ℕ) : ℝ) / (n : ℝ))
      atTop (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hp)
  refine (show Tendsto
    (fun n : ℕ => (1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) *
      (countValue f a (n / p) / ((n / p : ℕ) : ℝ)) +
      ((n % p : ℕ) : ℝ) * indicator (n / p) / (n : ℝ))
    atTop (nhds (1 / (p : ℝ))) by
      simpa only [one_mul, add_zero] using (hscale.mul hquot).add hrest).congr' ?_
  filter_upwards [eventually_ge_atTop p] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp.trans_le hn).ne'
  have hq0 : ((n / p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hn hp).ne'
  have hsplit : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.div_add_mod n p
  rw [hcount, add_div]
  congr 1
  field_simp
  linear_combination -countValue f a (n / p) * hsplit

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _ hg
  let : Fact p.Prime := ⟨hp⟩
  have hprod :
      f * g = (∑ j ∈ range p, X ^ j) * f.expand p hp.ne_zero := by
    rw [hg, ← pow_eq_expand,
      show f * ((∑ j ∈ range p, X ^ j) * f ^ (p - 1)) =
          (∑ j ∈ range p, X ^ j) * (f ^ (p - 1) * f) by ac_rfl,
      ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  exact equidistributed_of_repetition hp.pos
    (fun n => hprod ▸ coeff_geometric_mul_expand hp.ne_zero f n) hf
