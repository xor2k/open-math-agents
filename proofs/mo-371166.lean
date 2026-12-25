import OMAStatements.S_mo_371166

open OMA.S_mo_371166 Polynomial Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_371166.main := by
  have poly_lead_tendsto : ∀ (P : Polynomial ℂ) (n : ℕ), P.natDegree ≤ n →
      Tendsto (fun p : ℕ => P.eval (p : ℂ) / ((p : ℂ) ^ n)) atTop
        (nhds (if P.natDegree < n then 0 else P.coeff n)) := by
    intro P n hle
    by_cases hlt : P.natDegree < n
    · simp only [hlt, ite_true]
      have hsum : ∀ p : ℕ, 0 < p →
          P.eval (p : ℂ) / ((p : ℂ) ^ n) =
            ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((p : ℂ) ^ (i : ℤ) / (p : ℂ) ^ n) := by
        intro p hp
        rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_assoc, zpow_natCast]
      have hlim : Tendsto (fun p : ℕ =>
          ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (1 / (p : ℂ) ^ (n - i))) atTop (nhds 0) := by
        have h0 : ∑ i ∈ Finset.range (P.natDegree + 1), (0 : ℂ) = 0 := by simp
        rw [← h0]
        refine tendsto_finset_sum _ fun i hi => ?_
        have hi_lt : i < n := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hlt
        have hpos : 0 < n - i := Nat.sub_pos_of_lt hi_lt
        have ht : Tendsto (fun p : ℕ => (1 : ℂ) / (p : ℂ) ^ (n - i)) atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have : (fun p : ℕ => ‖(1 : ℂ) / (p : ℂ) ^ (n - i)‖) = fun p : ℕ => ((p : ℝ) ^ (n - i))⁻¹ := by
            ext p; simp [one_div]
          rw [this]
          exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hpos.ne').comp tendsto_natCast_atTop_atTop)
        simpa using ht.const_mul (P.coeff i)
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with p hp
      rw [hsum p hp]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hlt.le
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [zpow_natCast]
      have hpow : (p : ℂ) ^ n = (p : ℂ) ^ i * (p : ℂ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i hp0)]
    · have heq : P.natDegree = n := le_antisymm hle (not_lt.mp hlt)
      simp only [hlt, ite_false]
      have hlim : Tendsto (fun p : ℕ =>
          ∑ i ∈ Finset.range (n + 1), P.coeff i * (1 / (p : ℂ) ^ (n - i))) atTop (nhds (P.coeff n)) := by
        have hsum_eq : (∑ i ∈ Finset.range (n + 1), if i = n then P.coeff n else (0 : ℂ)) = P.coeff n := by
          simp
        rw [← hsum_eq]
        refine tendsto_finset_sum _ fun i hi => ?_
        by_cases hin : i = n
        · simp [hin]
        · simp only [hin, ite_false]
          have hi_lt : i < n := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hin
          have hpos : 0 < n - i := Nat.sub_pos_of_lt hi_lt
          have ht : Tendsto (fun p : ℕ => (1 : ℂ) / (p : ℂ) ^ (n - i)) atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have : (fun p : ℕ => ‖(1 : ℂ) / (p : ℂ) ^ (n - i)‖) = fun p : ℕ => ((p : ℝ) ^ (n - i))⁻¹ := by
              ext p; simp [one_div]
            rw [this]
            exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hpos.ne').comp tendsto_natCast_atTop_atTop)
          simpa using ht.const_mul (P.coeff i)
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with p hp
      rw [Polynomial.eval_eq_sum_range, heq, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [mul_div_assoc]
      have hpow : (p : ℂ) ^ n = (p : ℂ) ^ i * (p : ℂ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i hp0)]
  have lefschetz_bound : ∀ (d : ℕ) (b : Fin (d + 1) → ℕ)
      (α : ∀ k : Fin (d + 1), ℕ → Fin (b k) → ℂ) (p : ℕ),
      (∀ k j, ‖α k p j‖ = (p : ℝ) ^ ((k : ℝ) / 2)) →
      1 ≤ p →
      ‖lefschetzSum d b α p‖ ≤ (∑ k : Fin (d + 1), (b k : ℝ)) * (p : ℝ) ^ ((d : ℝ) / 2) := by
    intro d b α p hα hp1
    unfold lefschetzSum
    calc ‖∑ k : Fin (d + 1), (-1 : ℂ) ^ (k : ℕ) * ∑ j : Fin (b k), α k p j‖
        ≤ ∑ k : Fin (d + 1), ‖(-1 : ℂ) ^ (k : ℕ) * ∑ j : Fin (b k), α k p j‖ := norm_sum_le _ _
      _ = ∑ k : Fin (d + 1), ‖∑ j : Fin (b k), α k p j‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      _ ≤ ∑ k : Fin (d + 1), ∑ j : Fin (b k), ‖α k p j‖ :=
          Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ = ∑ k : Fin (d + 1), (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [hα k]
      _ ≤ ∑ k : Fin (d + 1), (b k : ℝ) * (p : ℝ) ^ ((d : ℝ) / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hle : (k : ℝ) / 2 ≤ (d : ℝ) / 2 := by
            have : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
            linarith
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) hle
      _ = (∑ k : Fin (d + 1), (b k : ℝ)) * (p : ℝ) ^ ((d : ℝ) / 2) := by
          rw [Finset.sum_mul]
  have deg_bound : ∀ (d : ℕ) (b : Fin (d + 1) → ℕ)
      (α : ∀ k : Fin (d + 1), ℕ → Fin (b k) → ℂ)
      (P : Polynomial ℂ) (S : Set ℕ),
      S.Infinite →
      (∀ p ∈ S, ∀ k j, ‖α k p j‖ = (p : ℝ) ^ ((k : ℝ) / 2)) →
      (∀ p ∈ S, P.eval (p : ℂ) = lefschetzSum d b α p) →
      P.natDegree ≤ d / 2 := by
    intro d b α P S hS hα hP
    by_contra hgt
    push_neg at hgt
    set n := P.natDegree
    have hn_pos : 0 < n := by omega
    have hlead_ne : P.coeff n ≠ 0 := by
      have hP0 : P ≠ 0 := by
        intro h0
        subst h0
        simp [n] at hn_pos
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hnorm_pos : 0 < ‖P.coeff n‖ := norm_pos_iff.mpr hlead_ne
    have hexp_pos : (d : ℝ) / 2 < (n : ℝ) := by
      have : d < 2 * n := by omega
      have hcast : (d : ℝ) < 2 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hgap_pos : 0 < (n : ℝ) - (d : ℝ) / 2 := sub_pos.mpr hexp_pos
    set B : ℝ := ∑ k : Fin (d + 1), (b k : ℝ)
    -- Choose M large enough that for all p >= M:
    -- ‖P.eval p / p^n - P.coeff n‖ < ‖P.coeff n‖ / 2
    -- AND B * p^(d/2 - n) < ‖P.coeff n‖ / 2
    have ht1 : Tendsto (fun p : ℕ => P.eval (p : ℂ) / ((p : ℂ) ^ n)) atTop (nhds (P.coeff n)) := by
      have := poly_lead_tendsto P n le_rfl
      simpa [n] using this
    have ht2 : Tendsto (fun p : ℕ => B * (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ))) atTop (nhds 0) := by
      have hr : Tendsto (fun p : ℕ => (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ))) atTop (nhds 0) := by
        have := (tendsto_rpow_neg_atTop hgap_pos).comp tendsto_natCast_atTop_atTop
        refine this.congr fun p => ?_
        show (p : ℝ) ^ (-((n : ℝ) - (d : ℝ) / 2)) = (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ))
        congr 1; ring
      simpa using hr.const_mul B
    have hev1 : ∀ᶠ p : ℕ in atTop, ‖P.eval (p : ℂ) / ((p : ℂ) ^ n) - P.coeff n‖ < ‖P.coeff n‖ / 2 := by
      rw [Metric.tendsto_atTop] at ht1
      obtain ⟨M, hM⟩ := ht1 (‖P.coeff n‖ / 2) (half_pos hnorm_pos)
      filter_upwards [eventually_ge_atTop M] with p hp
      simpa [dist_eq_norm] using hM p hp
    have hev2 : ∀ᶠ p : ℕ in atTop, B * (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ)) < ‖P.coeff n‖ / 2 := by
      rw [Metric.tendsto_atTop] at ht2
      obtain ⟨M, hM⟩ := ht2 (‖P.coeff n‖ / 2) (half_pos hnorm_pos)
      filter_upwards [eventually_ge_atTop M] with p hp
      have := hM p hp
      have hnn : 0 ≤ B * (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ)) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rw [dist_zero_right, Real.norm_of_nonneg hnn] at this
      exact this
    rw [Filter.eventually_atTop] at hev1 hev2
    obtain ⟨M1, hM1⟩ := hev1
    obtain ⟨M2, hM2⟩ := hev2
    obtain ⟨p, hpS, hp_gt⟩ := hS.exists_gt (max (max M1 M2) 1)
    have hp1 : 1 ≤ p := by omega
    have hpM1 : M1 ≤ p := by omega
    have hpM2 : M2 ≤ p := by omega
    have hlow : ‖P.coeff n‖ / 2 < ‖P.eval (p : ℂ) / ((p : ℂ) ^ n)‖ := by
      have htri := norm_sub_norm_le (P.coeff n) (P.eval (p : ℂ) / ((p : ℂ) ^ n))
      rw [norm_sub_rev] at htri
      linarith [hM1 p hpM1]
    have hhigh : ‖P.eval (p : ℂ) / ((p : ℂ) ^ n)‖ ≤ B * (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ)) := by
      rw [hP p hpS, norm_div, norm_pow, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp1) n
      calc ‖lefschetzSum d b α p‖ / (p : ℝ) ^ n
          ≤ (B * (p : ℝ) ^ ((d : ℝ) / 2)) / (p : ℝ) ^ n :=
            div_le_div_of_nonneg_right (lefschetz_bound d b α p (hα p hpS) hp1) hpos.le
        _ = B * ((p : ℝ) ^ ((d : ℝ) / 2) / (p : ℝ) ^ (n : ℝ)) := by
            rw [mul_div_assoc, Real.rpow_natCast]
        _ = B * (p : ℝ) ^ ((d : ℝ) / 2 - (n : ℝ)) := by
            rw [← Real.rpow_sub (by exact_mod_cast hp1)]
    linarith [hM2 p hpM2]
  refine ⟨deg_bound, ?_, ?_, ?_⟩
  · intro m b α P S hS hα hP
    have hdeg : P.natDegree ≤ m := by
      have := deg_bound (2 * m) b α P S hS hα hP
      omega
    have ht : Tendsto (fun p : ℕ => ‖P.eval (p : ℂ) / ((p : ℂ) ^ m)‖) atTop
        (nhds ‖P.coeff m‖) := by
      have ht0 := poly_lead_tendsto P m hdeg
      by_cases hlt : P.natDegree < m
      · have hcm : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        simp only [hlt, ite_true] at ht0
        rw [hcm, norm_zero]
        simpa using ht0.norm
      · simp only [hlt, ite_false] at ht0
        simpa using ht0.norm
    have hB : Tendsto (fun p : ℕ =>
        (b ⟨2 * m, by omega⟩ : ℝ) +
          (∑ k ∈ Finset.univ.erase (⟨2 * m, by omega⟩ : Fin (2 * m + 1)), (b k : ℝ)) *
            (p : ℝ) ^ (-(1 / 2 : ℝ))) atTop
        (nhds (b ⟨2 * m, by omega⟩ : ℝ)) := by
      have hr : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.add (hr.const_mul _))
    by_contra hbad
    push_neg at hbad
    set ε := (‖P.coeff m‖ - (b ⟨2 * m, by omega⟩ : ℝ)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    rw [Metric.tendsto_atTop] at ht hB
    obtain ⟨M1, hM1⟩ := ht ε hε
    obtain ⟨M2, hM2⟩ := hB ε hε
    obtain ⟨p, hpS, hp_gt⟩ := hS.exists_gt (max (max M1 M2) 1)
    have hp1 : 1 ≤ p := by omega
    have hlow : ‖P.coeff m‖ - ε < ‖P.eval (p : ℂ) / ((p : ℂ) ^ m)‖ := by
      have := hM1 p (by omega)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).1]
    have hhigh_B : (b ⟨2 * m, by omega⟩ : ℝ) +
        (∑ k ∈ Finset.univ.erase (⟨2 * m, by omega⟩ : Fin (2 * m + 1)), (b k : ℝ)) *
          (p : ℝ) ^ (-(1 / 2 : ℝ)) < (b ⟨2 * m, by omega⟩ : ℝ) + ε := by
      have := hM2 p (by omega)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).2]
    have hbound_p : ‖P.eval (p : ℂ) / ((p : ℂ) ^ m)‖ ≤
        (b ⟨2 * m, by omega⟩ : ℝ) +
          (∑ k ∈ Finset.univ.erase (⟨2 * m, by omega⟩ : Fin (2 * m + 1)), (b k : ℝ)) *
            (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hP p hpS, norm_div, norm_pow, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp1) m
      rw [div_le_iff₀ hpos]
      unfold lefschetzSum
      calc ‖∑ k : Fin (2 * m + 1), (-1 : ℂ) ^ (k : ℕ) * ∑ j : Fin (b k), α k p j‖
          ≤ ∑ k : Fin (2 * m + 1), (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2) := by
            calc ‖∑ k : Fin (2 * m + 1), (-1 : ℂ) ^ (k : ℕ) * ∑ j : Fin (b k), α k p j‖
                ≤ ∑ k : Fin (2 * m + 1), ‖(-1 : ℂ) ^ (k : ℕ) * ∑ j : Fin (b k), α k p j‖ := norm_sum_le _ _
              _ = ∑ k : Fin (2 * m + 1), ‖∑ j : Fin (b k), α k p j‖ := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              _ ≤ ∑ k : Fin (2 * m + 1), ∑ j : Fin (b k), ‖α k p j‖ :=
                  Finset.sum_le_sum fun k _ => norm_sum_le _ _
              _ = ∑ k : Fin (2 * m + 1), (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp [hα p hpS k]
        _ = (b ⟨2 * m, by omega⟩ : ℝ) * (p : ℝ) ^ m +
            ∑ k ∈ Finset.univ.erase (⟨2 * m, by omega⟩ : Fin (2 * m + 1)),
              (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨2 * m, by omega⟩ : Fin (2 * m + 1)))]
            congr 1
            have : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
            rw [this, Real.rpow_natCast]
        _ ≤ (b ⟨2 * m, by omega⟩ : ℝ) * (p : ℝ) ^ m +
            ∑ k ∈ Finset.univ.erase (⟨2 * m, by omega⟩ : Fin (2 * m + 1)),
              (b k : ℝ) * (p : ℝ) ^ ((m : ℝ) - 1 / 2) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hne : k ≠ ⟨2 * m, by omega⟩ := Finset.ne_of_mem_erase hk
            have hlt_k : (k : ℕ) < 2 * m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hne (Fin.ext h))
            have hcast : (k : ℝ) ≤ (2 * m : ℝ) - 1 := by
              have h1 : (k : ℝ) + 1 ≤ (2 * m : ℝ) := by exact_mod_cast hlt_k
              linarith
            have hexp : (k : ℝ) / 2 ≤ (m : ℝ) - 1 / 2 := by linarith
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1 : (1 : ℝ) ≤ (p : ℝ)) hexp
        _ = ((b ⟨2 * m, by omega⟩ : ℝ) +
              (∑ k ∈ Finset.univ.erase (⟨2 * m, by omega⟩ : Fin (2 * m + 1)), (b k : ℝ)) *
                (p : ℝ) ^ (-(1 / 2 : ℝ))) * (p : ℝ) ^ m := by
            rw [← Finset.sum_mul, add_mul, mul_assoc]
            congr 2
            rw [← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_add (by exact_mod_cast hp1 : (0 : ℝ) < (p : ℝ))]
            congr 1; ring
    have hcontr : ‖P.coeff m‖ - ε < (b ⟨2 * m, by omega⟩ : ℝ) + ε :=
      lt_of_lt_of_le hlow (le_trans hbound_p hhigh_B.le)
    dsimp [ε] at hcontr
    linarith
  · intro N c c' S hS hEq
    let P : Polynomial ℂ := ∑ i : Fin N, Polynomial.C (c i : ℂ) * Polynomial.X ^ (i : ℕ)
    let Q : Polynomial ℂ := ∑ i : Fin N, Polynomial.C (c' i : ℂ) * Polynomial.X ^ (i : ℕ)
    have hPQ : P = Q := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (hS.image (Set.injOn_of_injective (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℂ)))).mono ?_
      rintro _ ⟨p, hpS, rfl⟩
      simpa [P, Q, Polynomial.eval_finsetSum] using hEq p hpS
    funext i
    have hc : P.coeff i = Q.coeff i := congrArg (fun R => R.coeff i) hPQ
    have hcoeff : ∀ (f : Fin N → ℕ),
        (∑ j : Fin N, Polynomial.C (f j : ℂ) * Polynomial.X ^ (j : ℕ)).coeff i = (f i : ℂ) := by
      intro f
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      have : ∀ x : Fin N, (if (i : ℕ) = (x : ℕ) then (f x : ℂ) else 0) = if x = i then (f x : ℂ) else 0 := by
        intro x
        by_cases h : x = i
        · subst h; simp
        · have h' : (i : ℕ) ≠ (x : ℕ) := fun heq => h (Fin.ext heq.symm)
          simp [h, h']
      simp [this]
    have hci : (c i : ℂ) = (c' i : ℂ) := by
      change (∑ j : Fin N, Polynomial.C (c j : ℂ) * Polynomial.X ^ (j : ℕ)).coeff i =
        (∑ j : Fin N, Polynomial.C (c' j : ℂ) * Polynomial.X ^ (j : ℕ)).coeff i at hc
      rw [hcoeff c, hcoeff c'] at hc
      exact hc
    exact_mod_cast hci
  · intro p
    refine ⟨![(p : ℂ), Complex.I * (p : ℂ), -(Complex.I * (p : ℂ))], ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [Complex.norm_I]
    · simp [Fin.sum_univ_three]
    · intro hp
      intro h
      have h1 : Complex.I * (p : ℂ) = 1 * (p : ℂ) := by simpa using h
      have h2 : Complex.I = (1 : ℂ) := mul_right_cancel₀ (by exact_mod_cast hp.ne') h1
      have := congrArg Complex.im h2
      norm_num at this
