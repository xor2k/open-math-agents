import OMAStatements.S_arxiv_1806_08497

open Real

private lemma part1 (t l : ℝ) (ht : 0 ≤ t) (_hl : 0 ≤ l)
    (hbound : t = 0 ∨ l < -Real.log (1 - Real.exp (-t))) :
    HasSum (fun k : ℕ => Real.exp (l * (k + 1)) * OMA.S_arxiv_1806_08497.law t k)
      (1 + Real.exp (t - l) - Real.exp t)⁻¹ := by
  rcases hbound with rfl | hlt
  · simp only [OMA.S_arxiv_1806_08497.law, neg_zero, Real.exp_zero, sub_self, zero_sub]
    have hfun : (fun k : ℕ => Real.exp (l * (k + 1)) * (1 * (0 : ℝ) ^ k)) =
        fun k : ℕ => if k = 0 then Real.exp l else 0 := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hfun]
    simpa [Real.exp_neg] using hasSum_ite_eq (0 : ℕ) (Real.exp l)
  · have ht_pos : 0 < t := by
      rcases lt_or_eq_of_le ht with ht_pos | rfl
      · exact ht_pos
      · simp at hlt
        linarith
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
    have h1_pos : 0 < 1 - Real.exp (-t) := sub_pos.mpr hexp_lt
    set r : ℝ := Real.exp l * (1 - Real.exp (-t))
    have hr_nonneg : 0 ≤ r := mul_nonneg (Real.exp_pos l).le h1_pos.le
    have hr_lt : r < 1 := by
      have h1 : Real.exp l < (1 - Real.exp (-t))⁻¹ := by
        calc
          Real.exp l < Real.exp (-Real.log (1 - Real.exp (-t))) := Real.exp_lt_exp.mpr hlt
          _ = (Real.exp (Real.log (1 - Real.exp (-t))))⁻¹ := Real.exp_neg _
          _ = (1 - Real.exp (-t))⁻¹ := by rw [Real.exp_log h1_pos]
      calc
        r = Real.exp l * (1 - Real.exp (-t)) := rfl
        _ < (1 - Real.exp (-t))⁻¹ * (1 - Real.exp (-t)) := by gcongr
        _ = 1 := inv_mul_cancel₀ h1_pos.ne'
    have hgeom : HasSum (fun k : ℕ => (Real.exp l * Real.exp (-t)) * r ^ k)
        ((Real.exp l * Real.exp (-t)) * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
    have hterm : (fun k : ℕ => Real.exp (l * (k + 1)) * OMA.S_arxiv_1806_08497.law t k) =
        fun k : ℕ => (Real.exp l * Real.exp (-t)) * r ^ k := by
      ext k
      simp only [OMA.S_arxiv_1806_08497.law, r, mul_pow]
      rw [mul_add, mul_one, Real.exp_add, mul_comm l (k : ℝ), Real.exp_nat_mul]
      ring
    rw [hterm]
    convert hgeom using 1
    have h1 : Real.exp l * Real.exp (-t) = (Real.exp (t - l))⁻¹ := by
      rw [← Real.exp_neg, neg_sub, ← Real.exp_add, sub_eq_add_neg]
    rw [h1, ← mul_inv_rev]
    congr 1
    dsimp only [r]
    rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, mul_assoc (Real.exp l),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hadd1 : -t + (t - l) = -l := by ring
    have hadd2 : l + -l = 0 := by ring
    have hadd3 : l + (t - l) = t := by ring
    rw [hadd1, hadd2, hadd3, Real.exp_zero]
    ring

private lemma part2 :
    ∃ C : ℝ, ∀ m : ℕ, ∃ s : ℝ,
      HasSum (fun k : ℕ => OMA.S_arxiv_1806_08497.law 2 (m + k)) s ∧
      s ≤ C * Real.exp (-(-Real.log (1 - Real.exp (-2)) / 2) * (m + 1)) := by
  set p : ℝ := 1 - Real.exp (-2)
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp_pos : 0 < p := sub_pos.mpr hexp_lt
  have hp_lt : p < 1 := sub_lt_self 1 hexp_pos
  refine ⟨p⁻¹, fun m => ⟨p ^ m, ?_, ?_⟩⟩
  · have hgeom : HasSum (fun k : ℕ => (Real.exp (-2) * p ^ m) * p ^ k)
        ((Real.exp (-2) * p ^ m) * (1 - p)⁻¹) :=
      (hasSum_geometric_of_lt_one hp_pos.le hp_lt).mul_left _
    have hterm : (fun k : ℕ => OMA.S_arxiv_1806_08497.law 2 (m + k)) =
        fun k : ℕ => (Real.exp (-2) * p ^ m) * p ^ k := by
      ext k
      simp only [OMA.S_arxiv_1806_08497.law, p, pow_add]
      ring
    rw [hterm]
    convert hgeom using 1
    have h1mp : 1 - p = Real.exp (-2) := by dsimp [p]; ring
    rw [h1mp, mul_comm (Real.exp (-2)) (p ^ m), mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]
  · have hrhs : Real.exp (-(-Real.log p / 2) * (m + 1)) = p ^ ((m + 1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos hp_pos]
      congr 1
      ring
    rw [hrhs]
    have hle : p ^ (m + 1 : ℝ) ≤ p ^ ((m + 1 : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_ge hp_pos hp_lt.le
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hpm : p ^ m = p⁻¹ * p ^ (m + 1 : ℝ) := by
      rw [← Real.rpow_natCast p m, Real.rpow_add hp_pos, Real.rpow_one]
      field_simp [hp_pos.ne']
    rw [hpm]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp_pos.le)

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main :=
  ⟨part1, part2⟩
