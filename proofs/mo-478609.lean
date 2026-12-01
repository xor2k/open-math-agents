import OMAStatements.S_mo_478609

open OMA.S_mo_478609

private lemma cast_nat_dist (i j : ℕ) : (Nat.dist i j : ℝ) = |(i : ℝ) - j| := by
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hji, Nat.cast_sub hji,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]

theorem OMA.solution : type_of% @OMA.S_mo_478609.main := by
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let q : ℝ := 2 - 1 / ((k : ℝ) + 1)
  have hk1 : 0 < (k : ℝ) + 1 := by linarith
  have hq1 : 1 < q := by
    have h : 1 / ((k : ℝ) + 1) < 1 := (div_lt_iff₀ hk1).2 (by linarith)
    dsimp [q]
    linarith
  have hq2 : q < 2 := sub_lt_self _ (one_div_pos.mpr hk1)
  have hq : 0 < q := by linarith
  let a : ℝ := 1 / q
  have ha_half : 1 / 2 < a := (div_lt_div_iff_of_pos_left zero_lt_one (by norm_num) hq).2 hq2
  have ha_one : a < 1 := (div_lt_iff₀ hq).2 (by simpa using hq1)
  refine ⟨2 * a, by linarith, ?_⟩
  intro N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := a / N
  have hδ : 0 < δ := div_pos (by linarith) hN'
  have hδN : δ < 1 / (N : ℝ) := (div_lt_div_iff_of_pos_right hN').2 ha_one
  have ratio (i j : ℕ) : gridDist N i j / δ = (Nat.dist i j : ℝ) * q := by
    change gridDist N i j / (a / N) = _
    rw [gridDist, ← cast_nat_dist, div_div_div_cancel_right₀ hN'.ne']
    change (Nat.dist i j : ℝ) / (1 / q) = _
    rw [div_div_eq_mul_div, div_one]
  -- Every allowed edge crossing m grid steps has rounded length 2m in units of δ.
  have edgeCeil {i j : ℕ} (hij : i ≠ j) (hclose : gridDist N i j ≤ k * δ) :
      ⌈gridDist N i j / δ⌉₊ = 2 * Nat.dist i j := by
    rw [ratio]
    have hm : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
    have hm0 : (0 : ℝ) ≤ Nat.dist i j := by positivity
    have hmq : (Nat.dist i j : ℝ) * q ≤ k := by
      rw [← ratio]
      exact (div_le_iff₀ hδ).2 hclose
    have hmk : (Nat.dist i j : ℝ) ≤ k :=
      (le_mul_of_one_le_right hm0 hq1.le).trans hmq
    have hfrac : (Nat.dist i j : ℝ) / ((k : ℝ) + 1) < 1 := by
      apply (div_lt_iff₀ hk1).2
      linarith
    apply (Nat.ceil_eq_iff (by omega)).2
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * Nat.dist i j)]
    push_cast
    constructor
    · simp only [q, mul_sub, mul_one_div]
      linarith
    · exact (mul_le_mul_of_nonneg_left hq2.le hm0).trans_eq (mul_comm _ _)
  have hd : 2 * δ * (N : ℝ) = 2 * a := by
    change 2 * (a / N) * N = _
    rw [mul_assoc, div_mul_cancel₀ _ hN'.ne']
  refine ⟨δ, hδ, hδN.le, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ hij
    have hm : 1 ≤ Nat.dist i j := Nat.dist_pos_of_ne hij
    have hm' : (1 : ℝ) ≤ Nat.dist i j := by exact_mod_cast hm
    apply hδN.trans_le
    unfold gridDist
    rw [← cast_nat_dist]
    exact div_le_div_of_nonneg_right hm' hN'.le
  · intro x hx
    have hx0 : 0 ≤ x * N := mul_nonneg hx.1 hN'.le
    have hxN : x * N ≤ N := mul_le_of_le_one_left hN'.le hx.2
    let z := round (x * (N : ℝ))
    have hz0 : 0 ≤ z := by
      change 0 ≤ round (x * (N : ℝ))
      rw [round_eq, Int.floor_nonneg]
      linarith
    have hzN : z ≤ (N : ℤ) := by
      change round (x * (N : ℝ)) ≤ (N : ℤ)
      rw [round_eq, Int.floor_le_iff, Int.cast_natCast]
      linarith
    have hz_cast : (z.toNat : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
    refine ⟨z.toNat, Int.toNat_le.mpr hzN, ?_⟩
    calc
      dist x ((z.toNat : ℝ) / N) = |x * N - (z : ℝ)| / N := by
        have hscaled : x - (z : ℝ) / N = (x * N - (z : ℝ)) / N := by
          rw [sub_div, mul_div_cancel_right₀ _ hN'.ne']
        rw [Real.dist_eq, hz_cast, hscaled, abs_div, abs_of_pos hN']
      _ ≤ (1 / 2) / N := div_le_div_of_nonneg_right (abs_sub_round _) hN'.le
      _ < δ := (div_lt_div_iff_of_pos_right hN').2 ha_half
  · have forward (n i : ℕ) (hi : i + n ≤ N) : Walk k N δ i (i + n) (2 * δ * n) := by
      induction n generalizing i with
      | zero => simpa using Walk.nil (k := k) (δ := δ) i (by simpa using hi : i ≤ N)
      | succ n ih =>
        have hdist : Nat.dist i (i + 1) = 1 := by
          rw [Nat.dist_eq_sub_of_le (by omega : i ≤ i + 1)]
          omega
        have hclose : gridDist N i (i + 1) ≤ k * δ := by
          apply (div_le_iff₀ hδ).1
          rw [ratio, hdist, Nat.cast_one, one_mul]
          exact hq2.le.trans hk'
        have hstep := Walk.step (by omega : i ≤ N) (by omega : i + 1 ≤ N)
          (by omega : i ≠ i + 1) hclose (ih (i + 1) (by omega))
        rw [edgeCeil (by omega : i ≠ i + 1) hclose, hdist, mul_one, Nat.cast_ofNat] at hstep
        rw [show i + (n + 1) = i + 1 + n by omega,
          show 2 * δ * (↑(n + 1) : ℝ) = 2 * δ + 2 * δ * n by push_cast; ring]
        exact hstep
    simpa only [zero_add, hd] using forward N 0 (by simp)
  · have lower {i j : ℕ} {w : ℝ} (h : Walk k N δ i j w) : 2 * δ * ((j : ℝ) - i) ≤ w := by
      induction h with
      | nil i hi => simp
      | @step i j l w hi hj hne hclose rest ih =>
        have hij : (j : ℝ) - i ≤ Nat.dist i j := by
          rw [cast_nat_dist]
          linarith [neg_abs_le ((i : ℝ) - j)]
        rw [edgeCeil hne hclose, Nat.cast_mul, Nat.cast_ofNat]
        calc
          2 * δ * ((l : ℝ) - i) = 2 * δ * ((j : ℝ) - i) + 2 * δ * ((l : ℝ) - j) := by ring
          _ ≤ 2 * δ * (Nat.dist i j : ℝ) + w :=
            add_le_add (mul_le_mul_of_nonneg_left hij (by positivity)) ih
          _ = 2 * (Nat.dist i j : ℝ) * δ + w := by ring
    intro w hw
    simpa only [Nat.cast_zero, sub_zero, hd] using lower hw
