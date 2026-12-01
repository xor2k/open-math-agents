import OMAStatements.S_mo_236244

open scoped BigOperators Topology
open Filter

private theorem digit_mul_step (y : ℝ) (hy : 0 ≤ y) {b : ℕ} (hb : 0 < b) :
    ((⌊y * (b : ℝ)⌋₊ % b : ℕ) : ℝ) =
      (b : ℝ) * Int.fract y - Int.fract (y * b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hfract : 0 ≤ Int.fract y * (b : ℝ) :=
    mul_nonneg (Int.fract_nonneg y) hb'.le
  have hlt : ⌊Int.fract y * (b : ℝ)⌋₊ < b :=
    (Nat.floor_lt hfract).2 (mul_lt_of_lt_one_left hb' (Int.fract_lt_one y))
  have hdecomp : y * (b : ℝ) = Int.fract y * b + ((⌊y⌋₊ * b : ℕ) : ℝ) := by
    rw [Nat.cast_mul, natCast_floor_eq_intCast_floor hy, ← add_mul, Int.fract_add_floor]
  have hfloor :
      ⌊y * (b : ℝ)⌋₊ = ⌊Int.fract y * (b : ℝ)⌋₊ + ⌊y⌋₊ * b := by
    rw [hdecomp, Nat.floor_add_natCast hfract]
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hfloor
  push_cast at hcast
  rw [hfloor, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  change (⌊Int.fract y * (b : ℝ)⌋₊ : ℝ) =
    (b : ℝ) * (y - (⌊y⌋ : ℝ)) - (y * b - (⌊y * (b : ℝ)⌋ : ℝ))
  rw [← natCast_floor_eq_intCast_floor hy,
    ← natCast_floor_eq_intCast_floor (mul_nonneg hy hb'.le)]
  -- The remainder digit is the part of the new floor that is left after shifting.
  linear_combination -hcast

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb
  let y := Int.fract (q : ℝ)
  let d := Real.digits y b
  let r (n : ℕ) := ((b : ℝ)⁻¹) ^ n * Int.fract (y * (b : ℝ) ^ n)
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := zero_lt_one.trans hb'
  -- Each digit is the decrease in the rescaled fractional part.
  have hterm (n : ℕ) : Real.ofDigitsTerm d n = r n - r (n + 1) := by
    have hscale : y * (b : ℝ) ^ (n + 1) = (y * (b : ℝ) ^ n) * b := by
      rw [pow_succ, mul_assoc]
    have hd :
        ((d n : ℕ) : ℝ) =
          (b : ℝ) * Int.fract (y * (b : ℝ) ^ n) -
            Int.fract ((y * (b : ℝ) ^ n) * b) := by
      change ((⌊y * (b : ℝ) ^ (n + 1)⌋₊ % b : ℕ) : ℝ) = _
      rw [hscale]
      exact digit_mul_step _ (mul_nonneg (Int.fract_nonneg _) (by positivity))
        (zero_lt_one.trans hb)
    rw [Real.ofDigitsTerm, hd, ← inv_pow]
    dsimp only [r]
    rw [hscale, pow_succ ((b : ℝ)⁻¹)]
    calc
      _ = ((b : ℝ) * (b : ℝ)⁻¹) * (((b : ℝ)⁻¹) ^ n * Int.fract (y * (b : ℝ) ^ n)) -
          (((b : ℝ)⁻¹) ^ n * (b : ℝ)⁻¹) * Int.fract ((y * (b : ℝ) ^ n) * b) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hbpos.ne', one_mul]
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i = y - r n := by
    induction n with
    | zero => simp [r, y, Int.fract_fract]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hterm]
      ring
  have hr_nonneg (n : ℕ) : 0 ≤ r n :=
    mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hr_le (n : ℕ) : r n ≤ ((b : ℝ)⁻¹) ^ n :=
    mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  have hpow : Tendsto (fun n : ℕ => ((b : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((inv_lt_one₀ hbpos).2 hb')
  have hr_zero : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hpow hr_nonneg hr_le
  constructor
  · change HasSum (Real.ofDigitsTerm d) y
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) y).2 ?_
    · unfold Real.ofDigitsTerm
      positivity
    · simpa only [hsum, sub_zero] using (tendsto_const_nhds (x := y)).sub hr_zero
  · intro N
    change (⌊(q : ℝ)⌋ : ℝ) + (∑ i ∈ Finset.range N, Real.ofDigitsTerm d i) ≤ (q : ℝ) ∧
      (q : ℝ) - ((⌊(q : ℝ)⌋ : ℝ) + (∑ i ∈ Finset.range N, Real.ofDigitsTerm d i)) ≤
        ((b : ℝ)⁻¹) ^ N
    rw [hsum, show y = (q : ℝ) - ⌊(q : ℝ)⌋ from rfl]
    exact ⟨by linarith [hr_nonneg N], by linarith [hr_le N]⟩
