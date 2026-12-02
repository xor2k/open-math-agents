import OMAStatements.S_mo_277662

open OMA.S_mo_277662

private lemma hasSum_affine_geometric {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (a b : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n * (a + b * n))
      (a * (1 - r)⁻¹ + b * (r / (1 - r) ^ 2)) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr₁
  refine (((hasSum_geometric_of_lt_one hr hr₁).mul_left a).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left b)).congr_fun ?_
  intro n
  ring

private lemma hasSum_product {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : ℕ × ℕ ↦ f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp hp₁
  let q := 1 - p
  have hq : 0 < q := sub_pos.mpr hp₁
  have hq₁ : q < 1 := sub_lt_self _ hp
  have hs : q ^ 2 < 1 := by nlinarith [mul_pos hq (sub_pos.mpr hq₁)]
  have hpow (i : ℕ) : (q ^ 2) ^ i = (q ^ i) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have geomSq := hasSum_geometric_of_lt_one (sq_nonneg q) hs
  have geom := hasSum_geometric_of_lt_one hq.le hq₁

  -- On the diagonal, the logarithm is affine in the common disappearance turn.
  have diag := (hasSum_affine_geometric (sq_nonneg q) hs
    (2 * Real.log p) (2 * Real.log q)).mul_left (p ^ 2)
  have diagEq (i : ℕ) :
      Pdiag p i * Real.log (Pdiag p i) =
        p ^ 2 * ((q ^ 2) ^ i * (2 * Real.log p + (2 * Real.log q) * i)) := by
    change (q ^ i * p) ^ 2 * Real.log ((q ^ i * p) ^ 2) = _
    rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hq.ne') hp.ne', Real.log_pow,
      hpow]
    ring

  -- Off the diagonal, factor the exponential weights in the first turn and the gap.
  have offTurn := hasSum_affine_geometric (sq_nonneg q) hs
    (Real.log 2 + 2 * Real.log p + Real.log q) (2 * Real.log q)
  have offGap : HasSum (fun d : ℕ ↦ q ^ d * (Real.log q * d))
      (Real.log q * (q / (1 - q) ^ 2)) := by
    simpa only [zero_add, zero_mul] using hasSum_affine_geometric hq.le hq₁ 0 (Real.log q)
  have off := ((hasSum_product offTurn geom).add (hasSum_product geomSq offGap)).mul_left
    (2 * p ^ 2 * q)
  have offEq (x : ℕ × ℕ) :
      Poff p x * Real.log (Poff p x) =
        2 * p ^ 2 * q *
          ((q ^ 2) ^ x.1 *
              (Real.log 2 + 2 * Real.log p + Real.log q + (2 * Real.log q) * x.1) * q ^ x.2 +
            (q ^ 2) ^ x.1 * (q ^ x.2 * (Real.log q * x.2))) := by
    rcases x with ⟨i, d⟩
    change (2 * (q ^ i * p) * (q ^ (i + d + 1) * p)) *
      Real.log (2 * (q ^ i * p) * (q ^ (i + d + 1) * p)) = _
    have hi : q ^ i * p ≠ 0 := (mul_pos (pow_pos hq i) hp).ne'
    have hj : q ^ (i + d + 1) * p ≠ 0 := (mul_pos (pow_pos hq _) hp).ne'
    have htwo : (2 : ℝ) ≠ 0 := by norm_num
    rw [Real.log_mul (mul_ne_zero htwo hi) hj, Real.log_mul htwo hi,
      Real.log_mul (pow_ne_zero _ hq.ne') hp.ne',
      Real.log_mul (pow_ne_zero _ hq.ne') hp.ne', Real.log_pow, Real.log_pow]
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one, hpow]
    ring

  unfold entropy2
  rw [(diag.congr_fun diagEq).tsum_eq, (off.congr_fun offEq).tsum_eq]
  have hqSub : 1 - q = p := by dsimp [q]; ring
  have hqSqSub : 1 - q ^ 2 = p * (2 - p) := by dsimp [q]; ring
  have h₂ : (2 - p) ≠ 0 := by linarith
  rw [hqSub, hqSqSub]
  dsimp [q]
  field_simp [hp.ne', h₂]
  ring
