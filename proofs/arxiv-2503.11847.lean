import OMAStatements.S_arxiv_2503_11847

open OMA.S_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t htStart
  have ht : 0 < t := (mul_pos (by norm_num) Real.pi_pos).trans_le htStart
  have hArg : 0 < t / (2 * Real.pi) := by positivity
  let r := rearRadius t
  have hr : 0 < r := Real.sqrt_pos.2 hArg
  have hrSq : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt hArg.le
  let a := r / (2 * t)
  have ha : 0 < a := by dsimp [a]; positivity
  have hrEq : r = a * (2 * t) := (div_mul_cancel₀ _ (by positivity)).symm
  have hRadiusDeriv : HasDerivAt rearRadius a t := by
    have h := ((hasDerivAt_id' t).div_const (2 * Real.pi)).sqrt hArg.ne'
    have hCoeff : (1 / (2 * Real.pi)) / (2 * r) = a := by
      dsimp [a]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      rw [show r * (2 * r) = 2 * r ^ 2 by ring, hrSq]
      ring
    rw [← hCoeff]
    exact h
  have hx : deriv rearX t = a * Real.cos t - r * Real.sin t := by
    rw [sub_eq_add_neg, ← mul_neg]
    exact (hRadiusDeriv.mul (Real.hasDerivAt_cos t)).deriv
  have hy : deriv rearY t = a * Real.sin t + r * Real.cos t :=
    (hRadiusDeriv.mul (Real.hasDerivAt_sin t)).deriv

  have hTrig := Real.sin_sq_add_cos_sq t
  have hRearSq : rearX t ^ 2 + rearY t ^ 2 = r ^ 2 := by
    change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2
    linear_combination r ^ 2 * hTrig
  have hDerivSq : deriv rearX t ^ 2 + deriv rearY t ^ 2 = a ^ 2 + r ^ 2 := by
    rw [hx, hy]
    linear_combination (a ^ 2 + r ^ 2) * hTrig
  have hDot : rearX t * deriv rearX t + rearY t * deriv rearY t = r * a := by
    rw [hx, hy]
    change r * Real.cos t * (a * Real.cos t - r * Real.sin t) +
      r * Real.sin t * (a * Real.sin t + r * Real.cos t) = r * a
    linear_combination (r * a) * hTrig

  let speed := Real.sqrt (deriv rearX t ^ 2 + deriv rearY t ^ 2)
  let q := Real.sqrt (1 + 4 * t ^ 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hSpeed : speed = a * q := by
    change Real.sqrt (deriv rearX t ^ 2 + deriv rearY t ^ 2) = a * q
    rw [hDerivSq, hrEq, show a ^ 2 + (a * (2 * t)) ^ 2 =
      a ^ 2 * (1 + 4 * t ^ 2) by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hSpeedPos : 0 < speed := hSpeed ▸ mul_pos ha hq
  have hSpeedSq : speed ^ 2 = deriv rearX t ^ 2 + deriv rearY t ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hUnit : (deriv rearX t / speed) ^ 2 + (deriv rearY t / speed) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hSpeedSq, div_self (pow_ne_zero _ hSpeedPos.ne')]
  have hDoubleRadius : 2 * r = Real.sqrt (2 * t / Real.pi) := by
    rw [show 2 * t / Real.pi = (2 : ℝ) ^ 2 * (t / (2 * Real.pi)) by ring,
      Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rfl
  have hCross : 2 * (r * a) / speed = Real.sqrt (2 * t / Real.pi) / q := by
    rw [← hDoubleRadius, hSpeed]
    field_simp [ha.ne', hq.ne']

  change Real.sqrt ((rearX t + deriv rearX t / speed) ^ 2 +
    (rearY t + deriv rearY t / speed) ^ 2) = _
  apply congrArg Real.sqrt
  calc
    _ = (rearX t ^ 2 + rearY t ^ 2) +
        ((deriv rearX t / speed) ^ 2 + (deriv rearY t / speed) ^ 2) +
        2 * (rearX t * deriv rearX t + rearY t * deriv rearY t) / speed := by ring
    _ = _ := by
      rw [hRearSq, hUnit, hDot, hrSq, hCross, add_comm (t / (2 * Real.pi)) 1]
