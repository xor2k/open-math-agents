import OMAStatements.S_mo_307775

open OMA.S_mo_307775
open Real

theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (M / π))
  let a : ℝ := π * n
  have hn_pos : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have ha : 0 < a := mul_pos pi_pos hn_pos
  have hM : M < a := by
    simpa only [a, mul_comm π] using
      (div_lt_iff₀ pi_pos).mp ((le_max_right 0 (M / π)).trans_lt hn)
  let x : ℝ → ℝ := fun t => 1 / 2 + (1 / 2) * cos (2 * a * t)
  let y : ℝ → ℝ := fun t => 1 / 2 + (1 / 2) * sin (2 * a * t)
  have hperiod (t : ℝ) : 2 * a * (t + 1) = 2 * a * t + n * (2 * π) := by
    dsimp [a]
    ring
  have hangle (t : ℝ) : HasDerivAt (fun s : ℝ => 2 * a * s) (2 * a) t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 * a)
  have hx : deriv x = fun t => -a * sin (2 * a * t) := by
    funext t
    calc
      deriv x t = (1 / 2) * (-sin (2 * a * t) * (2 * a)) :=
        (((hangle t).cos.const_mul (1 / 2)).const_add (1 / 2)).deriv
      _ = _ := by ring
  have hy : deriv y = fun t => a * cos (2 * a * t) := by
    funext t
    calc
      deriv y t = (1 / 2) * (cos (2 * a * t) * (2 * a)) :=
        (((hangle t).sin.const_mul (1 / 2)).const_add (1 / 2)).deriv
      _ = _ := by ring
  have hspeed (t : ℝ) : speed x y t = a := by
    unfold speed
    rw [hx, hy]
    change √((-a * sin (2 * a * t)) ^ 2 + (a * cos (2 * a * t)) ^ 2) = a
    rw [show (-a * sin (2 * a * t)) ^ 2 + (a * cos (2 * a * t)) ^ 2 =
        a ^ 2 * (sin (2 * a * t) ^ 2 + cos (2 * a * t) ^ 2) by ring,
      sin_sq_add_cos_sq, mul_one, sqrt_sq ha.le]
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [x]
    fun_prop
  · intro k
    dsimp [y]
    fun_prop
  · intro t
    simp only [x, hperiod, cos_add_nat_mul_two_pi]
  · intro t
    simp only [y, hperiod, sin_add_nat_mul_two_pi]
  · intro t _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, (hspeed t).symm ▸ hM⟩
    · dsimp [x]
      linarith [neg_one_le_cos (2 * a * t)]
    · dsimp [x]
      linarith [cos_le_one (2 * a * t)]
    · dsimp [y]
      linarith [neg_one_le_sin (2 * a * t)]
    · dsimp [y]
      linarith [sin_le_one (2 * a * t)]
  · intro t
    have hxx : deriv (deriv x) t = -(2 * a ^ 2) * cos (2 * a * t) := by
      rw [hx]
      calc
        deriv (fun s => -a * sin (2 * a * s)) t = -a * (cos (2 * a * t) * (2 * a)) :=
          ((hangle t).sin.const_mul (-a)).deriv
        _ = _ := by ring
    have hyy : deriv (deriv y) t = -(2 * a ^ 2) * sin (2 * a * t) := by
      rw [hy]
      calc
        deriv (fun s => a * cos (2 * a * s)) t = a * (-sin (2 * a * t) * (2 * a)) :=
          ((hangle t).cos.const_mul a).deriv
        _ = _ := by ring
    have hdet : deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t =
        2 * a ^ 3 := by
      rw [hxx, hyy, hx, hy]
      calc
        _ = 2 * a ^ 3 * (sin (2 * a * t) ^ 2 + cos (2 * a * t) ^ 2) := by ring
        _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
    rw [curvature, hspeed t, hdet, abs_of_pos (by positivity : 0 < 2 * a ^ 3)]
    exact (div_eq_iff (pow_ne_zero _ ha.ne')).2 rfl
