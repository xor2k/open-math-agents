import OMAStatements.S_mo_285531

open OMA.S_mo_285531

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  dsimp only
  have hfirst (s : ℝ) :
      deriv (fun x : ℝ => s * x ^ 2) = fun x => (2 * s) * x := by
    funext x
    calc
      deriv (fun y : ℝ => s * y ^ 2) x =
          s * ((2 : ℝ) * x ^ (2 - 1 : ℕ)) :=
        ((hasDerivAt_pow 2 x).const_mul s).deriv
      _ = (2 * s) * x := by norm_num <;> ring
  have hsecond (s : ℝ) :
      deriv (deriv (fun x : ℝ => s * x ^ 2)) 0 = 2 * s := by
    rw [hfirst s]
    exact (hasDerivAt_const_mul (x := (0 : ℝ)) (2 * s)).deriv
  have hintegrand :
      (fun s : ℝ => deriv (deriv (fun x : ℝ => s * x ^ 2)) 0) =
        (fun s : ℝ => 2 * s) :=
    funext hsecond
  have hmul :
      (∫ s in (0 : ℝ)..1, (2 : ℝ) * s) =
        2 * (∫ s in (0 : ℝ)..1, s) := by
    exact intervalIntegral.integral_const_mul 2 (fun s : ℝ => s)
  have hhistory : (∫ s in (0 : ℝ)..1, (2 : ℝ) * s) = 1 := by
    rw [hmul, integral_id] <;> norm_num
  rw [hintegrand, hhistory, hsecond 1, integral_one] <;> norm_num
