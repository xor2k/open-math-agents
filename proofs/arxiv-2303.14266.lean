import OMAStatements.S_arxiv_2303_14266

open Polynomial

private theorem falling_mul_choose (x : ℤ) (a b : ℕ) :
    (descPochhammer ℤ a).smeval x * Ring.choose (x - a) b =
      (descPochhammer ℤ a).smeval (x - b) * Ring.choose x b := by
  have split (i j : ℕ) :
      (descPochhammer ℤ i).eval x * (descPochhammer ℤ j).eval (x - i) =
        (descPochhammer ℤ (i + j)).eval x := by
    simpa only [eval_mul, eval_comp, eval_sub, eval_X, eval_natCast] using
      congrArg (fun p : ℤ[X] => p.eval x) (descPochhammer_mul ℤ i j)
  rw [← nsmul_right_inj (Nat.factorial_ne_zero b)]
  simp only [← mul_smul_comm, ← Ring.descPochhammer_eq_factorial_smul_choose, ← eval_eq_smeval]
  rw [split a b, mul_comm, split b a, add_comm b a]

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266.main := by
  intro n N k r hn hN hk _
  have hk' : (n : ℤ) * r - 1 - ((k - 1 : ℕ) : ℤ) = (n : ℤ) * r - k := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hN' : (n : ℤ) * r - 1 - ((n * N - 1 : ℕ) : ℤ) = (n : ℤ) * (r - N) := by
    rw [Nat.cast_sub (Nat.mul_pos hn hN), Nat.cast_mul, Nat.cast_one]
    ring
  simpa only [hk', hN'] using falling_mul_choose ((n : ℤ) * r - 1) (k - 1) (n * N - 1)
