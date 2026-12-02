import OMAStatements.S_mo_96347

open OMA.S_mo_96347

private theorem sum_scale (a : ℝ) (xs : List ℝ) :
    (xs.map (a * ·)).sum = a * xs.sum := by
  simpa only [id, List.map_id_fun] using List.sum_map_mul_left xs id a

private theorem entropy_append (xs ys : List ℝ) :
    entropy (xs ++ ys) = entropy xs + entropy ys := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]

private theorem entropy_scale (a : ℝ) (xs : List ℝ) :
    entropy (xs.map (a * ·)) = a * entropy xs + xs.sum * Real.negMulLog a := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih =>
      change Real.negMulLog (a * x) + entropy (xs.map (a * ·)) =
        a * (Real.negMulLog x + entropy xs) + (x + xs.sum) * Real.negMulLog a
      rw [Real.negMulLog_mul, ih]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p _ _ n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
      rcases ih with ⟨hmass, hentropy⟩
      constructor
      · simp only [weights, List.sum_append, sum_scale, hmass]
        ring
      · simp only [weights, entropy_append, entropy_scale, hmass, hentropy,
          Nat.cast_succ, Real.negMulLog_def]
        ring
