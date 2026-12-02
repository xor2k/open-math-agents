import OMAStatements.S_mo_376909

private noncomputable def mass (n : ℕ) : ℝ :=
  Real.exp (-1) / (n.factorial : ℝ)

private lemma mass_sum : HasSum mass 1 := by
  apply (ProbabilityTheory.hasSum_one_poissonMeasure 1).congr_fun
  intro n
  simp [mass]

/-- adapted from `atom_shift` in Green87.green_87.variants.order.R2.H1.lean -/
private lemma mass_succ (n : ℕ) : ((n + 1 : ℕ) : ℝ) * mass (n + 1) = mass n := by
  simp only [mass, Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- Multiplication by the index shifts the Poisson sum.
adapted from `hasSum_atom_first` in Green87.green_87.variants.order.R2.H1.lean -/
private lemma mass_shift {f : ℕ → ℝ} {s : ℝ}
    (h : HasSum (fun n => f (n + 1) * mass n) s) :
    HasSum (fun n => f n * ((n : ℝ) * mass n)) s := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, mass_succ]
    using h

/-- The sum of an independent fair Bernoulli and rate-one Poisson variable
has full support and variance strictly below its mean. -/
theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have first : HasSum (fun n : ℕ => (n : ℝ) * mass n) 1 := by
    simpa only [one_mul] using
      mass_shift (f := fun _ => 1) (by simpa only [one_mul] using mass_sum)
  have weighted_first : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) * mass n)) 2 := by
    have tail : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * mass n) 2 := by
      convert (first.add mass_sum) using 1
      · ext n
        push_cast
        ring
      · norm_num
    exact mass_shift tail
  have second : HasSum (fun n : ℕ => (n : ℝ)^2 * mass n) 2 := by
    apply weighted_first.congr_fun
    intro n
    ring
  have square_shift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * mass n) 5 := by
    convert (second.add ((first.mul_left 2).add mass_sum)) using 1
    · ext n
      push_cast
      ring
    · norm_num
  let p (n : ℕ) := (1 / 2 : ℝ) * (mass n + (n : ℝ) * mass n)
  refine ⟨p, 3 / 2, 7 / 2, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro n
    dsimp [p, mass]
    positivity
  · have h := (mass_sum.add first).mul_left (1 / 2)
    rw [show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num] at h
    exact h
  · have h := (first.add weighted_first).mul_left (1 / 2)
    rw [show (1 / 2 : ℝ) * (1 + 2) = 3 / 2 by norm_num] at h
    apply h.congr_fun
    intro n
    dsimp [p]
    ring
  · have shifted := mass_shift (f := fun n => (n : ℝ)^2) square_shift
    have h := (second.add shifted).mul_left (1 / 2)
    rw [show (1 / 2 : ℝ) * (2 + 5) = 7 / 2 by norm_num] at h
    apply h.congr_fun
    intro n
    dsimp [p]
    ring
