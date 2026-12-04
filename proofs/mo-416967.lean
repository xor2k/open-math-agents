import OMAStatements.S_mo_416967

open OMA.S_mo_416967

private lemma phase_line {n : ℕ} (j : Fin n) (x ξ : Space n) (t : ℝ) :
    phase ξ (coordinateLine j x t) = phase ξ x + t * ξ j := by
  classical
  simp [phase, coordinateLine, add_mul, Finset.sum_add_distrib, ite_mul]

private lemma word_real {n : ℕ} (w : List (Fin n)) (ξ x : Space n) :
    wordDerivative w (fun y => Real.exp (phase ξ y)) x =
      (w.map ξ).prod * Real.exp (phase ξ x) := by
  induction w generalizing x with
  | nil => simp [wordDerivative]
  | cons j w ih =>
    simp only [wordDerivative, partialDerivative, ih, phase_line, List.map_cons, List.prod_cons]
    have h : HasDerivAt (fun t : ℝ => phase ξ x + t * ξ j) (ξ j) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ξ j)).const_add (phase ξ x))
    have hd := (h.exp.const_mul (w.map ξ).prod).deriv
    simp only [zero_mul, add_zero] at hd
    rw [hd]
    ring

private lemma word_complex {n : ℕ} (w : List (Fin n)) (ξ x : Space n) (q : ℂ) :
    wordDerivative w (fun y => Complex.exp (q * (phase ξ y : ℂ))) x =
      (w.map fun j => q * (ξ j : ℂ)).prod * Complex.exp (q * (phase ξ x : ℂ)) := by
  induction w generalizing x with
  | nil => simp [wordDerivative]
  | cons j w ih =>
    simp only [wordDerivative, partialDerivative, ih, phase_line, List.map_cons, List.prod_cons]
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      exact Complex.ofRealCLM.hasDerivAt
    have ha : HasDerivAt (fun t : ℝ => q * (↑(phase ξ x + t * ξ j) : ℂ)) (q * (ξ j : ℂ)) 0 := by
      push_cast
      simpa using ((h.mul_const (ξ j : ℂ)).const_add (phase ξ x : ℂ)).const_mul q
    have he := (Complex.hasDerivAt_exp (q * (↑(phase ξ x + 0 * ξ j) : ℂ))).scomp (0 : ℝ) ha
    have hd := (he.const_mul (w.map fun j => q * (ξ j : ℂ)).prod).deriv
    simp only [Function.comp_def, zero_mul, add_zero, smul_eq_mul] at hd
    rw [hd]
    ring

private lemma prod_scale {n : ℕ} (w : List (Fin n)) (q : ℂ) (z : Fin n → ℂ) :
    (w.map fun j => q * z j).prod = q ^ w.length * (w.map z).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_416967.main := by
  classical
  intro n s x ξ
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [differentialOperator, symbol, word_real, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    calc
      _ = Real.exp (-(phase ξ x) + phase ξ x) * (a w x * (w.map ξ).prod) := by
        rw [Real.exp_add]
        ring
      _ = _ := by simp
  · intro a q
    simp only [differentialOperator, symbol, word_complex, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    calc
      _ = Complex.exp (-(q * (phase ξ x : ℂ)) + q * (phase ξ x : ℂ)) *
          (a w x * (w.map fun j => q * (ξ j : ℂ)).prod) := by
        rw [Complex.exp_add]
        ring
      _ = _ := by simp
  · intro a m
    simp only [symbol, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [prod_scale, (Finset.mem_filter.mp hw).2]
    ring
