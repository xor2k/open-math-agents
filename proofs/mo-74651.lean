import OMAStatements.S_mo_74651

/- Francesco Polizzi's observation on MathOverflow 74651 identifies the degree of the
canonical class with twice the negative of the sheaf Euler characteristic. The two
Serre-dual Riemann–Roch equations give this degree by cancellation. -/
theorem OMA.solution : type_of% @OMA.S_mo_74651.main := by
  intro P _ deg h g A N K adj rr
  have hA := rr A
  have hN := rr N
  have subA : K - A = N := by simp [adj]
  have subN : K - N = A := by simp [adj]
  rw [subA] at hA
  rw [subN] at hN
  have degree_formula : deg A + deg N + 2 * (1 - (g : ℤ)) = 0 := by
    omega
  refine ⟨degree_formula, ?_⟩
  constructor <;> intro hg <;> omega
