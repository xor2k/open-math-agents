import OMAStatements.S_mo_231138

/-!
Source: https://mathoverflow.net/questions/231138
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks whether mirror symmetry for flag manifolds extends to flag supermanifolds. Formalized: only the classical baseline for the simplest flag manifold, projective space P^n. Its mirror is the Landau-Ginzburg potential W = x_1 + ... + x_n + q / (x_1 ... x_n) on the torus; the critical point equations are x_i * (x_1 ... x_n) = q. Theorem: at every critical point all coordinates coincide, their common value x satisfies x^(n+1) = q (the quantum cohomology relation of P^n), and the critical value is W = (n+1) x (the eigenvalue of quantum multiplication by c_1). The super case is not formalized and remains open here.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231138.main := by
  intro n q x hq hcrit
  have heq : ∀ i j, x i = x j := by
    intro i j
    have hP : (∏ j, x j) ≠ 0 := by
      intro h0
      have := hcrit i
      rw [h0, mul_zero] at this
      exact hq this.symm
    exact mul_right_cancel₀ hP ((hcrit i).trans (hcrit j).symm)
  have hprod : ∀ i, (∏ j, x j) = x i ^ n := by
    intro i
    rw [Finset.prod_congr rfl (fun j _ => heq j i)]
    simp
  refine ⟨heq, ?_, ?_⟩
  · intro i
    have := hcrit i
    rw [hprod i] at this
    rw [pow_succ']
    exact this
  · intro i
    have hP : (∏ j, x j) ≠ 0 := by
      intro h0
      have := hcrit i
      rw [h0, mul_zero] at this
      exact hq this.symm
    have h1 : q / ∏ j, x j = x i := by
      rw [div_eq_iff hP]
      exact (hcrit i).symm
    rw [h1, Finset.sum_congr rfl (fun j _ => heq j i)]
    simp
    ring
