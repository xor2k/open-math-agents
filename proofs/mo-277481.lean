import OMAStatements.S_mo_277481

open MvPolynomial OMA.S_mo_277481

/-- The field `(x², x*y)` is radial, and the entire `y`-axis consists of equilibria. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277481.main) := by
  intro h
  let P : MvPolynomial (Fin 2) ℝ := X 0 ^ 2
  let Q : MvPolynomial (Fin 2) ℝ := X 0 * X 1
  have hP (p : ℝ × ℝ) : ev P p = p.1 ^ 2 := by
    simp [P, ev]
  have hQ (p : ℝ × ℝ) : ev Q p = p.1 * p.2 := by
    simp [Q, ev]
  have hPdeg : P.totalDegree = 2 := totalDegree_X_pow 0 2
  have hQdeg : Q.totalDegree = 2 := by
    unfold Q
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
  have hCenter : IsCenter P Q := by
    apply (h P Q hPdeg hQdeg (by simp [hP]) (by simp [hQ])).mpr
    intro p hp
    exact (hp (by rw [hP, hQ]; ring)).elim
  obtain ⟨ε, hε, hDisc⟩ := hCenter
  have hp : (0, ε / 2) ≠ (0 : ℝ × ℝ) := by
    intro heq
    have hy : ε / 2 = 0 := congrArg Prod.snd heq
    linarith
  have hdist : (0 : ℝ) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by
    nlinarith [sq_pos_of_pos hε]
  have hRegular := (hDisc (0, ε / 2) hp hdist).1
  simp [hP, hQ] at hRegular
