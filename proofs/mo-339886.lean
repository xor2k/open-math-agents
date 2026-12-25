import OMAStatements.S_mo_339886

/-!
# Simply connected implies orientable, and the E8 form is even, unimodular, positive definite

Source: https://mathoverflow.net/questions/339886

The covering statement is the unique lifting theorem applied to the identity map. The E8
form is handled by explicit certificates: an integer inverse, a factorization of four times
the form as a matrix times its transpose (twice the simple roots), and a decomposition of the
quadratic form into a sum of squares with positive coefficients.
-/

open OMA.S_mo_339886

/-- The inverse of the E8 form over the integers. -/
private def E8inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
     5, 8, 10, 15, 12, 9, 6, 3;
     7, 10, 14, 20, 16, 12, 8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
     8, 12, 16, 24, 20, 15, 10, 5;
     6, 9, 12, 18, 15, 12, 8, 4;
     4, 6, 8, 12, 10, 8, 6, 3;
     2, 3, 4, 6, 5, 4, 3, 2]

/-- Twice the simple roots of E8, as rows. -/
private def E8roots : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, -1, -1, -1, -1, -1, 1;
     2, 2, 0, 0, 0, 0, 0, 0;
     -2, 2, 0, 0, 0, 0, 0, 0;
     0, -2, 2, 0, 0, 0, 0, 0;
     0, 0, -2, 2, 0, 0, 0, 0;
     0, 0, 0, -2, 2, 0, 0, 0;
     0, 0, 0, 0, -2, 2, 0, 0;
     0, 0, 0, 0, 0, -2, 2, 0]

private theorem e8_symm : E8.transpose = E8 := by decide

private theorem e8_mul_inv : E8 * E8inv = 1 := by decide

private theorem e8_gram : (4 : ℤ) • E8 = E8roots * E8roots.transpose := by decide

private theorem e8_det : E8.det = 1 := by
  have h1 : E8.det * E8inv.det = 1 := by
    rw [← Matrix.det_mul, e8_mul_inv, Matrix.det_one]
  have h2 : (4 : ℤ) ^ 8 * E8.det = E8roots.det * E8roots.det := by
    have h := congrArg Matrix.det e8_gram
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin] at h
    exact h
  have h3 : (0 : ℤ) < (4 : ℤ) ^ 8 := by norm_num
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · exact h
  · exfalso
    rw [h] at h2
    have h4 := mul_self_nonneg E8roots.det
    linarith

private theorem e8_quad_int (x : Fin 8 → ℤ) :
    dotProduct x (E8.mulVec x) =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
        - (x 0 * x 2 + x 1 * x 3 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 6 * x 7))
      + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
        - (x 0 * x 2 + x 1 * x 3 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 6 * x 7)) := by
  simp [E8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

private theorem e8_quad_real (x : Fin 8 → ℝ) :
    dotProduct x ((E8.map (Int.cast : ℤ → ℝ)).mulVec x) =
      2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2)
        - 2 * (x 0 * x 2 + x 1 * x 3 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6
          + x 6 * x 7) := by
  simp [E8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

private theorem e8_sos (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) :
    2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2)
        - 2 * (x0 * x2 + x1 * x3 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x6 + x6 * x7) =
      2 * (x0 - x2 / 2) ^ 2 + 3 / 2 * (x2 - 2 / 3 * x3) ^ 2 + 2 * (x1 - x3 / 2) ^ 2
        + 2 * (x7 - x6 / 2) ^ 2 + 3 / 2 * (x6 - 2 / 3 * x5) ^ 2 + 4 / 3 * (x5 - 3 / 4 * x4) ^ 2
        + 5 / 4 * (x4 - 4 / 5 * x3) ^ 2 + 1 / 30 * x3 ^ 2 := by
  ring

private theorem e8_definite (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ)
    (h : 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2)
        - 2 * (x0 * x2 + x1 * x3 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x6 + x6 * x7) ≤ 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 := by
  have hs := e8_sos x0 x1 x2 x3 x4 x5 x6 x7
  have n0 := sq_nonneg (x0 - x2 / 2)
  have n2 := sq_nonneg (x2 - 2 / 3 * x3)
  have n1 := sq_nonneg (x1 - x3 / 2)
  have n7 := sq_nonneg (x7 - x6 / 2)
  have n6 := sq_nonneg (x6 - 2 / 3 * x5)
  have n5 := sq_nonneg (x5 - 3 / 4 * x4)
  have n4 := sq_nonneg (x4 - 4 / 5 * x3)
  have n3 := sq_nonneg x3
  have l0 : (x0 - x2 / 2) ^ 2 ≤ 0 := by linarith
  have l2 : (x2 - 2 / 3 * x3) ^ 2 ≤ 0 := by linarith
  have l1 : (x1 - x3 / 2) ^ 2 ≤ 0 := by linarith
  have l7 : (x7 - x6 / 2) ^ 2 ≤ 0 := by linarith
  have l6 : (x6 - 2 / 3 * x5) ^ 2 ≤ 0 := by linarith
  have l5 : (x5 - 3 / 4 * x4) ^ 2 ≤ 0 := by linarith
  have l4 : (x4 - 4 / 5 * x3) ^ 2 ≤ 0 := by linarith
  have l3 : x3 ^ 2 ≤ 0 := by linarith
  have z0 : x0 - x2 / 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l0 n0)
  have z2 : x2 - 2 / 3 * x3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l2 n2)
  have z1 : x1 - x3 / 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l1 n1)
  have z7 : x7 - x6 / 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l7 n7)
  have z6 : x6 - 2 / 3 * x5 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l6 n6)
  have z5 : x5 - 3 / 4 * x4 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l5 n5)
  have z4 : x4 - 4 / 5 * x3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l4 n4)
  have z3 : x3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm l3 n3)
  refine ⟨by linarith, by linarith, by linarith, z3, by linarith, by linarith, by linarith,
    by linarith⟩

private theorem covering_sections (X E : Type) [TopologicalSpace X] [TopologicalSpace E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (p : E → X) (cov : IsCoveringMap p) :
    (∀ e₀ : E, ∃! s : C(X, E), s (p e₀) = e₀ ∧ ∀ x, p (s x) = x) ∧
    (∀ s t : C(X, E), (∀ x, p (s x) = x) → (∀ x, p (t x) = x) →
      (∃ x, s x = t x) → s = t) := by
  constructor
  · intro e₀
    obtain ⟨F, ⟨hF1, hF2⟩, huniq⟩ :=
      cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e₀) e₀ rfl
    refine ⟨F, ⟨hF1, fun x => congrFun hF2 x⟩, ?_⟩
    intro G hG
    exact huniq G ⟨hG.1, funext hG.2⟩
  · intro s t hs ht hst
    obtain ⟨x, hx⟩ := hst
    exact (cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x (s x) (hs x)).unique
      ⟨rfl, funext hs⟩ ⟨hx.symm, funext ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_339886.main := by
  refine ⟨covering_sections, e8_symm, ?_, e8_det, ?_⟩
  · intro x
    exact ⟨_, e8_quad_int x⟩
  · intro x hx
    by_contra hneg
    rw [e8_quad_real x, not_lt] at hneg
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
      e8_definite (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) hneg
    apply hx
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
