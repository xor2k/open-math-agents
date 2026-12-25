import OMAStatements.S_mo_259468

open OMA.S_mo_259468 Matrix

theorem repr_std (M : gl2) (i j : Fin 2) : (Matrix.stdBasis ℂ (Fin 2) (Fin 2)).repr M (i, j) = M i j := by
  simp [Matrix.stdBasis]

theorem killing_formula (X Y : gl2) :
    killingForm ℂ gl2 X Y = 4 * (X * Y).trace - 2 * (X.trace * Y.trace) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin 2) (Fin 2))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, repr_std, Fintype.sum_prod_type,
    Fin.sum_univ_two, LinearMap.comp_apply, LieAlgebra.ad_apply, Ring.lie_def,
    Matrix.stdBasis_eq_single, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
  simp
  ring

theorem single_eq_smul (i j : Fin 2) (c : ℂ) : single i j c = c • single i j (1 : ℂ) := by
  rw [smul_single, smul_eq_mul, mul_one]

theorem classify (B : LinearMap.BilinForm ℂ gl2)
    (hinv : ∀ x y z : gl2, B (x * y - y * x) z = B x (y * z - z * y))
    (hsym : ∀ x y : gl2, B x y = B y x) :
    ∃ a b : ℂ, ∀ X Y : gl2, B X Y = a * (X * Y).trace + b * (X.trace * Y.trace) := by
  set E : Fin 2 → Fin 2 → gl2 := fun i j => single i j (1 : ℂ) with hE
  have m : ∀ i j k l : Fin 2, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    split_ifs with h
    · subst h; simp [hE, single_mul_single_same]
    · simp [hE, h]
  have inv : ∀ i j k l p q : Fin 2,
      B (E i j * E k l - E k l * E i j) (E p q) = B (E i j) (E k l * E p q - E p q * E k l) :=
    fun i j k l p q => hinv _ _ _
  simp only [m] at inv
  -- the ten vanishing values and the two relations
  have z1 := inv 0 0 0 1 0 1
  have z2 := inv 0 0 1 0 1 0
  have z3 := inv 0 0 0 1 0 0
  have z4 := inv 0 0 1 0 0 0
  have z5 := inv 1 1 0 1 1 1
  have z6 := inv 1 1 1 0 1 1
  have r1 := inv 0 1 1 0 0 0
  have r2 := inv 0 1 1 0 1 1
  simp only [Fin.isValue, if_true, if_false, zero_ne_one, one_ne_zero, sub_zero, zero_sub,
    map_sub, map_neg, map_zero, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    sub_self] at z1 z2 z3 z4 z5 z6 r1 r2
  have s := fun i j k l => hsym (E i j) (E k l)
  have h0101 : B (E 0 1) (E 0 1) = 0 := by linear_combination z1
  have h1010 : B (E 1 0) (E 1 0) = 0 := by linear_combination -z2
  have h0001 : B (E 0 0) (E 0 1) = 0 := by linear_combination (1 / 2 : ℂ) * z3 - (1 / 2 : ℂ) * s 0 1 0 0
  have h0010 : B (E 0 0) (E 1 0) = 0 := by linear_combination (-1 / 2 : ℂ) * z4 - (1 / 2 : ℂ) * s 1 0 0 0
  have h1101 : B (E 1 1) (E 0 1) = 0 := by linear_combination (-1 / 2 : ℂ) * z5 - (1 / 2 : ℂ) * s 0 1 1 1
  have h1110 : B (E 1 1) (E 1 0) = 0 := by linear_combination (1 / 2 : ℂ) * z6 - (1 / 2 : ℂ) * s 1 0 1 1
  have h0100 : B (E 0 1) (E 0 0) = 0 := (s 0 1 0 0).trans h0001
  have h1000 : B (E 1 0) (E 0 0) = 0 := (s 1 0 0 0).trans h0010
  have h0111 : B (E 0 1) (E 1 1) = 0 := (s 0 1 1 1).trans h1101
  have h1011 : B (E 1 0) (E 1 1) = 0 := (s 1 0 1 1).trans h1110
  have h1001 : B (E 1 0) (E 0 1) = B (E 0 1) (E 1 0) := s 1 0 0 1
  have h1100 : B (E 1 1) (E 0 0) = B (E 0 0) (E 0 0) - B (E 0 1) (E 1 0) := by
    linear_combination -r1
  have h0011 : B (E 0 0) (E 1 1) = B (E 0 0) (E 0 0) - B (E 0 1) (E 1 0) := (s 0 0 1 1).trans h1100
  have h1111 : B (E 1 1) (E 1 1) = B (E 0 0) (E 0 0) := by linear_combination h0011 - r2
  refine ⟨B (E 0 1) (E 1 0), B (E 0 0) (E 0 0) - B (E 0 1) (E 1 0), ?_⟩
  intro X Y
  conv_lhs => rw [matrix_eq_sum_single X, matrix_eq_sum_single Y]
  have hB : ∀ (i j k l : Fin 2) (c d : ℂ), B (single i j c) (single k l d) = c * d * B (E i j) (E k l) := by
    intro i j k l c d
    rw [single_eq_smul i j c, single_eq_smul k l d]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hE]
    ring
  simp only [map_sum, LinearMap.sum_apply]
  simp only [hB]
  simp only [Fin.sum_univ_two]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h0101, h1010, h0001, h0010, h1101, h1110, h0100, h1000, h0111, h1011, h1001, h1100,
    h0011, h1111]
  ring

theorem invariant_family (a b : ℂ) (x y z : gl2) :
    a * ((x * y - y * x) * z).trace + b * ((x * y - y * x).trace * z.trace) =
      a * (x * (y * z - z * y)).trace + b * (x.trace * (y * z - z * y).trace) := by
  have h1 : (x * y - y * x).trace = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have h2 : (y * z - z * y).trace = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have h3 : ((x * y - y * x) * z).trace = (x * (y * z - z * y)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm y (x * z), Matrix.mul_assoc]
  rw [h1, h2, h3]
  ring

theorem centre_criterion (a b : ℂ) :
    (∀ Y : gl2, a * ((1 : gl2) * Y).trace + b * ((1 : gl2).trace * Y.trace) = 0) ↔ a + 2 * b = 0 := by
  have t1 : (1 : gl2).trace = 2 := by simp [Matrix.trace]
  constructor
  · intro h
    have := h 1
    rw [Matrix.one_mul, t1] at this
    have h2 : (2 : ℂ) * (a + 2 * b) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · intro h Y
    rw [Matrix.one_mul, t1]
    linear_combination Y.trace * h

theorem OMA.solution : type_of% @OMA.S_mo_259468.main := by
  refine ⟨killing_formula, classify, invariant_family, centre_criterion, ?_, ?_⟩
  · intro Y
    rw [killing_formula, Matrix.one_mul]
    have t1 : (1 : gl2).trace = 2 := by simp [Matrix.trace]
    rw [t1]; ring
  · intro X Y hX hY
    rw [killing_formula, hX, hY]; ring
