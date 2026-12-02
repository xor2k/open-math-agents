import OMAStatements.S_mo_488028

open OMA.S_mo_488028 Polynomial

namespace OMA

private noncomputable def cubicCoeffs (a b c x y z : ℂ) : Fin 4 → ℂ :=
  ![-(x * y * z), a * y * z + x * b * z + x * y * c,
    -(a * b * z + a * y * c + x * b * c), a * b * c]

private lemma coeff_cubic (a b c x y z : ℂ) (k : Fin 4) :
    ((C a * X - C x) * (C b * X - C y) * (C c * X - C z)).coeff k =
      cubicCoeffs a b c x y z k := by
  have h : (C a * X - C x) * (C b * X - C y) * (C c * X - C z) =
      C (-(x * y * z)) + C (a * y * z + x * b * z + x * y * c) * X +
      C (-(a * b * z + a * y * c + x * b * c)) * X ^ 2 + C (a * b * c) * X ^ 3 := by
    simp only [map_add, map_mul, map_neg]
    ring
  rw [h]
  fin_cases k <;> simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] <;>
    norm_num [cubicCoeffs]

private noncomputable def cubicMatrix (u v : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k j =>
    let a : Fin 4 := ![1, 0, 0, 0] j
    let b : Fin 4 := ![2, 2, 1, 1] j
    let c : Fin 4 := ![3, 3, 3, 2] j
    cubicCoeffs (u j a) (u j b) (u j c) (v j a) (v j b) (v j c) k

private lemma A_eq (u v : Fin 4 → Fin 4 → ℂ) : A u v = cubicMatrix u v := by
  ext k j
  fin_cases j <;>
    simp [A, pp, cubicMatrix, Fin.prod_univ_four, lin, coeff_cubic]

private lemma At_eq (u v : Fin 4 → Fin 4 → ℂ) :
    At u v = cubicMatrix (fun i j => u j i) (fun i j => v j i) :=
  A_eq _ _

private noncomputable def minor3 (M : Matrix (Fin 4) (Fin 4) ℂ) (a b c : Fin 4) : ℂ :=
  M 1 a * (M 2 b * M 3 c - M 2 c * M 3 b) -
  M 1 b * (M 2 a * M 3 c - M 2 c * M 3 a) +
  M 1 c * (M 2 a * M 3 b - M 2 b * M 3 a)

-- adapted from `matM3_eval_det` in proofs/oeis-a355326.lean
private lemma det_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = M 0 0 * minor3 M 1 2 3 - M 0 1 * minor3 M 0 2 3 +
      M 0 2 * minor3 M 0 1 3 - M 0 3 * minor3 M 0 1 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, minor3]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.le_def,
    show Fin.succ (2 : Fin 3) = 3 from rfl, show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  ring

private abbrev Coord := Fin 4 → Fin 4 → ℂ

private noncomputable def edgeProduct (f : Coord) : ℂ :=
  f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3

private lemma beta_eq (u v : Coord) :
    beta u v = edgeProduct (fun i j => dt u v i j j i) := by
  simp only [beta, edgeProduct, Fin.prod_univ_four, Fin.lt_def]
  norm_num [mul_assoc]

private lemma dt_swap (u v : Coord) (i j k l : Fin 4) :
    dt u v k l i j = -dt u v i j k l := by
  unfold dt
  ring

private lemma betat_eq (u v : Coord) : betat u v = beta u v := by
  change beta (fun i j => u j i) (fun i j => v j i) = beta u v
  rw [beta_eq, beta_eq]
  change edgeProduct (fun i j => dt u v j i i j) = _
  simp only [edgeProduct, dt_swap u v 0 1 1 0, dt_swap u v 0 2 2 0,
    dt_swap u v 0 3 3 0, dt_swap u v 1 2 2 1, dt_swap u v 1 3 3 1, dt_swap u v 2 3 3 2]
  ring

private noncomputable def crossSum (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) : ℂ :=
  F 1 0 0 2 * F 2 1 1 3 * F 0 3 3 2 +
  F 1 0 0 2 * F 1 2 2 3 * F 0 3 3 1 +
  F 1 0 0 3 * F 2 1 1 3 * F 0 2 2 3 +
  F 1 0 0 3 * F 0 2 2 1 * F 1 3 3 2 +
  F 2 0 0 3 * F 0 1 1 2 * F 1 3 3 2 +
  F 2 0 0 3 * F 0 1 1 3 * F 1 2 2 3 +
  F 0 1 1 2 * F 0 2 2 3 * F 0 3 3 1 +
  F 0 1 1 3 * F 0 2 2 1 * F 0 3 3 2 -
  F 0 1 2 3 * F 1 2 0 3 * F 2 0 1 3 -
  F 0 1 3 2 * F 1 2 3 0 * F 2 0 3 1

private noncomputable def bracketPair (u v : Coord) (i j k l : Fin 4) : ℂ :=
  dt u v i j k l * dt u v j i l k

private noncomputable def clearedSum (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) : ℂ :=
  -(F 1 0 0 2 * F 2 1 1 3 * F 0 3 3 2) +
  F 1 0 0 2 * F 1 2 2 3 * F 0 3 3 1 +
  F 1 0 0 3 * F 2 1 1 3 * F 0 2 2 3 -
  F 1 0 0 3 * F 0 2 2 1 * F 1 3 3 2 +
  F 2 0 0 3 * F 0 1 1 2 * F 1 3 3 2 -
  F 2 0 0 3 * F 0 1 1 3 * F 1 2 2 3 -
  F 0 1 1 2 * F 0 2 2 3 * F 0 3 3 1 +
  F 0 1 1 3 * F 0 2 2 1 * F 0 3 3 2 +
  F 0 1 2 3 * F 1 2 0 3 * F 2 0 1 3 -
  F 0 1 3 2 * F 1 2 3 0 * F 2 0 3 1

private lemma crossSum_eq (u v : Coord) :
    crossSum (Cr u v) = clearedSum (bracketPair u v) / beta u v := by
  simp only [crossSum, Cr, div_mul_div_comm, clearedSum, bracketPair, beta_eq, edgeProduct,
    dt_swap u v 0 1 1 0, dt_swap u v 0 2 2 0, dt_swap u v 0 3 3 0,
    dt_swap u v 1 2 2 1, dt_swap u v 1 3 3 1, dt_swap u v 2 3 3 2]
  simp only [mul_neg, neg_mul, neg_neg, div_neg, ← neg_div]
  simp only [mul_assoc, mul_left_comm, mul_comm, ← add_div, ← sub_div]
  congr 1
  ring

-- The two opposite forms are placed on the coordinate axes.
set_option maxHeartbeats 2000000 in
private lemma cleared_on_axes (u v : Coord) (hu : u 1 0 = 0) (hv : v 0 1 = 0) :
    (A u v).det + (At u v).det = clearedSum (bracketPair u v) := by
  rw [A_eq, At_eq, det_four, det_four]
  simp [minor3, cubicMatrix, cubicCoeffs, Matrix.of_apply, clearedSum, bracketPair, dt, hu, hv]
  ring

private noncomputable def mix (a b : ℂ) (u v : Coord) : Coord :=
  fun i j => a * u i j + b * v i j

/-- The degree-three substitution sends `t^k` to `(a t - c)^k (d - b t)^(3 - k)`. -/
private noncomputable def cubicAction (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k j => ![
    cubicCoeffs (-b) (-b) (-b) (-d) (-d) (-d) k,
    cubicCoeffs a (-b) (-b) c (-d) (-d) k,
    cubicCoeffs a a (-b) c c (-d) k,
    cubicCoeffs a a a c c c k] j

private lemma cubicCoeffs_change (a b c d p q r x y z : ℂ) (k : Fin 4) :
    cubicCoeffs (a * p + b * x) (a * q + b * y) (a * r + b * z)
        (c * p + d * x) (c * q + d * y) (c * r + d * z) k =
      ∑ l : Fin 4, cubicAction a b c d k l * cubicCoeffs p q r x y z l := by
  fin_cases k <;> simp [Fin.sum_univ_four, cubicAction, cubicCoeffs] <;> ring

private lemma det_cubicAction (a b c d : ℂ) :
    (cubicAction a b c d).det = (a * d - b * c) ^ 6 := by
  rw [det_four]
  simp [minor3, cubicAction, cubicCoeffs]
  ring

private lemma A_change (a b c d : ℂ) (u v : Coord) :
    A (mix a b u v) (mix c d u v) = cubicAction a b c d * A u v := by
  rw [A_eq, A_eq]
  ext k j
  simp only [cubicMatrix, Matrix.of_apply, Matrix.mul_apply, mix]
  exact cubicCoeffs_change a b c d _ _ _ _ _ _ k

private lemma At_change (a b c d : ℂ) (u v : Coord) :
    At (mix a b u v) (mix c d u v) = cubicAction a b c d * At u v :=
  A_change a b c d (fun i j => u j i) (fun i j => v j i)

/-- The Plücker relation with the two opposite forms as the pivot pair. -/
private lemma plucker_pivot (u v : Coord) (i j k l : Fin 4) :
    dt u v i j 1 0 * (-dt u v k l 0 1) -
      dt u v k l 1 0 * (-dt u v i j 0 1) =
        dt u v 0 1 1 0 * dt u v i j k l := by
  unfold dt
  ring

-- Express the forms in coordinates given by brackets with the pivot pair.
private lemma cleared_identity (u v : Coord) (hp : dt u v 0 1 1 0 ≠ 0) :
    (A u v).det + (At u v).det = clearedSum (bracketPair u v) := by
  let p := dt u v 0 1 1 0
  let a := -v 1 0
  let b := u 1 0
  let c := -v 0 1
  let d := u 0 1
  let U := mix a b u v
  let V := mix c d u v
  have hU (i j : Fin 4) : U i j = dt u v i j 1 0 := by
    simp only [U, mix, a, b, dt]
    ring
  have hV (i j : Fin 4) : V i j = dt u v i j 0 1 := by
    simp only [V, mix, c, d, dt]
    ring
  have hUa : U 1 0 = 0 := by rw [hU]; simp [dt]
  have hVa : V 0 1 = 0 := by rw [hV]; simp [dt]
  have hdet : a * d - b * c = p := by
    simp only [a, b, c, d, p, dt]
    ring
  have hbracket (i j k l : Fin 4) : dt U V i j k l = p * dt u v i j k l := by
    change U i j * (-V k l) - U k l * (-V i j) = _
    rw [hU, hU, hV, hV]
    exact plucker_pivot u v i j k l
  have hpair (i j k l : Fin 4) :
      bracketPair U V i j k l = p ^ 2 * bracketPair u v i j k l := by
    simp only [bracketPair, hbracket]
    ring
  have hsum : clearedSum (bracketPair U V) = p ^ 6 * clearedSum (bracketPair u v) := by
    simp only [clearedSum, hpair]
    ring
  have hout : A U V = cubicAction a b c d * A u v := A_change a b c d u v
  have hin : At U V = cubicAction a b c d * At u v := At_change a b c d u v
  have heq := cleared_on_axes U V hUa hVa
  rw [hout, hin, Matrix.det_mul, Matrix.det_mul, det_cubicAction, hdet, ← mul_add, hsum] at heq
  exact mul_left_cancel₀ (pow_ne_zero 6 hp) heq

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_488028.main := by
  intro u v h
  change D u v + Dt u v = crossSum (Cr u v)
  rw [D, Dt, betat_eq, ← add_div, crossSum_eq, cleared_identity u v (h 0 1 (by decide))]
