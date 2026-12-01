import OMAStatements.S_mo_282872

open OMA.S_mo_282872

private lemma projection_gram {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ)
    (hs : P.transpose = P) (hp : P * P = P) (i j : ι) :
    ∑ k, P i k * P j k = P i j := by
  change (P * P.transpose) i j = P i j
  rw [hs, hp]

private lemma projection_diagonal_nonneg {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ)
    (hs : P.transpose = P) (hp : P * P = P) (i : ι) : 0 ≤ P i i := by
  rw [← projection_gram P hs hp i i]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (P i k)

private lemma projection_sq_le {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ)
    (hs : P.transpose = P) (hp : P * P = P) (i j : ι) :
    (P i j) ^ 2 ≤ P i i * P j j := by
  simpa only [pow_two, projection_gram P hs hp] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (P i) (P j)

private lemma projection_bounds {ι : Type} [Fintype ι] (P : Matrix ι ι ℝ)
    (hs : P.transpose = P) (hp : P * P = P) : ProjectionBounds P := by
  classical
  let R : Matrix ι ι ℝ := 1 - P
  have hrs : R.transpose = R := by simp [R, hs]
  have hrp : R * R = R := by simp [R, sub_mul, mul_sub, hp]
  have hnonneg (i : ι) : 0 ≤ P i i := projection_diagonal_nonneg P hs hp i
  have hcomp (i : ι) : 0 ≤ 1 - P i i := by
    simpa [R] using projection_diagonal_nonneg R hrs hrp i
  refine ⟨hs, hp, fun i => ⟨hnonneg i, sub_nonneg.mp (hcomp i)⟩, ?_⟩
  intro i j hij
  have hsq := projection_sq_le P hs hp i j
  have hsq' : (P i j) ^ 2 ≤ (1 - P i i) * (1 - P j j) := by
    simpa [R, Matrix.one_apply_ne hij] using projection_sq_le R hrs hrp i j
  refine ⟨le_min hsq hsq', ?_⟩
  have h₁ := two_mul_le_add_of_sq_le_mul (hnonneg i) (hnonneg j)
    (show |P i j| ^ 2 ≤ P i i * P j j by simpa only [sq_abs] using hsq)
  have h₂ := two_mul_le_add_of_sq_le_mul (hcomp i) (hcomp j)
    (show |P i j| ^ 2 ≤ (1 - P i i) * (1 - P j j) by simpa only [sq_abs] using hsq')
  linarith only [h₁, h₂]

private lemma restricted_gram_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.transpose * A = 1) (Q : Finset ι) :
    ProjectionBounds (fun i j => ∑ k ∈ Q, A i k * A j k) := by
  classical
  let d : ι → ℝ := fun k => if k ∈ Q then 1 else 0
  let D := Matrix.diagonal d
  have hd : D * D = D := by
    change Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases hk : k ∈ Q <;> simp [d, hk]
  have hentries : (fun i j => ∑ k ∈ Q, A i k * A j k) = A * D * A.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, d, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul]
    rw [← Finset.sum_filter]
    simp
  rw [hentries]
  apply projection_bounds
  · simp [D, mul_assoc]
  · calc
      (A * D * A.transpose) * (A * D * A.transpose) =
          A * (D * (A.transpose * A) * D) * A.transpose := by simp only [mul_assoc]
      _ = A * D * A.transpose := by rw [hA, mul_one, hd]

theorem OMA.solution : type_of% @OMA.S_mo_282872.main := by
  classical
  intro n χ z hz hcol hrow Q
  let s : Nat.Partition n → ℝ := fun c => Real.sqrt (z c)
  have hss (c) : s c * s c = z c := Real.mul_self_sqrt (hz c).le
  let A : Matrix (Nat.Partition n) (Nat.Partition n) ℝ := fun μ c => χ μ c / s c
  have hmul (μ ν c d) : A μ c * A ν d = χ μ c * χ ν d / (s c * s d) :=
    div_mul_div_comm _ _ _ _
  have hcolumns : A.transpose * A = 1 := by
    ext c d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hmul, ← Finset.sum_div, hcol,
      Matrix.one_apply]
    by_cases h : c = d
    · subst d
      simp [hss, (hz c).ne']
    · simp [h]
  have hrows : A * A.transpose = 1 := by
    ext μ ν
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hmul, hss, hrow, Matrix.one_apply]
  constructor
  · simpa only [hmul, hss] using restricted_gram_bounds A hcolumns Q
  · have h := restricted_gram_bounds A.transpose
      (by simpa only [Matrix.transpose_transpose] using hrows) Q
    simpa only [Matrix.transpose_apply, hmul, ← Finset.sum_div] using h
