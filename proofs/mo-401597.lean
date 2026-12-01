import OMAStatements.S_mo_401597

/-! Following Vladimir Lysikov's answer to MathOverflow 401597, the construction
adjoins a fixed fourth factor to a three-way tensor. The three matrix slices
violate Strassen's commutation equation. -/

namespace MO401597Proof

open OMA.S_mo_401597 Matrix
open scoped BigOperators

private abbrev Rows (mask : Fin 4 → Bool) := {i : Fin 4 // mask i = true} → Fin 3
private abbrev Cols (mask : Fin 4 → Bool) := {i : Fin 4 // mask i = false} → Fin 3

/-- When at most one of the first three indices lies on the row side, the
flattening factors through its three possible values. The fourth index supplies a scalar. -/
private lemma rank_of_sparse_rows (mask : Fin 4 → Bool) (i : Fin 4)
    (hi : ∀ j : Fin 4, j ≠ 3 → mask j = true → j = i) :
    (flatten exampleTensor mask).rank ≤ 3 := by
  let coord (r : Rows mask) : Fin 3 := if h : mask i = true then r ⟨i, h⟩ else 0
  let scale (r : Rows mask) : ℂ :=
    if h : mask 3 = true then (if r ⟨3, h⟩ = 0 then 1 else 0) else 1
  let representative (k : Fin 3) : Rows mask := fun j => if (j : Fin 4) = 3 then 0 else k
  let L : Matrix (Rows mask) (Fin 3) ℂ := .of fun r k => if coord r = k then scale r else 0
  let R : Matrix (Fin 3) (Cols mask) ℂ :=
    .of fun k c => flatten exampleTensor mask (representative k) c
  have factor : flatten exampleTensor mask = L * R := by
    ext r c
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    let x (r : Rows mask) (j : Fin 4) : Fin 3 :=
      if h : mask j = true then r ⟨j, h⟩ else c ⟨j, Bool.eq_false_of_not_eq_true h⟩
    change exampleTensor (x r) = scale r * exampleTensor (x (representative (coord r)))
    have hactive (j : Fin 4) (hj : j ≠ 3) :
        x r j = x (representative (coord r)) j := by
      by_cases h : mask j = true
      · have heq := hi j hj h
        subst j
        simp [x, h, representative, coord, hj]
      · simp [x, h]
    simp only [exampleTensor, hactive 0 (by decide), hactive 1 (by decide),
      hactive 2 (by decide)]
    by_cases h3 : mask 3 = true
    · have hleft : x r 3 = r ⟨3, h3⟩ := dif_pos h3
      have hright : x (representative (coord r)) 3 = 0 := by simp [x, h3, representative]
      rw [hleft, hright]
      by_cases hr : r ⟨3, h3⟩ = 0 <;> simp [scale, h3, hr]
    · have heq : x r 3 = x (representative (coord r)) 3 := by simp [x, h3]
      rw [heq]
      simp [scale, h3]
  rw [factor]
  exact (Matrix.rank_mul_le_left L R).trans
    (by simpa only [Fintype.card_fin] using L.rank_le_card_width)

/-- At least one side of the partition contains at most one of the first three indices. -/
private lemma sparse_side : ∀ mask : Fin 4 → Bool,
    ∃ (i : Fin 4) (b : Bool), ∀ j : Fin 4, j ≠ 3 → mask j = b → j = i := by
  decide

private theorem flatten_rank_bound (mask : Fin 4 → Bool) :
    (flatten exampleTensor mask).rank ≤ 3 := by
  obtain ⟨i, b, hi⟩ := sparse_side mask
  cases b with
  | true => exact rank_of_sparse_rows mask i hi
  | false =>
    let flipped (j : Fin 4) := !(mask j)
    let swapRow (c : Cols mask) : Rows flipped := fun j =>
      c ⟨j, by simpa [flipped] using j.property⟩
    let swapCol (r : Rows mask) : Cols flipped := fun j =>
      r ⟨j, by simpa [flipped] using j.property⟩
    have htranspose : flatten exampleTensor mask =
        ((flatten exampleTensor flipped).submatrix swapRow swapCol)ᵀ := by
      ext r c
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, flatten, Matrix.of_apply]
      congr 1
      funext j
      by_cases hj : mask j = true
      · simp [flipped, hj, swapCol]
      · have hfalse := Bool.eq_false_of_not_eq_true hj
        simp [flipped, hfalse, swapRow]
    rw [htranspose, Matrix.rank_transpose]
    exact (Matrix.rank_submatrix_le _ _ _).trans
      (rank_of_sparse_rows flipped i fun j hj h => hi j hj (by simpa [flipped] using h))

private abbrev SliceMatrix := Matrix (Fin 3) (Fin 3) ℂ

/-- Restriction to the zeroth coordinate in the fourth factor gives three matrix slices. -/
private def slice (A : Tensor4) (s : Fin 3) : SliceMatrix :=
  Matrix.of fun i j => A ![s, i, j, 0]

private def strassenProduct (s t : Fin 3) (A : Tensor4) : SliceMatrix :=
  slice A s * (slice A 0).adjugate * slice A t

private lemma adjugate_sandwich (P Q D E F : SliceMatrix) :
    (P * E * Q) * (P * D * Q).adjugate * (P * F * Q) =
      (P.det * Q.det) • (P * (E * D.adjugate * F) * Q) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  calc
    _ = P * E * (Q * Q.adjugate) * D.adjugate * (P.adjugate * P) * F * Q := by
      simp only [mul_assoc]
    _ = _ := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
      simp [smul_smul, mul_assoc, mul_comm P.det Q.det]

/-- The common diagonal factorization of the slices uses the weighted rank-one sum
identity from `Arxiv.0805.3777.cprank_le_of_square_slices`. -/
private theorem strassen_eq (u : Fin 3 → Fin 4 → Fin 3 → ℂ) :
    strassenProduct 1 2 (pureSum u) = strassenProduct 2 1 (pureSum u) := by
  let P : SliceMatrix := Matrix.of fun i k => u k 1 i
  let Q : SliceMatrix := Matrix.of fun k j => u k 2 j
  let d (s k : Fin 3) : ℂ := u k 0 s * u k 3 0
  have hslice (s : Fin 3) : slice (pureSum u) s = P * diagonal (d s) * Q := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [slice, pureSum, Matrix.of_apply, Matrix.mul_diagonal, P, Q, d, Fin.prod_univ_four]
    exact Finset.sum_congr rfl fun k _ => by
      change u k 0 s * u k 1 i * u k 2 j * u k 3 0 =
        u k 1 i * (u k 0 s * u k 3 0) * u k 2 j
      ring
  have hdiag : diagonal (d 1) * (diagonal (d 0)).adjugate * diagonal (d 2) =
      diagonal (d 2) * (diagonal (d 0)).adjugate * diagonal (d 1) := by
    simp only [Matrix.adjugate_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    ring
  simp only [strassenProduct, hslice, adjugate_sandwich, hdiag]

private lemma continuous_slice (s : Fin 3) : Continuous fun A => slice A s :=
  continuous_matrix fun i j => continuous_apply (![s, i, j, 0] : Fin 4 → Fin 3)

private lemma continuous_strassenProduct (s t : Fin 3) : Continuous (strassenProduct s t) :=
  ((continuous_slice s).matrix_mul (continuous_slice 0).matrix_adjugate).matrix_mul
    (continuous_slice t)

private lemma example_slice (s : Fin 3) : slice exampleTensor s = threeSlices s := by
  ext i j
  change (if (0 : Fin 3) = 0 then threeSlices s i j else 0) = threeSlices s i j
  simp

private theorem border_rank_bound : exampleTensor ∉ closure (Set.range pureSum) := by
  intro h
  have hclosed : IsClosed {A | strassenProduct 1 2 A = strassenProduct 2 1 A} :=
    isClosed_eq (continuous_strassenProduct 1 2) (continuous_strassenProduct 2 1)
  have hsubset : Set.range pureSum ⊆ {A | strassenProduct 1 2 A = strassenProduct 2 1 A} := by
    rintro _ ⟨u, rfl⟩
    exact strassen_eq u
  have heq : strassenProduct 1 2 exampleTensor = strassenProduct 2 1 exampleTensor :=
    closure_minimal hsubset hclosed h
  have hs₀ : slice exampleTensor 0 = 1 := example_slice 0
  have hs₁ : slice exampleTensor 1 = Matrix.single 0 1 1 := example_slice 1
  have hs₂ : slice exampleTensor 2 = Matrix.single 1 0 1 := example_slice 2
  have h00 := congrArg (fun M : SliceMatrix => M 0 0) heq
  norm_num [strassenProduct, hs₀, hs₁, hs₂, Matrix.single_apply] at h00

end MO401597Proof

theorem OMA.solution : type_of% @OMA.S_mo_401597.main :=
  ⟨MO401597Proof.flatten_rank_bound, MO401597Proof.border_rank_bound⟩
