import OMAStatements.S_mo_422909

open scoped BigOperators
open Matrix Unitary
open OMA.S_mo_422909

/-- Vanishing of all maximal row minors is preserved under taking linear
combinations of the rows. -/
private theorem det_mul_eq_zero_of_minors {n : ℕ} {α : Type*} [Fintype α]
    (L : Matrix (Fin n) α ℂ) (B : Matrix α (Fin n) ℂ)
    (h : ∀ r : Fin n → α, (B.submatrix r id).det = 0) :
    (L * B).det = 0 := by
  classical
  let d := (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap
  change d (L * B) = 0
  have rows : L * B = Matrix.of (fun i => ∑ k, L i k • B k) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [rows]
  change d (fun i => ∑ k, L i k • B k) = 0
  rw [d.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [d.map_smul_univ]
  change (∏ i, L i (r i)) * (B.submatrix r id).det = 0
  rw [h r, mul_zero]

/-- The power matrices of unitary conjugates are obtained from the original
power matrices by linear combinations of their entry rows. -/
private theorem conj_powerMinors_zero {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ r, powerMinor A r = 0) :
    ∀ r, powerMinor (conjStarAlgAut ℂ _ U A) r = 0 := by
  intro r
  let B : Matrix (Fin n × Fin n) (Fin n) ℂ :=
    Matrix.of fun s j => (A ^ j.val) s.1 s.2
  let L : Matrix (Fin n) (Fin n × Fin n) ℂ :=
    Matrix.of fun i s => (U : Matrix (Fin n) (Fin n) ℂ) (r i).1 s.1 *
      (star U : Matrix (Fin n) (Fin n) ℂ) s.2 (r i).2
  have entries : (Matrix.of fun i (j : Fin n) =>
      ((conjStarAlgAut ℂ _ U A) ^ j.val) (r i).1 (r i).2) = L * B := by
    ext i j
    simp only [Matrix.of_apply]
    rw [← map_pow (conjStarAlgAut ℂ _ U)]
    simp only [conjStarAlgAut_apply, Matrix.mul_apply, L, B, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold powerMinor
  rw [entries]
  exact det_mul_eq_zero_of_minors L B h

/-- On a diagonal matrix, the diagonal-entry rows form the Vandermonde matrix,
and every off-diagonal-entry row is zero. -/
private theorem diagonal_powerMinors_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    (∀ r, powerMinor (diagonal v) r = 0) ↔ (vandermonde v).det = 0 := by
  constructor
  · intro h
    have entries : (Matrix.of fun (i j : Fin n) =>
        ((diagonal v) ^ j.val) i i) = vandermonde v := by
      ext i j
      simp [diagonal_pow, vandermonde_apply]
    simpa only [powerMinor, entries] using h (fun i => (i, i))
  · intro h r
    let L : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i k => if (r i).1 = (r i).2 ∧ k = (r i).1 then 1 else 0
    have entries : (Matrix.of fun i (j : Fin n) =>
        ((diagonal v) ^ j.val) (r i).1 (r i).2) = L * vandermonde v := by
      ext i j
      by_cases hi : (r i).1 = (r i).2
      · simp [diagonal_pow, Matrix.diagonal_apply, Matrix.mul_apply, vandermonde_apply, L, hi]
      · simp [diagonal_pow, Matrix.diagonal_apply, Matrix.mul_apply, L, hi]
    rw [powerMinor, entries, Matrix.det_mul, h, mul_zero]

private theorem repeated_eigenvalues_iff_powerMinors_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
      ∀ r, powerMinor A r = 0 := by
  let v : Fin n → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have repetitions :
      (∃ i j, hA.eigenvalues i = hA.eigenvalues j ∧ i ≠ j) ↔
        (vandermonde v).det = 0 := by
    rw [det_vandermonde_eq_zero_iff]
    simp [v]
  rw [repetitions, ← diagonal_powerMinors_zero_iff]
  constructor
  · intro h
    exact hA.spectral_theorem ▸ conj_powerMinors_zero hA.eigenvectorUnitary (diagonal v) h
  · intro h
    rw [← hA.conjStarAlgAut_star_eigenvectorUnitary]
    exact conj_powerMinors_zero (star hA.eigenvectorUnitary) A h

theorem OMA.solution : type_of% @OMA.S_mo_422909.main := by
  refine ⟨fun _ => repeated_eigenvalues_iff_powerMinors_zero, ?_⟩
  intro n
  congr 1
  ext p
  change (∃ h : (fromCoordinates p).IsHermitian, _) ↔
    (fromCoordinates p).IsHermitian ∧ (∀ r, powerMinor (fromCoordinates p) r = 0)
  exact ⟨fun ⟨h, hr⟩ => ⟨h, (repeated_eigenvalues_iff_powerMinors_zero _ h).mp hr⟩,
    fun ⟨h, hm⟩ => ⟨h, (repeated_eigenvalues_iff_powerMinors_zero _ h).mpr hm⟩⟩
