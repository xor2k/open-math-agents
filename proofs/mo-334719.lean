import OMAStatements.S_mo_334719

open OMA.S_mo_334719

lemma coords {n : ℕ} (A B : Mat n ℝ) (h : lattice B ⊆ lattice A) :
    ∃ C : Mat n ℤ, B = A * (Int.castRingHom ℝ).mapMatrix C := by
  classical
  have hc (j : Fin n) : ∃ z : Fin n → ℤ,
      A.mulVec (fun i => (z i : ℝ)) = fun i => B i j := by
    apply h
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct]
  choose z hz using hc
  refine ⟨fun i j => z j i, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change B i j = ∑ k : Fin n, A i k * (z j k : ℝ)
  exact (congrFun (hz j) i).symm

lemma lattice_mul_subset {n : ℕ} (A : Mat n ℝ) (C : Mat n ℤ) :
    lattice (A * (Int.castRingHom ℝ).mapMatrix C) ⊆ lattice A := by
  classical
  rintro x ⟨z, rfl⟩
  refine ⟨C.mulVec z, ?_⟩
  have hc : (fun i => ((C.mulVec z i : ℤ) : ℝ)) =
      ((Int.castRingHom ℝ).mapMatrix C).mulVec (fun i => (z i : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  change A.mulVec (fun i => ((C.mulVec z i : ℤ) : ℝ)) =
    (A * (Int.castRingHom ℝ).mapMatrix C).mulVec (fun i => (z i : ℝ))
  rw [hc, Matrix.mulVec_mulVec]

lemma map_int_matrix_injective {n : ℕ} :
    Function.Injective ((Int.castRingHom ℝ).mapMatrix : Mat n ℤ → Mat n ℝ) := by
  intro C D h
  ext i j
  have he := congrArg (fun M : Mat n ℝ => M i j) h
  change (C i j : ℝ) = (D i j : ℝ) at he
  exact_mod_cast he

lemma cancel_matrix_unit {n : ℕ} (A : (Mat n ℝ)ˣ) (C D : Mat n ℝ)
    (h : A.val * C = A.val * D) : C = D := by
  have he : A.inv * (A.val * C) = A.inv * (A.val * D) :=
    congrArg (fun M : Mat n ℝ => A.inv * M) h
  rw [← mul_assoc, ← mul_assoc, A.inv_val, one_mul, one_mul] at he
  exact he

theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  constructor
  · intro h
    obtain ⟨C, hC⟩ := coords A.val B.val h.ge
    obtain ⟨D, hD⟩ := coords B.val A.val h.le
    have hCD : C * D = 1 := by
      apply map_int_matrix_injective
      rw [map_mul, map_one]
      apply cancel_matrix_unit A
      rw [← mul_assoc, ← hC, ← hD, mul_one]
    have hDC : D * C = 1 := by
      apply map_int_matrix_injective
      rw [map_mul, map_one]
      apply cancel_matrix_unit B
      rw [← mul_assoc, ← hD, ← hC, mul_one]
    exact ⟨⟨C, D, hCD, hDC⟩, hC⟩
  · rintro ⟨U, hU⟩
    have hA : A.val = B.val * (Int.castRingHom ℝ).mapMatrix U.inv := by
      rw [hU, mul_assoc, ← map_mul, U.val_inv, map_one, mul_one]
    apply Set.Subset.antisymm
    · rw [hA]
      exact lattice_mul_subset B.val U.inv
    · rw [hU]
      exact lattice_mul_subset A.val U.val
