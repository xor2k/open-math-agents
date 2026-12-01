import OMAStatements.S_mo_499072

open Matrix OMA.S_mo_499072

private lemma companion_sq {R : Type*} [CommRing R] (q : R) :
    (!![0, q; 1, 0] : Matrix (Fin 2) (Fin 2) R) ^ 2 = q • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma block_mul {R : Type*} [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R) :
    fromBlocks A B 0 A * fromBlocks A C 0 A =
      fromBlocks (A ^ 2) (A * C + B * A) 0 (A ^ 2) := by
  simp [fromBlocks_multiply, pow_two]

-- Squaring this block matrix makes every entry divisible by the diagonal scalar.
private lemma block_square {R : Type*} [CommRing R] (q : R) (B : Matrix (Fin 2) (Fin 2) R) :
    fromBlocks (l := Fin 2) (o := Fin 2) (q • 1) B 0 (q • 1) ^ 2 =
      q • fromBlocks (q • 1) (B + B) 0 (q • 1) := by
  rw [pow_two, block_mul]
  simp [pow_two, fromBlocks_smul, smul_add]

private lemma charpoly_of_intertwiner {R : Type*} [CommRing R] {n : ℕ}
    (F G : Matrix (Fin n) (Fin n) R) (U : (Matrix (Fin n) (Fin n) R)ˣ)
    (h : (U : Matrix (Fin n) (Fin n) R) * F = G * U) :
    F.charpoly = G.charpoly := by
  have hc : (U : Matrix (Fin n) (Fin n) R) * F * (↑U⁻¹ : Matrix (Fin n) (Fin n) R) = G := by
    rw [h, mul_assoc, Units.mul_inv, mul_one]
  rw [← hc, coe_units_inv]
  exact (charpoly_units_conj U F).symm

theorem OMA.solution : type_of% @OMA.S_mo_499072.main := by
  intro p hp
  refine ⟨fun _ => charpoly_of_intertwiner, ?_⟩
  let q : ℤ_[p] := p
  let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := !![0, q; 1, 0]
  let F₀ : Matrix Index Index ℤ_[p] := fromBlocks A 0 0 A
  let F₁ : Matrix Index Index ℤ_[p] := fromBlocks A 1 0 A
  let V₁ : Matrix Index Index ℤ_[p] := fromBlocks A (-1) 0 A
  change IsDieudonnePair F₀ F₀ ∧ IsDieudonnePair F₁ V₁ ∧ F₀.charpoly = F₁.charpoly ∧
    ¬ ∃ U : (Matrix Index Index ℤ_[p])ˣ, (U : Matrix Index Index ℤ_[p]) * F₀ = F₁ * U
  let D : Matrix (Fin 2) (Fin 2) ℤ_[p] := q • 1
  have hA : A ^ 2 = D := companion_sq q
  have hD : fromBlocks D 0 0 D = q • (1 : Matrix Index Index ℤ_[p]) := by
    calc
      fromBlocks D 0 0 D =
          q • fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0 1 := by
        simp only [D, fromBlocks_smul, smul_zero]
      _ = q • 1 := by rw [fromBlocks_one]
  have h₀ : F₀ ^ 2 = q • 1 := by
    dsimp only [F₀]
    rw [pow_two, block_mul, hA]
    simpa using hD
  have hFV : F₁ * V₁ = q • 1 := by
    dsimp only [F₁, V₁]
    rw [block_mul, hA]
    simpa using hD
  have hVF : V₁ * F₁ = q • 1 := by
    dsimp only [F₁, V₁]
    rw [block_mul, hA]
    simpa using hD
  have h₁ : F₁ ^ 2 = fromBlocks D (A + A) 0 D := by
    dsimp only [F₁]
    rw [pow_two, block_mul, hA, Matrix.mul_one, Matrix.one_mul]
  have hV : V₁ ^ 2 = fromBlocks D (-A + -A) 0 D := by
    dsimp only [V₁]
    rw [pow_two, block_mul, hA, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]
  have dvd_entry (M : Matrix Index Index ℤ_[p]) (i j : Index) : q ∣ (q • M) i j := by
    exact ⟨M i j, rfl⟩
  have dvd_fourth (M : Matrix Index Index ℤ_[p]) (B : Matrix (Fin 2) (Fin 2) ℤ_[p])
      (h : M ^ 2 = fromBlocks D B 0 D) (i j : Index) : q ∣ (M ^ 4) i j := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h, show D = q • 1 by rfl, block_square]
    exact dvd_entry _ i j
  refine ⟨⟨by simpa only [pow_two] using h₀, by simpa only [pow_two] using h₀, 2, ?_⟩,
    ⟨hFV, hVF, 4, fun i j => ⟨dvd_fourth _ _ h₁ i j, dvd_fourth _ _ hV i j⟩⟩, ?_, ?_⟩
  · intro i j
    rw [h₀]
    exact ⟨dvd_entry _ i j, dvd_entry _ i j⟩
  · simp [F₀, F₁]
  · -- A conjugate of a scalar matrix must have zero off-diagonal entries.
    rintro ⟨U, hU⟩
    have h : SemiconjBy (U : Matrix Index Index ℤ_[p]) F₀ F₁ := hU
    have hs : (U : Matrix Index Index ℤ_[p]) * F₀ ^ 2 = F₁ ^ 2 * U := h.pow_right 2
    have hs' : (q • (1 : Matrix Index Index ℤ_[p])) * U = F₁ ^ 2 * U := by
      simpa [h₀, Matrix.mul_smul, Matrix.smul_mul] using hs
    have he := (Units.mul_left_inj U).mp hs'
    have hz := congrArg (fun M : Matrix Index Index ℤ_[p] => M (Sum.inl 1) (Sum.inr 0)) he
    have ht : (0 : ℤ_[p]) = 1 + 1 := by
      simpa [h₁, A, Matrix.one_apply] using hz
    exact two_ne_zero (show (2 : ℤ_[p]) = 0 by simpa only [one_add_one_eq_two] using ht.symm)
