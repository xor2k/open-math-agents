import OMAStatements.S_arxiv_2609_30242

open OMA.S_arxiv_2609_30242

private theorem quantumE_above {R : Type*} [CommRing R] (z q : ℕ → R)
    (k : ℕ) (i : ℤ) (hi : (k : ℤ) < i) : quantumE z q k i = 0 := by
  rcases k with _ | _ | k
  · rw [quantumE, if_neg (by omega)]
  · rw [quantumE, if_neg (by omega), if_neg (by omega)]
  · rw [quantumE, if_pos (by omega)]

private theorem quantumE_diagonal {R : Type*} [CommRing R] (z q : ℕ → R) (k : ℕ) :
    quantumE z q (k + 2) ((k + 2 : ℕ) : ℤ) =
      z (k + 1) * quantumE z q (k + 1) ((k + 1 : ℕ) : ℤ) +
        q k * quantumE z q k (k : ℤ) := by
  have h₁ : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have h₂ : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
  rw [quantumE, if_neg (by omega), quantumE_above z q (k + 1) _ (by omega),
    zero_add, h₁, h₂]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30242.main := by
  intro n hn
  let π := Ideal.Quotient.mk (relations n)
  let d (k : ℕ) := π (E n k (k : ℤ))
  have hq (k : ℕ) (hk : k < n) : IsUnit (π (coord Variable.q k)) := by
    let i : Fin n := ⟨k, hk⟩
    have hrel : MvPolynomial.X (Variable.q i) * MvPolynomial.X (Variable.qInv i) - 1 ∈
        relations n := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have h : π (MvPolynomial.X (Variable.q i) * MvPolynomial.X (Variable.qInv i) - 1) =
        0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrel
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h
    simpa only [coord, dif_pos hk] using IsUnit.of_mul_eq_one _ h
  have hd0 : d 0 = 1 := by simp [d, E, quantumE]
  have hstep (k : ℕ) : d (k + 2) =
      π (coord Variable.z (k + 1)) * d (k + 1) + π (coord Variable.q k) * d k := by
    simp only [d, E, quantumE_diagonal, map_add, map_mul]
  have hpair (k : ℕ) (hk : k < n) : IsCoprime (d k) (d (k + 1)) := by
    induction k with
    | zero =>
      rw [hd0]
      exact isCoprime_one_left
    | succ k ih =>
      have h := (isCoprime_mul_unit_left_right (hq k (by omega)) (d (k + 1)) (d k)).2
        (ih (by omega)).symm
      rw [hstep k]
      exact h.mul_add_right_right _
  have hnzero : d n = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Or.inl (Or.inl (by simp)))
  have hp := hpair (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, hnzero] at hp
  exact isCoprime_zero_right.mp hp
