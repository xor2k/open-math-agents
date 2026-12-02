import OMAStatements.S_mo_385566

open scoped Polynomial BigOperators

universe u

namespace OMA

private abbrev Multi (n : ℕ) := MvPolynomial (Fin n) ℚ

private noncomputable def affineVariable {n : ℕ} (i : Option (Fin n)) : Multi n :=
  i.elim 1 MvPolynomial.X

private lemma affineVariable_degree {n : ℕ} (i : Option (Fin n)) :
    (affineVariable i).totalDegree ≤ 1 := by
  cases i <;> simp [affineVariable]

/-- A polynomial of degree at most $d+1$ is a linear combination of $1$ and
the variables with coefficients of degree at most $d$. -/
private lemma degreeFactor {n d : ℕ} (p : Multi n) (hp : p.totalDegree ≤ d + 1) :
    ∃ c : Option (Fin n) → Multi n,
      (∀ i, (c i).totalDegree ≤ d) ∧
      (∑ i, c i * affineVariable i) = p := by
  classical
  let Q (q : Multi n) : Prop :=
    q.totalDegree ≤ d + 1 →
      ∃ c : Option (Fin n) → Multi n,
        (∀ i, (c i).totalDegree ≤ d) ∧ (∑ i, c i * affineVariable i) = q
  have hC (a : ℚ) : Q (MvPolynomial.C a) := by
    intro _
    refine ⟨fun i => if i = none then MvPolynomial.C a else 0, ?_, ?_⟩
    · intro i
      by_cases h : i = none <;> simp [h]
    · simp [affineVariable]
  have hX (q : Multi n) (i : Fin n) (_ : Q q) : Q (q * MvPolynomial.X i) := by
    intro hqX
    by_cases hq : q = 0
    · simpa [hq] using hC 0 (by simp)
    have hd : q.totalDegree ≤ d := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hq (MvPolynomial.X_ne_zero i),
        MvPolynomial.totalDegree_X] at hqX
      omega
    refine ⟨fun j => if j = some i then q else 0, ?_, ?_⟩
    · intro j
      by_cases h : j = some i <;> simp [h, hd]
    · simp [affineVariable, ite_mul]
  refine (MvPolynomial.induction_on'' (motive := Q) p hC ?_ hX) hp
  intro s a q hs ha ihq ihmon hsum
  have hs' : s ∉ q.support := hs
  have hdis := MvPolynomial.disjoint_support_monomial hs' ha
  have heq : (MvPolynomial.monomial s a + q).support =
      (MvPolynomial.monomial s a).support ∪ q.support := by
    exact Finsupp.support_add_eq hdis
  obtain ⟨c, hc, hce⟩ := ihmon
    ((MvPolynomial.totalDegree_le_of_support_subset (by
      rw [heq]
      exact Finset.subset_union_left)).trans hsum)
  obtain ⟨e, he, hee⟩ := ihq
    ((MvPolynomial.totalDegree_le_of_support_subset (by
      rw [heq]
      exact Finset.subset_union_right)).trans hsum)
  refine ⟨fun i => c i + e i, fun i => (MvPolynomial.totalDegree_add _ _).trans
    (max_le (hc i) (he i)), ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, hce, hee]

/-- Factor each entry by an affine row of variables and take a Schur complement
to lower the maximal entry degree while preserving the determinant. -/
private lemma linearDet {n : ℕ} (d m : ℕ) (M : Matrix (Fin m) (Fin m) (Multi n))
    (hM : ∀ i j, (M i j).totalDegree ≤ d + 1) :
    ∃ (k : ℕ) (L : Matrix (Fin k) (Fin k) (Multi n)),
      (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = M.det := by
  classical
  induction d generalizing m with
  | zero => exact ⟨m, M, hM, rfl⟩
  | succ d ih =>
    choose c hc hsum using fun i j => degreeFactor (M i j) (hM i j)
    let K := Option (Fin n) × Fin m
    let A : Matrix (Fin m) K (Multi n) := fun i k => c i k.2 k.1
    let B : Matrix K (Fin m) (Multi n) :=
      fun k j => if k.2 = j then affineVariable k.1 else 0
    have hm : A * B = M := by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simpa [A, B, mul_ite] using hsum i j
    let N : Matrix (K ⊕ Fin m) (K ⊕ Fin m) (Multi n) :=
      Matrix.fromBlocks 1 B (-A) 0
    -- adapted from `bounded_matrix` in mo-261481.lean
    have hdet : N.det = M.det := by
      dsimp only [N]
      rw [Matrix.det_fromBlocks_one₁₁]
      simp [Matrix.neg_mul, hm]
    let e := Fintype.equivFin (K ⊕ Fin m)
    let N' := N.submatrix e.symm e.symm
    have hN' (i j : Fin (Fintype.card (K ⊕ Fin m))) :
        (N' i j).totalDegree ≤ d + 1 := by
      change (N (e.symm i) (e.symm j)).totalDegree ≤ d + 1
      rcases e.symm i with i | i <;> rcases e.symm j with j | j
      · simp only [N, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        split <;> simp
      · change (if i.2 = j then affineVariable i.1 else (0 : Multi n)).totalDegree ≤ d + 1
        split
        · exact (affineVariable_degree i.1).trans (by omega)
        · simp
      · change (-(c i j.2 j.1)).totalDegree ≤ d + 1
        rw [MvPolynomial.totalDegree_neg]
        exact hc i j.2 j.1
      · simp [N]
    obtain ⟨k, L, hL, h⟩ := ih _ N' hN'
    exact ⟨k, L, hL, h.trans ((Matrix.det_submatrix_equiv_self e.symm N).trans hdet)⟩

private lemma multivariate (n : ℕ) (p : Multi n) :
    ∃ (m : ℕ) (L : Matrix (Fin m) (Fin m) (Multi n)),
      (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = p := by
  let M : Matrix (Fin 1) (Fin 1) (Multi n) := fun _ _ => p
  obtain ⟨m, L, hL, hdet⟩ := linearDet p.totalDegree 1 M
    (fun _ _ => Nat.le_succ _)
  exact ⟨m, L, hL, hdet.trans (Matrix.det_fin_one M)⟩

private abbrev Levels (d n : ℕ) := Fin (d + 1) × Fin n

/-- The $r$th shift has weight $x^r$ on the $r$th superdiagonal of blocks. -/
private def shiftEntries {A : Type u} [Ring A] {d n : ℕ} (x : A) (r : ℕ) :
    Matrix (Levels d n) (Levels d n) A :=
  fun i j => if j.1.val = i.1.val + r ∧ i.2 = j.2 then x ^ r else 0

private lemma shiftEntries_mul {A : Type u} [Ring A] {d n : ℕ}
    (x : A) (a b : ℕ) :
    (shiftEntries x a : Matrix (Levels d n) (Levels d n) A) * shiftEntries x b =
      shiftEntries x (a + b) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  by_cases h : j.1.val = i.1.val + (a + b) ∧ i.2 = j.2
  · let k : Levels d n := (⟨i.1.val + a, by have := j.1.isLt; omega⟩, i.2)
    rw [Finset.sum_eq_single k]
    · have h₁ : k.1.val = i.1.val + a ∧ i.2 = k.2 := ⟨rfl, rfl⟩
      have h₂ : j.1.val = k.1.val + b ∧ k.2 = j.2 :=
        ⟨by change j.1.val = i.1.val + a + b; omega, h.2⟩
      simp only [shiftEntries, if_pos h₁, if_pos h₂, if_pos h, pow_add]
    · intro l _ hl
      have hn : ¬ (l.1.val = i.1.val + a ∧ i.2 = l.2) := by
        rintro ⟨hl₁, hl₂⟩
        exact hl (Prod.ext (Fin.ext hl₁) hl₂.symm)
      simp [shiftEntries, hn]
    · simp
  · simp only [shiftEntries, if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    split
    next h₁ =>
      split
      next h₂ => exact (h ⟨by omega, h₁.2.trans h₂.2⟩).elim
      next => exact mul_zero _
    next => exact zero_mul _

private lemma shiftEntries_pow {A : Type u} [Ring A] {d n : ℕ} (x : A) (r : ℕ) :
    (shiftEntries x 1 : Matrix (Levels d n) (Levels d n) A) ^ r = shiftEntries x r := by
  induction r with
  | zero =>
    rw [pow_zero]
    apply Matrix.ext
    intro i j
    simp only [Matrix.one_apply, shiftEntries, Nat.add_zero, pow_zero]
    have h : (j.1.val = i.1.val ∧ i.2 = j.2) ↔ i = j := by
      rw [Prod.ext_iff, Fin.val_inj, eq_comm (a := j.1)]
    simp [h]
  | succ r ih => rw [pow_succ, ih, shiftEntries_mul]

/-- The finite geometric series in the shift is the two-sided inverse of
the lower diagonal block. Its first block row has blocks $X^r I$ for $0 \le r \le d$. -/
private lemma univariate (R : Type u) [Ring R] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) R[X]) :
    ∃ (d : ℕ)
      (B : Matrix (Fin n) (Levels d n) R[X])
      (C : Matrix (Levels d n) (Fin n) R[X])
      (D E : Matrix (Levels d n) (Levels d n) R[X]),
      (∀ i j, (B i j).natDegree ≤ 1) ∧
      (∀ i j, (C i j).natDegree ≤ 1) ∧
      (∀ i j, (D i j).natDegree ≤ 1) ∧
      D * E = 1 ∧ E * D = 1 ∧ -(B * E * C) = P := by
  classical
  let d := Finset.univ.sup fun ij : Fin n × Fin n => (P ij.1 ij.2).natDegree
  let S : Matrix (Levels d n) (Levels d n) R[X] := shiftEntries Polynomial.X 1
  let E := ∑ r ∈ Finset.range (d + 1), S ^ r
  let B : Matrix (Fin n) (Levels d n) R[X] := fun i j => if j = (0, i) then 1 else 0
  let C : Matrix (Levels d n) (Fin n) R[X] :=
    fun i j => -Polynomial.C ((P i.2 j).coeff i.1.val)
  have hnil : S ^ (d + 1) = 0 := by
    dsimp only [S]
    rw [shiftEntries_pow]
    apply Matrix.ext
    intro i j
    have h : ¬ (j.1.val = i.1.val + (d + 1) ∧ i.2 = j.2) := by
      have := j.1.isLt
      omega
    simp [shiftEntries, h]
  refine ⟨d, B, C, 1 - S, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : j = (0, i) <;> simp [B, h]
  · intro i j
    simp [C]
  · intro i j
    rw [Matrix.sub_apply]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]
      split <;> simp
    · simp only [S, shiftEntries, pow_one]
      split
      · exact Polynomial.natDegree_X_le
      · simp
  · simpa [E, hnil] using mul_neg_geom_sum S (d + 1)
  · simpa [E, hnil] using geom_sum_mul_neg S (d + 1)
  have hE (i : Fin n) (j : Levels d n) :
      E (0, i) j = if i = j.2 then Polynomial.X ^ j.1.val else 0 := by
    dsimp only [E]
    rw [Matrix.sum_apply]
    simp only [S, shiftEntries_pow, shiftEntries, Fin.val_zero, Nat.zero_add]
    by_cases h : i = j.2
    · simp [h, Finset.sum_ite_eq, j.1.isLt]
    · simp [h]
  have hBE (i : Fin n) (j : Levels d n) : (B * E) i j = E (0, i) j := by
    rw [Matrix.mul_apply]
    simp [B, ite_mul]
  apply Matrix.ext
  intro i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  simp only [hBE, hE, C, ite_mul, zero_mul, mul_neg, neg_neg,
    ← Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => Polynomial.X ^ r * Polynomial.C ((P i j).coeff r))]
  have hb : (P i j).natDegree < d + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : Fin n × Fin n => (P ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j)))
  simpa only [Polynomial.X_pow_mul_C] using ((P i j).as_sum_range_C_mul_X_pow' hb).symm

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_385566.main := by
  exact ⟨multivariate, univariate⟩
