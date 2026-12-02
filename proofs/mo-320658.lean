import OMAStatements.S_mo_320658

namespace OMA.S_mo_320658

private lemma isType_one {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) :
    IsType blk (1 : Matrix (Fin n) (Fin n) K) := by
  constructor
  · intro i j h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, le_rfl⟩
    · simp [Matrix.one_apply_ne hij] at h
  · intro i j _
    simp [Matrix.one_apply_eq]

private lemma isType_smul {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ) (c : K)
    {A : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) :
    IsType blk (c • A) := by
  constructor
  · intro i j h
    apply hA.1 i j
    intro h0
    apply h
    simp [h0]
  · intro i j hij
    simp [hA.2 i j hij]

private lemma isType_add {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) (hB : IsType blk B) :
    IsType blk (A + B) := by
  constructor
  · intro i j h
    by_cases hAi : A i j = 0
    · apply hB.1 i j
      intro hBi
      apply h
      simp [hAi, hBi]
    · exact hA.1 i j hAi
  · intro i j hij
    simp [hA.2 i j hij, hB.2 i j hij]

private lemma isType_mul {K : Type} [Field K] {n : ℕ} (blk : Fin n → ℕ)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsType blk A) (hB : IsType blk B) :
    IsType blk (A * B) := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hAk : A i k ≠ 0 := left_ne_zero_of_mul hk
    have hBk : B k j ≠ 0 := right_ne_zero_of_mul hk
    have h1 := hA.1 i k hAk
    have h2 := hB.1 k j hBk
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · intro i j hij
    have diag_mul : ∀ {X Y : Matrix (Fin n) (Fin n) K},
        IsType blk X → IsType blk Y → ∀ m, (X * Y) m m = X m m * Y m m := by
      intro X Y hX hY m
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single m]
      · intro k _ hkm
        by_cases hXk : X m k = 0
        · simp [hXk]
        · by_cases hYk : Y k m = 0
          · simp [hYk]
          · have h1 := (hX.1 m k hXk).2
            have h2 := (hY.1 k m hYk).2
            exact False.elim (hkm (le_antisymm h2 h1))
      · intro hm
        exact False.elim (hm (Finset.mem_univ m))
    rw [diag_mul hA hB i, diag_mul hA hB j, hA.2 i j hij, hB.2 i j hij]

end OMA.S_mo_320658

theorem OMA.solution : type_of% @OMA.S_mo_320658.main := by
  intro K _ n blk _ M hM p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact OMA.S_mo_320658.isType_add blk hp hq
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have h1 : OMA.S_mo_320658.IsType blk (a • (1 : Matrix (Fin n) (Fin n) K)) :=
      OMA.S_mo_320658.isType_smul blk a (OMA.S_mo_320658.isType_one blk)
    have h2 : OMA.S_mo_320658.IsType blk (M ^ m) := by
      induction m with
      | zero => simpa using OMA.S_mo_320658.isType_one blk
      | succ k hk =>
        rw [pow_succ]
        exact OMA.S_mo_320658.isType_mul blk hk hM
    exact OMA.S_mo_320658.isType_mul blk h1 h2
