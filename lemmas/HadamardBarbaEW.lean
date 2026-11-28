import Mathlib

namespace OMA.S_wp_hadamard_s_maximal_determinant_problem

open Matrix

/-- An `n × n` `{1,-1}` matrix: every entry equals `1` or `-1`. -/
def IsPM1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- An `n × n` `{0,1}` matrix: every entry equals `0` or `1`. -/
def IsZeroOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- `D(n)`: the largest determinant of an `n × n` `{1,-1}` matrix. The determinant of such a
matrix is an integer, so the maximum is taken of its absolute value, as a natural number; the set
is finite (finitely many `{1,-1}` matrices), so this supremum is a maximum. -/
noncomputable def D (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℤ, IsPM1 M ∧ d = Int.natAbs M.det}

/-- The analogous maximum for `{0,1}` matrices of size `n` (the source's equivalent problem). -/
noncomputable def D01 (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℤ, IsZeroOne M ∧ d = Int.natAbs M.det}

lemma gram_diagonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M)
    (i : Fin n) : (M * M.transpose) i i = n := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  calc
    ∑ j : Fin n, M i j * M i j = ∑ _j : Fin n, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hM i j with h | h <;> simp [h]
    _ = n := by simp

lemma gram_mod_two {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M)
    (i j : Fin n) : ((M * M.transpose) i j : ZMod 2) = n := by
  have entry (a b : Fin n) : (M a b : ZMod 2) = 1 := by
    rcases hM a b with h | h
    · simp [h]
    · rw [h]
      decide
  rw [Matrix.mul_apply, Int.cast_sum]
  simp [entry, Matrix.transpose_apply]

lemma gram_square_ge_one_of_odd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsPM1 M) (hn : n % 2 = 1) (i j : Fin n) :
    1 ≤ ((M * M.transpose) i j) ^ 2 := by
  have hmod := (ZMod.intCast_eq_intCast_iff' ((M * M.transpose) i j) (n : ℤ) 2).mp
    (by simpa using gram_mod_two hM i j)
  have hne : (M * M.transpose) i j ≠ 0 := by
    intro hz
    rw [hz] at hmod
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : (M * M.transpose) i j ≤ -1 := by omega
    nlinarith [sq_nonneg ((M * M.transpose) i j + 1)]
  · have hle : 1 ≤ (M * M.transpose) i j := by omega
    nlinarith [sq_nonneg ((M * M.transpose) i j - 1)]

lemma gram_mod_four {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M)
    (i j : Fin n) :
    ((M * M.transpose) i j : ZMod 4) =
      (∑ k : Fin n, (M i k : ZMod 4)) + (∑ k : Fin n, (M j k : ZMod 4)) - n := by
  rw [Matrix.mul_apply, Int.cast_sum]
  simp only [Matrix.transpose_apply, Int.cast_mul]
  calc
    ∑ k : Fin n, (M i k : ZMod 4) * (M j k : ZMod 4) =
        ∑ k : Fin n, ((M i k : ZMod 4) + (M j k : ZMod 4) - 1) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases hM i k with hi | hi <;> rcases hM j k with hj | hj <;>
        rw [hi, hj] <;> decide
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma gram_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsPM1 M) :
    (M * M.transpose).trace = (n : ℤ) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, gram_diagonal hM, pow_two]

lemma gram_trace_square_lb {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsPM1 M) (hn : n % 2 = 1) :
    (n : ℤ) * ((n : ℤ) ^ 2 + n - 1) ≤ ((M * M.transpose) ^ 2).trace := by
  let G := M * M.transpose
  have hsym : G.transpose = G := by simp [G, Matrix.transpose_mul]
  rw [show M * M.transpose = G by rfl, show G ^ 2 = G * G by rw [pow_two], Matrix.trace]
  calc
    (n : ℤ) * ((n : ℤ) ^ 2 + n - 1) =
        ∑ _i : Fin n, ((n : ℤ) ^ 2 + n - 1) := by simp <;> ring
    _ ≤ ∑ i : Fin n, (G * G).diag i := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : G i i = n := gram_diagonal hM i
      rw [hdiag, ← pow_two]
      have htail :
          ∑ j ∈ (Finset.univ.erase i), (1 : ℤ) ≤
            ∑ j ∈ (Finset.univ.erase i), G i j * G j i := by
        apply Finset.sum_le_sum
        intro j _
        have heq : G j i = G i j := congrFun (congrFun hsym i) j
        rw [heq, ← pow_two]
        exact gram_square_ge_one_of_odd hM hn i j
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htail
      have hn0 : 0 < n := by omega
      omega

end OMA.S_wp_hadamard_s_maximal_determinant_problem
