import OMAStatements.S_mo_404712

/-!
Source: https://mathoverflow.net/questions/404712
Credit: @Student, @Kay0k1

Algebraic invariants of Kirby calculus moves on symmetric linking / intersection
matrices Q : Matrix (Fin n) (Fin n) Z of framed links and 4-manifold
2-handlebodies.

Proved:
1. A handle slide of handle i over handle j (i != j) with multiplicity c in Z,
   defined as Q |-> (transvection i j c)^T * Q * (transvection i j c),
   preserves symmetry, determinant, unimodularity, and evenness (spin parity:
   every diagonal entry is even).
2. Every handle slide is strictly invertible: sliding back by -c recovers Q.
3. Stabilization (blow-up / blow-down by a (+-1)-framed unknot), modelled as
   block sum fromBlocks Q 0 0 (diagonal (fun _ : Fin 1 => eps)) with eps in {1, -1},
   preserves symmetry, |det Q|, and unimodularity, while making the form odd
   (destroying evenness).

Scope caveat: This proves the invariance and parity behavior of Kirby moves on
symmetric integer intersection matrices; it does NOT prove completeness of
Kirby moves for smooth 4-manifolds (which remains open).
-/

open OMA.S_mo_404712

theorem OMA.solution : type_of% @OMA.S_mo_404712.main := by
  refine ⟨?_, ?_⟩
  · intro n Q i j c hij
    have hdet_tr : (Matrix.transvection i j c).det = 1 := Matrix.det_transvection_of_ne i j hij c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hsym
      unfold handleSlide
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hsym.eq, Matrix.mul_assoc]
    · unfold handleSlide
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_tr, one_mul, mul_one]
    · intro hu
      unfold handleSlide
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_tr, one_mul, mul_one]
      exact hu
    · intro hsym heven k
      unfold handleSlide
      have hdiag : (Matrix.transpose (Matrix.transvection i j c) * Q * Matrix.transvection i j c) k k =
          if k = j then Q j j + 2 * c * Q i j + c * c * Q i i else Q k k := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.transvection,
          Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        by_cases hkj : k = j
        · subst hkj
          simp only [if_true, add_mul, mul_add, Finset.sum_add_distrib]
          simp [hsym.apply i k]
          ring
        · simp [hkj, Ne.symm hkj]
      rw [hdiag]
      split_ifs with hkj
      · obtain ⟨a, ha⟩ := heven j
        obtain ⟨b, hb⟩ := heven i
        refine ⟨a + c * Q i j + c * c * b, ?_⟩
        rw [ha, hb]
        ring
      · exact heven k
    · unfold handleSlide
      have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
        rw [Matrix.transvection_mul_transvection_same i j hij c (-c)]
        simp [Matrix.transvection]
      have hinvT : Matrix.transpose (Matrix.transvection i j (-c)) *
          Matrix.transpose (Matrix.transvection i j c) = 1 := by
        rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
      calc Matrix.transpose (Matrix.transvection i j (-c)) *
            (Matrix.transpose (Matrix.transvection i j c) * Q * Matrix.transvection i j c) *
            Matrix.transvection i j (-c)
          = (Matrix.transpose (Matrix.transvection i j (-c)) *
             Matrix.transpose (Matrix.transvection i j c)) * Q *
            (Matrix.transvection i j c * Matrix.transvection i j (-c)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 * Q * 1 := by rw [hinvT, hinv]
        _ = Q := by simp
  · intro n Q ε hε
    have hdet : (stabilize Q ε).det = Q.det * ε := by
      unfold stabilize
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hsym
      unfold stabilize
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hsym.eq, Matrix.transpose_zero,
          Matrix.transpose_zero, Matrix.diagonal_transpose]
    · rw [hdet, abs_mul]
      rcases hε with rfl | rfl <;> simp
    · intro hu
      rw [hdet]
      apply IsUnit.mul hu
      rcases hε with rfl | rfl
      · exact isUnit_one
      · exact isUnit_one.neg
    · intro heven
      have hlast := heven (Sum.inr 0)
      change Even ε at hlast
      rcases hε with rfl | rfl
      · rcases hlast with ⟨k, hk⟩; omega
      · rcases hlast with ⟨k, hk⟩; omega
