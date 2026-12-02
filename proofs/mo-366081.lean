import OMAStatements.S_mo_366081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n h
  have hd : ((Polynomial.derivative^[m]) (OMA.S_mo_366081.legendre n)) = 0 := by
    apply Polynomial.iterate_derivative_eq_zero
    unfold OMA.S_mo_366081.legendre
    have h1 : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
      simp
    calc _ ≤ ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree *
          ((1 - Polynomial.X) * Polynomial.C (1 / 2 : ℝ)).natDegree := Polynomial.natDegree_comp_le
      _ ≤ n * 1 := by
          apply Nat.mul_le_mul h1.le
          calc _ ≤ ((1 - Polynomial.X : Polynomial ℝ)).natDegree + (Polynomial.C (1 / 2 : ℝ)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 := by
              have : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
                compute_degree
              simpa using this
      _ < m := by omega
  simp [OMA.S_mo_366081.ferrers, hd]
