import OMAStatements.S_mo_79022

open OMA.S_mo_79022

namespace TriangularDual

variable {k : Type} [CommRing k] {n : ℕ}

private def unitUpper (k : Type) [CommRing k] (i j : Fin n) : nPlus k n :=
  ⟨Matrix.single i j (if i < j then 1 else 0), by
    intro a b h
    by_cases e : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := e
      simp [not_lt.mpr h]
    · simp [Matrix.single, e]⟩

private lemma expandUpper (X : nPlus k n) :
    (∑ i, ∑ j, X.val i j • unitUpper k i j) = X := by
  apply Subtype.ext
  change (nPlus k n).subtype _ = X.val
  simp only [map_sum, map_smul, Submodule.subtype_apply, unitUpper]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases h : a < b
      · simp [h]
      · simp [X.property a b (le_of_not_gt h)]
    · intro j _ hj
      simp [Matrix.single_apply_of_col_ne _ _ hj]
    · simp
  · intro i _ hi
    simp [Matrix.single_apply_of_row_ne hi]
  · simp

end TriangularDual

open TriangularDual

theorem OMA.solution : type_of% @OMA.S_mo_79022.main := by
  intro k _ n φ
  let Y : nMinus k n := ⟨Matrix.of fun i j => φ (unitUpper k j i), by
    intro i j h
    have hz : unitUpper k j i = 0 := by
      apply Subtype.ext
      simp [unitUpper, not_lt.mpr h]
    simp [hz]⟩
  refine ⟨Y, ?_, ?_⟩
  · intro X
    calc
      φ X = φ (∑ i, ∑ j, X.val i j • unitUpper k i j) := by rw [expandUpper]
      _ = _ := by simp [map_sum, map_smul, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Y]
  · intro Z hZ
    apply Subtype.ext
    ext i j
    rcases lt_or_ge j i with h | h
    · have he := hZ (unitUpper k j i)
      change Z.val i j = φ (unitUpper k j i)
      rw [he]
      simp [unitUpper, h, Matrix.trace_single_mul]
    · exact (Z.property i j h).trans (Y.property i j h).symm
