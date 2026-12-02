import OMAStatements.S_mo_230836
import Mathlib

namespace OMA.S_mo_230836

lemma map_mul' {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma map_one' {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply, h]

end OMA.S_mo_230836

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  refine ⟨?_, ?_⟩
  · simp [OMA.S_mo_230836.act, OMA.S_mo_230836.map_one']
  · intro g h
    have h1 : ((h : Matrix (Fin n) (Fin n) R)) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul]; simp
    simp only [OMA.S_mo_230836.act, mul_inv_rev, Units.val_mul, OMA.S_mo_230836.map_mul']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have h2 : ((h : Matrix (Fin n) (Fin n) R)) * (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) = ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [h2]
    abel
