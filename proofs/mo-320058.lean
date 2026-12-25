import OMAStatements.S_mo_320058
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_320058

lemma twisted_eq (k : ℕ) : twistedEuler k = ∑ j ∈ Finset.range (k + 1),
    Polynomial.C (esymm (Fin k) (ZMod 2) j) * Polynomial.X ^ (k - j) := by
  have h := MvPolynomial.prod_C_add_X_eq_sum_esymm (ZMod 2) (Fin k)
  simpa [twistedEuler] using h

lemma wEuler_eq (k j : ℕ) (hj : j ≤ k) : wEuler k j = esymm (Fin k) (ZMod 2) j := by
  have h := MvPolynomial.prod_X_add_C_coeff (ZMod 2) (Fin k) (k - j) (by simp)
  rw [Fintype.card_fin, Nat.sub_sub_self hj] at h
  exact h

lemma esymm_hom (k j : ℕ) : (esymm (Fin k) (ZMod 2) j).IsHomogeneous j := by
  unfold esymm
  apply IsHomogeneous.sum
  intro t ht
  have h := IsHomogeneous.prod t (fun i => (X i : H k)) (fun _ => 1)
    (fun i _ => isHomogeneous_X _ i)
  simpa [(Finset.mem_powersetCard.mp ht).2] using h

lemma euler_hom (k : ℕ) : (euler k).IsHomogeneous k := by
  have h := IsHomogeneous.prod Finset.univ (fun i => (X i : H k)) (fun _ => 1)
    (fun i _ => isHomogeneous_X _ i)
  simpa [euler] using h

lemma euler_ne (k : ℕ) : euler k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

lemma total_eq (k : ℕ) : totalSq k (euler k) =
    ∑ j ∈ Finset.range (k + 1), euler k * esymm (Fin k) (ZMod 2) j := by
  have h := congrArg (Polynomial.eval 1) (twisted_eq k)
  simp only [twistedEuler, Polynomial.eval_prod, Polynomial.eval_finset_sum, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
    mul_one] at h
  rw [← Finset.mul_sum, ← h, euler, totalSq, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [aeval_X]
  ring

lemma sq_eq (k j : ℕ) : OMA.S_mo_320058.sq k k j (euler k) =
    if j ≤ k then euler k * esymm (Fin k) (ZMod 2) j else 0 := by
  unfold OMA.S_mo_320058.sq
  rw [total_eq, map_sum]
  have h : ∀ t ∈ Finset.range (k + 1),
      homogeneousComponent (k + j) (euler k * esymm (Fin k) (ZMod 2) t) =
      if j = t then euler k * esymm (Fin k) (ZMod 2) t else 0 := by
    intro t _
    rw [homogeneousComponent_of_mem ((euler_hom k).mul (esymm_hom k t))]
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp [Nat.lt_succ_iff]

end OMA_Helpers

open MvPolynomial OMA.S_mo_320058 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_320058.main := by
  intro k
  refine ⟨?_, wEuler_eq k, ?_, ?_, ?_⟩
  · intro j hj w
    rw [IsThomClass, sq_eq, if_pos hj, wEuler_eq k j hj]
    exact ⟨fun h => (mul_left_cancel₀ (euler_ne k) h).symm, fun h => by rw [h]⟩
  · intro j hj
    rw [sq_eq, if_neg (by omega)]
  · rw [twisted_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [sq_eq, if_pos (by simpa [Nat.lt_succ_iff] using hj), Polynomial.C_mul, mul_assoc]
  · intro S j hj hS
    rw [wEuler_eq k j hj, esymm, map_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hc := (Finset.mem_powersetCard.mp ht).2
    have hnd : ¬ Disjoint t S := by
      intro hd
      have h1 := Finset.card_le_univ (t ∪ S)
      rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at h1
      omega
    obtain ⟨i, hi, hiS⟩ := Finset.not_disjoint_iff.mp hnd
    rw [map_prod]
    exact Finset.prod_eq_zero hi (by simp [hiS])
