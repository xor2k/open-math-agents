import OMAStatements.S_mo_320058
import Mathlib

namespace OMA.S_mo_320058

open MvPolynomial

lemma euler_ne_zero (k : ℕ) : euler k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

lemma euler_hom (k : ℕ) : (euler k).IsHomogeneous k := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin k)) (fun i => (X i : H k)) (fun _ => 1)
    (fun i _ => isHomogeneous_X _ i)
  simpa [euler] using this

lemma esymm_hom (k i : ℕ) : (esymm (Fin k) (ZMod 2) i).IsHomogeneous i := by
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsHomogeneous.prod t (fun i => (X i : H k)) (fun _ => 1)
    (fun i _ => isHomogeneous_X _ i)
  simpa [(Finset.mem_powersetCard.mp ht).2] using this

lemma totalSq_euler (k : ℕ) :
    totalSq k (euler k) = ∑ j ∈ Finset.range (k + 1), euler k * esymm (Fin k) (ZMod 2) j := by
  have h1 : totalSq k (euler k) = euler k * ∏ i : Fin k, (1 + X i : H k) := by
    rw [euler, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [totalSq, aeval_X]
    ring
  rw [h1, Finset.prod_one_add, Finset.sum_powerset, ← Finset.mul_sum]
  simp [esymm]

lemma sq_euler (k j : ℕ) :
    sq k k j (euler k) = if j ≤ k then euler k * esymm (Fin k) (ZMod 2) j else 0 := by
  have hh : ∀ i, (euler k * esymm (Fin k) (ZMod 2) i).IsHomogeneous (k + i) := fun i =>
    (euler_hom k).mul (esymm_hom k i)
  rw [sq, totalSq_euler, map_sum]
  have : ∀ i ∈ Finset.range (k + 1),
      homogeneousComponent (k + j) (euler k * esymm (Fin k) (ZMod 2) i) =
        if i = j then euler k * esymm (Fin k) (ZMod 2) j else 0 := by
    intro i _
    rw [homogeneousComponent_of_mem (hh i)]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp

lemma wEuler_eq (k j : ℕ) (h : j ≤ k) : wEuler k j = esymm (Fin k) (ZMod 2) j := by
  rw [wEuler, twistedEuler, Finset.prod_X_add_C_coeff _ _ (by simp)]
  simp only [Finset.card_univ, Fintype.card_fin, esymm]
  rw [Nat.sub_sub_self h]

lemma twisted_natDegree (k : ℕ) : (twistedEuler k).natDegree = k := by
  rw [twistedEuler, Polynomial.natDegree_prod_of_monic _ _
    (fun i _ => Polynomial.monic_X_add_C _)]
  simp

end OMA.S_mo_320058

open MvPolynomial OMA.S_mo_320058 in
theorem OMA.solution : type_of% @OMA.S_mo_320058.main := by
  intro k
  refine ⟨?_, fun j h => wEuler_eq k j h, ?_, ?_, ?_⟩
  · intro j h w
    rw [IsThomClass, sq_euler, if_pos h, wEuler_eq k j h]
    exact ⟨fun e => (mul_left_cancel₀ (euler_ne_zero k) e).symm, fun e => by rw [e]⟩
  · intro j h
    rw [sq_euler, if_neg (by omega)]
  · have h1 : twistedEuler k = ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (esymm (Fin k) (ZMod 2) j) * Polynomial.X ^ (k - j) := by
      conv_lhs => rw [(twistedEuler k).as_sum_range_C_mul_X_pow, twisted_natDegree]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : k + 1 - 1 - j = k - j := by omega
      rw [e, ← wEuler_eq k j hj', wEuler]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [sq_euler, if_pos hj', Polynomial.C_mul, mul_assoc]
  · intro S j hj hS
    rw [wEuler_eq k j hj, esymm, map_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htc : t.card = j := (Finset.mem_powersetCard.mp ht).2
    have : ∃ i ∈ t, i ∈ S := by
      by_contra hc
      push Not at hc
      have hd : Disjoint t S := Finset.disjoint_left.mpr hc
      have := Finset.card_le_univ (t ∪ S)
      rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at this
      omega
    obtain ⟨i, hi, hiS⟩ := this
    rw [map_prod]
    exact Finset.prod_eq_zero hi (by simp [hiS])
