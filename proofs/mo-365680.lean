import OMAStatements.S_mo_365680
import Mathlib

namespace OMA.H_mo_365680
open OMA.S_mo_365680 Polynomial

lemma sr_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X]) :
    (shiftedResultant n f).map φ = shiftedResultant n (f.map φ) := by
  unfold shiftedResultant
  simp only
  rw [← Polynomial.coe_mapRingHom, ← resultant_map_map]
  congr 1
  · ext m : 1
    simp [Polynomial.coeff_map]
  · rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
    · congr 1; exact RingHom.ext fun a => by simp
    · simp

lemma vieta (n : ℕ) :
    (fromElementary (R := MvPolynomial (Fin n) ℤ) (n := n) (fun j => Fin.cases 1 MvPolynomial.X j)).map
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))).toRingHom =
    ∏ i : Fin n, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) := by
  set φ := (MvPolynomial.aeval (R := ℤ) (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)))
  have he : ∀ j : Fin (n+1), φ (Fin.cases 1 MvPolynomial.X j) = MvPolynomial.esymm (Fin n) ℤ (j : ℕ) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [MvPolynomial.esymm_zero]
    · simp [φ]
  have hr : ∏ i : Fin n, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) =
      ((Finset.univ.val.map (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).map
        fun t => X - C t).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  rw [hr, Multiset.prod_X_sub_X_eq_sum_esymm, ← MvPolynomial.esymm_eq_multiset_esymm]
  unfold fromElementary
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  simp only [he]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun j => (-1) ^ j * (C (MvPolynomial.esymm (Fin n) ℤ j) * X ^ (n - j))) (n+1)

lemma res_prod {A : Type*} [CommRing A] [Nontrivial A] (n : ℕ) (x : Fin n → A) :
    shiftedResultant n (∏ i : Fin n, (X - C (x i))) =
      ∏ i : Fin n, ∏ j : Fin n, (X + C (x i - x j)) := by
  unfold shiftedResultant
  simp only
  have h1 : (∏ i : Fin n, (X - C (x i))).map (C : A →+* A[X]) = ∏ i : Fin n, (X - C (C (x i))) := by
    simp [Polynomial.map_prod]
  have h2 : (∏ i : Fin n, (X - C (C (x i)) : A[X][X])).comp (X + C X) =
      ∏ j : Fin n, (X - C (C (x j) - X)) := by
    rw [prod_comp]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [sub_comp, X_comp, C_comp, C_sub]; ring
  rw [h1, h2]
  have hdeg : (∏ i : Fin n, (X - C (C (x i)) : A[X][X])).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hg : (∏ j : Fin n, (X - C (C (x j) - X) : A[X][X])).natDegree ≤ n := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => natDegree_X_sub_C_le (C (x j) - X))).trans ?_
    simp
  have key := resultant_prod_left Finset.univ (fun i => (X - C (C (x i)) : A[X][X]))
    (∏ j : Fin n, (X - C (C (x j) - X))) n (by simp) hg
  rw [hdeg] at key
  rw [key]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg, eval_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [eval_sub, eval_X, eval_C, C_sub]; ring

lemma split {A : Type*} [CommRing A] (n : ℕ) (x : Fin n → A) :
    ∏ i : Fin n, ∏ j : Fin n, (X + C (x i - x j)) =
      X ^ n * ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2)) := by
  set g : Fin n → Fin n → A[X] := fun i j => X + C (x i - x j) with hg
  let L := (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.2 < q.1)
  have hL : ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2)) =
      ∏ q ∈ L, (g q.1 q.2 * g q.2 q.1) := by
    rw [Finset.prod_subtype L (p := fun q : Fin n × Fin n => q.2 < q.1) (by simp [L])]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    simp only [hg, C_sub, C_pow]; ring
  have hA : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P],
      ∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter P, g q.1 q.2 =
        ∏ i : Fin n, ∏ j : Fin n, (if P (i, j) then g i j else 1) := by
    intro P _
    rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  have hdiag : ∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 = q.2), g q.1 q.2
      = X ^ n := by
    rw [hA]
    simp [hg, Finset.prod_ite_eq]
  have hswap : ∏ q ∈ L, g q.2 q.1 =
      ∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), g q.1 q.2 := by
    rw [hA, Finset.prod_comm, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  have htot : ∏ i : Fin n, ∏ j : Fin n, g i j =
      (∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 = q.2), g q.1 q.2) *
      ((∏ q ∈ L, g q.1 q.2) *
       ∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2), g q.1 q.2) := by
    rw [hA, hA, hA, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [htot, hdiag, hL, Finset.prod_mul_distrib, hswap]

lemma coeff_final {A : Type*} [CommRing A] (n k : ℕ) (x : Fin n → A)
    (hk : k ≤ Fintype.card (LowerPair n)) :
    (X ^ n * ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2))).coeff
      (n + 2 * (Fintype.card (LowerPair n) - k)) =
    (-1) ^ k * (Finset.univ.val.map (fun p : LowerPair n => (x p.val.1 - x p.val.2) ^ 2)).esymm k := by
  set s := Finset.univ.val.map (fun p : LowerPair n => (x p.val.1 - x p.val.2) ^ 2)
  have hs : Multiset.card s = Fintype.card (LowerPair n) := by simp [s]
  have e : ∏ p : LowerPair n, (X ^ 2 - C ((x p.val.1 - x p.val.2) ^ 2)) =
      expand A 2 (s.map fun t => X - C t).prod := by
    rw [Multiset.map_map, map_multiset_prod, Multiset.map_map]
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    apply Multiset.map_congr rfl
    intro p _
    simp
  rw [e, coeff_X_pow_mul', if_pos (by omega), show n + 2 * (Fintype.card (LowerPair n) - k) - n
    = (Fintype.card (LowerPair n) - k) * 2 by omega, coeff_expand_mul,
    Multiset.prod_X_sub_C_coeff s (by omega), hs, show Fintype.card (LowerPair n) -
    (Fintype.card (LowerPair n) - k) = k by omega]
  all_goals norm_num

end OMA.H_mo_365680

open OMA.H_mo_365680 in
theorem OMA.solution : type_of% @OMA.S_mo_365680.main := by
  intro n hn k hk
  set φ := MvPolynomial.aeval (R := ℤ) (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1))
  have h1 : φ (OMA.S_mo_365680.expression n k) = (-1) ^ k *
      ((OMA.S_mo_365680.shiftedResultant n
        ((OMA.S_mo_365680.fromElementary (n := n) (fun j => Fin.cases 1 MvPolynomial.X j)).map
          φ.toRingHom)).coeff (n + 2 * (Fintype.card (OMA.S_mo_365680.LowerPair n) - k))) := by
    unfold OMA.S_mo_365680.expression
    simp only
    rw [← sr_map, Polynomial.coeff_map]
    simp
  rw [h1, vieta, res_prod, split, coeff_final _ _ _ hk, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp
