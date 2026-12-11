import OMAStatements.S_mo_489081
import Mathlib

namespace LabA

open OMA.S_mo_489081
open scoped Polynomial
open Polynomial

variable (F : Type) [Field F]

noncomputable def Q (d : ℕ) : (F[X])[X] :=
  C (X : F[X]) * X ^ d - C ((X : F[X]) - C 1)

theorem Q_coeff (d n : ℕ) :
    (Q F d).coeff n =
      (if n = d then (X : F[X]) else 0) - (if n = 0 then (X : F[X]) - C 1 else 0) := by
  unfold Q
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, mul_ite, mul_one, mul_zero]

theorem Q_degree (d : ℕ) (hd : 0 < d) : (Q F d).degree = d := by
  have h1 : (C (X : F[X]) * (X : (F[X])[X]) ^ d).degree = d :=
    degree_C_mul_X_pow d X_ne_zero
  have h2 : (C ((X : F[X]) - C 1)).degree < (C (X : F[X]) * (X : (F[X])[X]) ^ d).degree := by
    rw [h1]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd)
  unfold Q
  rw [degree_sub_eq_left_of_degree_lt h2, h1]

theorem Q_natDegree (d : ℕ) (hd : 0 < d) : (Q F d).natDegree = d :=
  natDegree_eq_of_degree_eq_some (Q_degree F d hd)

theorem Q_leadingCoeff (d : ℕ) (hd : 0 < d) : (Q F d).leadingCoeff = X := by
  rw [leadingCoeff, Q_natDegree F d hd, Q_coeff, if_pos rfl, if_neg hd.ne', sub_zero]

theorem Q_coeff_natDegree_le (d n : ℕ) : ((Q F d).coeff n).natDegree ≤ 1 := by
  rw [Q_coeff]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · exact natDegree_X_le
    · simp
  · split_ifs
    · exact (natDegree_X_sub_C (1 : F)).le
    · simp

theorem Q_isPrimitive (d : ℕ) (hd : 0 < d) : (Q F d).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : r ∣ (X : F[X]) := by
    have h := hr d
    rwa [Q_coeff, if_pos rfl, if_neg hd.ne', sub_zero] at h
  have h0 : r ∣ (X : F[X]) - C 1 := by
    have h := hr 0
    rw [Q_coeff, if_neg hd.ne, if_pos rfl, zero_sub] at h
    exact (dvd_neg).mp h
  have h2 : r ∣ (X : F[X]) - (X - C 1) := dvd_sub h1 h0
  apply isUnit_of_dvd_one
  simpa using h2

theorem X_sub_one_not_dvd_X : ¬ ((X : F[X]) - C 1 ∣ X) := by
  rw [dvd_iff_isRoot]
  simp

theorem Q_irreducible (d : ℕ) (hd : 0 < d) : Irreducible (Q F d) := by
  have hprime : Prime ((X : F[X]) - C 1) := prime_X_sub_C 1
  have hP : (Ideal.span {(X : F[X]) - C 1}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ (Q_isPrimitive F d hd)
  · rw [Q_leadingCoeff F d hd, Ideal.mem_span_singleton]
    exact X_sub_one_not_dvd_X F
  · intro n hn
    rw [Q_degree F d hd] at hn
    have hn' : n < d := by exact_mod_cast hn
    rw [Q_coeff, if_neg hn'.ne, zero_sub, neg_mem_iff]
    split_ifs
    · exact Ideal.mem_span_singleton_self _
    · exact zero_mem _
  · rw [Q_degree F d hd]
    exact_mod_cast hd
  · rw [Q_coeff, if_neg hd.ne, if_pos rfl, zero_sub, neg_mem_iff, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro h
    have h3 := natDegree_le_of_dvd h hprime.ne_zero
    rw [natDegree_pow, natDegree_X_sub_C] at h3
    omega

theorem exists_root (d : ℕ) (hd : 0 < d) :
    ∃ α : AlgebraicClosure (RatFunc F),
      aeval α ((Q F d).map (algebraMap F[X] (RatFunc F))) = 0 := by
  apply IsAlgClosed.exists_aeval_eq_zero
  rw [degree_map_eq_of_injective (IsFractionRing.injective F[X] (RatFunc F)), Q_degree F d hd]
  exact_mod_cast hd.ne'

theorem root_eq (d : ℕ) (α : AlgebraicClosure (RatFunc F))
    (h : aeval α ((Q F d).map (algebraMap F[X] (RatFunc F))) = 0) :
    algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α ^ d =
      algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X - C 1) := by
  have h2 : aeval α (Q F d) =
      algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α ^ d -
        algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X - C 1) := by
    unfold Q
    rw [map_sub, map_mul, aeval_C, map_pow, aeval_X, aeval_C]
  rw [aeval_map_algebraMap, h2] at h
  exact sub_eq_zero.mp h

theorem isIntegral_X_mul (d : ℕ) (hd : 0 < d) (α : AlgebraicClosure (RatFunc F))
    (hroot : algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α ^ d =
      algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X - C 1)) :
    IsIntegral F[X] (algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α) := by
  apply IsIntegral.of_pow hd
  have h : (algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α) ^ d =
      algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X ^ (d - 1) * (X - C 1)) := by
    rw [map_mul, map_pow, ← hroot, mul_pow, ← pow_sub_one_mul hd.ne', mul_assoc]
  rw [h]
  exact isIntegral_algebraMap

theorem not_isIntegral (d : ℕ) (α : AlgebraicClosure (RatFunc F))
    (hroot : algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α ^ d =
      algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X - C 1)) :
    ¬ IsIntegral F[X] α := by
  intro hα
  have h1 : IsIntegral F[X] (1 - α ^ d) := isIntegral_one.sub (hα.pow d)
  have h2 : algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * (1 - α ^ d) = 1 := by
    rw [mul_sub, hroot, mul_one, map_sub, sub_sub_cancel]
    simp
  have h3 : (1 - α ^ d) = algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))
      ((algebraMap F[X] (RatFunc F) X)⁻¹) := by
    rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
    exact eq_inv_of_mul_eq_one_right h2
  rw [h3, isIntegral_algebraMap_iff
    (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))).injective,
    IsIntegrallyClosed.isIntegral_iff] at h1
  obtain ⟨p, hp⟩ := h1
  have hX : algebraMap F[X] (RatFunc F) X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr X_ne_zero
  have h4 : algebraMap F[X] (RatFunc F) (X * p) = algebraMap F[X] (RatFunc F) 1 := by
    rw [map_mul, hp, mul_inv_cancel₀ hX, map_one]
  have h5 : X * p = 1 := IsFractionRing.injective F[X] (RatFunc F) h4
  exact not_isUnit_X (isUnit_of_dvd_one (Dvd.intro p h5))

theorem one_le_denomDeg (d : ℕ) (hd : 0 < d) (α : AlgebraicClosure (RatFunc F))
    (hroot : algebraMap F[X] (AlgebraicClosure (RatFunc F)) X * α ^ d =
      algebraMap F[X] (AlgebraicClosure (RatFunc F)) (X - C 1)) :
    1 ≤ denomDeg α := by
  unfold denomDeg
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.sInf_eq_zero]
  rintro (h | h)
  · obtain ⟨δ, hδ, hdeg, hint⟩ := h
    have h1 : δ = 1 := eq_one_of_monic_natDegree_zero hδ hdeg
    rw [h1, map_one, one_mul] at hint
    exact not_isIntegral F d α hroot hint
  · have hmem : (1 : ℕ) ∈ {n : ℕ | ∃ δ : F[X], δ.Monic ∧ δ.natDegree = n ∧
        IsIntegral F[X] (algebraMap F[X] (AlgebraicClosure (RatFunc F)) δ * α)} :=
      ⟨X, monic_X, natDegree_X, isIntegral_X_mul F d hd α hroot⟩
    rw [h] at hmem
    simp at hmem

theorem weilHeight_le (d : ℕ) (hd : 0 < d) (α : AlgebraicClosure (RatFunc F))
    (hα : aeval α ((Q F d).map (algebraMap F[X] (RatFunc F))) = 0) :
    weilHeight α ≤ 1 / (d : ℝ) := by
  unfold weilHeight
  refine le_trans (csInf_le ⟨0, ?_⟩
    ⟨Q F d, Q_isPrimitive F d hd, Q_irreducible F d hd, hα, rfl⟩) ?_
  · rintro h ⟨Q', -, -, -, rfl⟩
    positivity
  · rw [Q_natDegree F d hd]
    have h1 : (Finset.range (d + 1)).sup (fun j => ((Q F d).coeff j).natDegree) ≤ 1 :=
      Finset.sup_le (fun j _ => Q_coeff_natDegree_le F d j)
    have h2 : (((Finset.range (d + 1)).sup (fun j => ((Q F d).coeff j).natDegree) : ℕ) : ℝ)
        ≤ 1 := by exact_mod_cast h1
    have h3 : (0 : ℝ) < d := by exact_mod_cast hd
    exact div_le_div_of_nonneg_right h2 h3.le

theorem bddAbove_size_set (α : AlgebraicClosure (RatFunc F)) :
    BddAbove ({r : ℝ | ∃ β : Omega F, β ≠ 0 ∧
      Polynomial.aeval β (minpoly (RatFunc F) α) = 0 ∧ r = degOmega β} ∪
      {(denomDeg α : ℝ)}) := by
  apply Set.Finite.bddAbove
  refine Set.Finite.union ?_ (Set.finite_singleton _)
  have hint : IsIntegral (RatFunc F) α := Algebra.IsIntegral.isIntegral α
  have hfin := ((minpoly (RatFunc F) α).rootSet_finite (Omega F)).image degOmega
  refine hfin.subset ?_
  rintro r ⟨β, -, hβ, rfl⟩
  exact ⟨β, (minpoly.monic hint).mem_rootSet.mpr hβ, rfl⟩

theorem denomDeg_le_size (α : AlgebraicClosure (RatFunc F)) :
    (denomDeg α : ℝ) ≤ OMA.S_mo_489081.size α := by
  unfold OMA.S_mo_489081.size
  exact le_csSup (bddAbove_size_set F α) (Set.mem_union_right _ rfl)

theorem not_bound :
    ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ α : AlgebraicClosure (RatFunc F),
          c₁ * OMA.S_mo_489081.size α ≤ weilHeight α ∧
            weilHeight α ≤ c₂ * OMA.S_mo_489081.size α := by
  rintro ⟨c₁, c₂, hc₁, -, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c₁)
  have hn0 : (0 : ℝ) < n := lt_trans (one_div_pos.mpr hc₁) hn
  have hd : 0 < n := by exact_mod_cast hn0
  obtain ⟨α, hα⟩ := exists_root F n hd
  have hroot := root_eq F n α hα
  have h1 : (1 : ℝ) ≤ (denomDeg α : ℝ) := by
    exact_mod_cast one_le_denomDeg F n hd α hroot
  have h2 : (1 : ℝ) ≤ OMA.S_mo_489081.size α := h1.trans (denomDeg_le_size F α)
  have h3 : c₁ * OMA.S_mo_489081.size α ≤ 1 / (n : ℝ) :=
    (h α).1.trans (weilHeight_le F n hd α hα)
  have h4 : c₁ * 1 ≤ c₁ * OMA.S_mo_489081.size α := mul_le_mul_of_nonneg_left h2 hc₁.le
  have h5 : 1 / (n : ℝ) < c₁ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hc₁] at hn
    linarith
  linarith

theorem not_main :
    ¬ (∀ (F : Type) [Field F] [Fintype F],
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ α : AlgebraicClosure (RatFunc F),
          c₁ * OMA.S_mo_489081.size α ≤ weilHeight α ∧
            weilHeight α ≤ c₂ * OMA.S_mo_489081.size α) :=
  fun h => not_bound (ZMod 2) (h (ZMod 2))

end LabA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489081.main) := LabA.not_main
