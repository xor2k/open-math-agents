import OMAReductions.R_mo_503713_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_503713_R1_H2_R1.H2: 8-adic Gauss lifting.

Given 2n+1 distinct triangular nodes t_i = y_i*(y_i+1)/2 and a rational polynomial R
of degree at most n with R(t_i) = (2*y_i + 1) * t_i^n:
1. Root counting at the 2n+1 distinct nodes gives R^2 = X^(2n)*(1 + 8*X) - 8*prod(X - t_i) in Q[X].
2. Gauss content multiplicativity forces R to have integer coefficients (R = Rz.map cast).
3. Rescaling Ru(u) = sum_{j<=n} 8^(n-j) * Rz_j * u^j and shifting Q(X) = Ru(X - 1) yields an
   integer polynomial Q of degree at most n satisfying Q^2 - X*(X-1)^(2n) = prod((2*y_i+1)^2 - X).
-/

namespace OMA.P_mo_503713_R1_H2_R1_H2
open Polynomial Finset PretzelTriangular

theorem int_sq_dvd_imp_dvd {a b : ℤ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h

theorem lift_poly_of_sq_map (R : Polynomial ℚ) (G : Polynomial ℤ)
    (hsq : R ^ 2 = G.map (Int.castRingHom ℚ)) :
    ∃ Rz : Polynomial ℤ, Rz.map (Int.castRingHom ℚ) = R := by
  let r' : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) R
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) R
  have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hb_map : r'.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * R := by
    simpa [Algebra.smul_def, Polynomial.C_mul'] using hb_eq
  have hsqZ : r' ^ 2 = C ((b : ℤ) ^ 2) * G := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hb_map, mul_pow, hsq, Polynomial.map_mul, Polynomial.map_C, map_pow]
    simp
  have hdvd_sq : (b : ℤ) ^ 2 ∣ (r' ^ 2).content := by
    rw [Polynomial.dvd_content_iff_C_dvd, hsqZ]
    exact dvd_mul_right _ _
  have hcont_sq : (r' ^ 2).content = r'.content ^ 2 := by
    rw [sq, sq, Polynomial.content_mul]
  rw [hcont_sq] at hdvd_sq
  have hdvd : (b : ℤ) ∣ r'.content := int_sq_dvd_imp_dvd hdvd_sq
  obtain ⟨Rz, hRz⟩ := Polynomial.dvd_content_iff_C_dvd.mp hdvd
  refine ⟨Rz, ?_⟩
  have hq : C ((b : ℤ) : ℚ) * Rz.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * R := by
    rw [← hb_map, hRz, Polynomial.map_mul, Polynomial.map_C]
    simp
  have hCb : C ((b : ℤ) : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hb0)
  exact mul_left_cancel₀ hCb hq

theorem comp_one_add_eight_X_inj {p q : Polynomial ℤ}
    (h : p.comp (1 + 8 * X) = q.comp (1 + 8 * X)) : p = q := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_X] at hm
  let inv : Polynomial ℚ := C ((8 : ℚ)⁻¹) * (X - 1)
  have hinv : (1 + 8 * X : Polynomial ℚ).comp inv = X := by
    dsimp [inv]
    simp only [add_comp, one_comp, mul_comp, ofNat_comp, X_comp]
    rw [← Polynomial.C_eq_natCast, ← mul_assoc, ← C_mul]
    norm_num
  have hcomp := congrArg (fun f : Polynomial ℚ => f.comp inv) hm
  simpa only [Polynomial.comp_assoc, hinv, Polynomial.comp_X] using hcomp

theorem gauss_lift_square (n : ℕ) (y : Fin (2 * n + 1) → ℤ)
    (_hy : ∀ i, y i ≠ 0 ∧ y i ≠ -1)
    (ht_inj : Function.Injective (fun i => y i * (y i + 1) / 2))
    (hR_ex : ∃ R : Polynomial ℚ, R.natDegree ≤ n ∧
      ∀ i, R.eval ((y i * (y i + 1) / 2 : ℤ) : ℚ) =
        (((2 * y i + 1) * (y i * (y i + 1) / 2) ^ n : ℤ) : ℚ)) :
    ∃ Q : Polynomial ℤ, Q.natDegree ≤ n ∧
      Q ^ 2 - X * (X - 1) ^ (2 * n) = ∏ i, (C ((2 * y i + 1) ^ 2) - X) := by
  obtain ⟨R, hRdeg, hReval⟩ := hR_ex
  let t : Fin (2 * n + 1) → ℤ := fun i => y i * (y i + 1) / 2
  let G : Polynomial ℤ := X ^ (2 * n) * (1 + 8 * X) - 8 * ∏ i : Fin (2 * n + 1), (X - C (t i))
  have hRsq : R ^ 2 = G.map (Int.castRingHom ℚ) := by
    let A : Polynomial ℚ := X ^ (2 * n) * (1 + 8 * X) - R ^ 2
    let B : Polynomial ℚ := 8 * ∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))
    have hGm : G.map (Int.castRingHom ℚ) = X ^ (2 * n) * (1 + 8 * X) - B := by
      dsimp [G, B]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_add, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.map_prod,
        Polynomial.map_C]
      rfl
    have hAB : A = B := by
      apply sub_eq_zero.mp
      have htQ_inj : Function.Injective (fun i : Fin (2 * n + 1) => (t i : ℚ)) :=
        fun i j hij => ht_inj (Int.cast_injective hij)
      have hA_deg : A.natDegree ≤ 2 * n + 1 := by
        dsimp [A]
        have h1 : (X ^ (2 * n) * (1 + 8 * X) : Polynomial ℚ).natDegree ≤ 2 * n + 1 := by
          calc
            (X ^ (2 * n) * (1 + 8 * X) : Polynomial ℚ).natDegree
                ≤ (X ^ (2 * n) : Polynomial ℚ).natDegree + (1 + 8 * X : Polynomial ℚ).natDegree :=
                  Polynomial.natDegree_mul_le
            _ ≤ 2 * n + 1 := by
                  rw [Polynomial.natDegree_X_pow]
                  have h18 : (1 + 8 * X : Polynomial ℚ).natDegree ≤ 1 := by
                    calc
                      (1 + 8 * X : Polynomial ℚ).natDegree
                          ≤ max (1 : Polynomial ℚ).natDegree (8 * X : Polynomial ℚ).natDegree :=
                            Polynomial.natDegree_add_le _ _
                      _ ≤ 1 := by
                            simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
                            calc
                              (8 * X : Polynomial ℚ).natDegree
                                  ≤ (8 : Polynomial ℚ).natDegree + (X : Polynomial ℚ).natDegree :=
                                    Polynomial.natDegree_mul_le
                              _ = 1 := by simp
                  omega
        have h2 : (R ^ 2).natDegree ≤ 2 * n := by
          calc
            (R ^ 2).natDegree ≤ 2 * R.natDegree := Polynomial.natDegree_pow_le
            _ ≤ 2 * n := by omega
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by omega))
      have hprod_monic : (∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
      have hprod_deg : (∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))).natDegree = 2 * n + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
        rw [Finset.sum_congr rfl (fun i _ => Polynomial.natDegree_X_sub_C (t i : ℚ))]
        simp
      have hB_deg : B.natDegree ≤ 2 * n + 1 := by
        dsimp [B]
        calc
          (8 * ∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))).natDegree
              ≤ (8 : Polynomial ℚ).natDegree + (∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))).natDegree :=
                Polynomial.natDegree_mul_le
          _ = 2 * n + 1 := by rw [hprod_deg]; simp
      have hA_top : A.coeff (2 * n + 1) = 8 := by
        dsimp [A]
        rw [Polynomial.coeff_sub]
        have hR0 : (R ^ 2).coeff (2 * n + 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          calc
            (R ^ 2).natDegree ≤ 2 * R.natDegree := Polynomial.natDegree_pow_le
            _ < 2 * n + 1 := by omega
        rw [hR0, sub_zero]
        have hsplit : (X ^ (2 * n) * (1 + 8 * X) : Polynomial ℚ) =
            X ^ (2 * n) + C (8 : ℚ) * X ^ (2 * n + 1) := by
          have h8 : C (8 : ℚ) = (8 : Polynomial ℚ) := map_ofNat C 8
          rw [h8]
          ring
        rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      have hB_top : B.coeff (2 * n + 1) = 8 := by
        dsimp [B]
        have h8 : (8 : Polynomial ℚ) = C (8 : ℚ) := (map_ofNat C 8).symm
        have hlc : (∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))).coeff (2 * n + 1) =
            (∏ i : Fin (2 * n + 1), (X - C (t i : ℚ))).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hprod_deg]
        rw [h8, Polynomial.coeff_C_mul, hlc, hprod_monic.leadingCoeff, mul_one]
      have hsub_lt : (A - B).natDegree < Fintype.card (Fin (2 * n + 1)) := by
        simp only [Fintype.card_fin]
        have hle : (A - B).natDegree ≤ 2 * n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hA_deg hB_deg)
        have hcoeff0 : (A - B).coeff (2 * n + 1) = 0 := by
          rw [Polynomial.coeff_sub, hA_top, hB_top, sub_self]
        by_cases htop : (A - B).natDegree = 2 * n + 1
        · by_cases hz : A - B = 0
          · simp [hz]
          · exfalso
            have hne : (A - B).coeff (2 * n + 1) ≠ 0 := by
              rw [← htop]
              exact Polynomial.leadingCoeff_ne_zero.mpr hz
            exact hne hcoeff0
        · omega
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (A - B) htQ_inj _ hsub_lt
      intro i
      rw [eval_sub]
      have hBi : B.eval (t i : ℚ) = 0 := by
        dsimp [B]
        rw [eval_mul, eval_prod]
        have hz : (∏ j : Fin (2 * n + 1), (X - C (t j : ℚ)).eval (t i : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        rw [hz, mul_zero]
      have hAi : A.eval (t i : ℚ) = 0 := by
        dsimp [A]
        rw [eval_sub, eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_mul, eval_ofNat,
          eval_X, eval_pow, hReval i]
        have h8i : (1 + 8 * (t i : ℚ)) = ((2 * y i + 1 : ℤ) : ℚ) ^ 2 := by
          have := eight_mul_tri_add_one (y i)
          exact_mod_cast (by dsimp [t]; omega : 1 + 8 * t i = (2 * y i + 1) ^ 2)
        rw [h8i]
        push_cast
        ring
      rw [hAi, hBi, sub_self]
    rw [hGm]
    have : X ^ (2 * n) * (1 + 8 * X) - R ^ 2 = B := hAB
    linear_combination -this
  obtain ⟨Rz, hRz_map⟩ := lift_poly_of_sq_map R G hRsq
  have hRz_deg : Rz.natDegree ≤ n := by
    have hnd : Rz.natDegree = R.natDegree := by
      rw [← hRz_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    omega
  have hRz_sq : Rz ^ 2 = G := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hRz_map, hRsq]
  let Ru : Polynomial ℤ := ∑ j ∈ Finset.range (n + 1), C (8 ^ (n - j) * Rz.coeff j) * X ^ j
  have hRu_deg : Ru.natDegree ≤ n := by
    dsimp [Ru]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun j hj => ?_⟩
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    calc
      (C (8 ^ (n - j) * Rz.coeff j) * X ^ j : Polynomial ℤ).natDegree
          ≤ (C (8 ^ (n - j) * Rz.coeff j) : Polynomial ℤ).natDegree + (X ^ j : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_mul_le
      _ = j := by rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      _ ≤ n := by omega
  have hRu_comp : Ru.comp (8 * X) = C (8 ^ n) * Rz := by
    dsimp [Ru]
    rw [Polynomial.sum_comp]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (C (8 ^ (n - j) * Rz.coeff j) * X ^ j : Polynomial ℤ).comp (8 * X) =
          C (8 ^ n) * (C (Rz.coeff j) * X ^ j) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow]
      have h8pow : (8 : Polynomial ℤ) ^ j = C (8 ^ j) := by simp
      rw [h8pow]
      calc
        C (8 ^ (n - j) * Rz.coeff j) * (C (8 ^ j) * X ^ j)
            = C (8 ^ (n - j) * 8 ^ j * Rz.coeff j) * X ^ j := by
                simp only [← mul_assoc, ← C_mul]; ring_nf
        _ = C (8 ^ n * Rz.coeff j) * X ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hjn]
        _ = C (8 ^ n) * (C (Rz.coeff j) * X ^ j) := by
                rw [C_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    exact (Polynomial.as_sum_range_C_mul_X_pow' Rz (by omega : Rz.natDegree < n + 1)).symm
  let Q : Polynomial ℤ := Ru.comp (X - 1)
  have hQ_deg : Q.natDegree ≤ n := by
    dsimp [Q]
    calc
      (Ru.comp (X - 1)).natDegree ≤ Ru.natDegree * (X - 1 : Polynomial ℤ).natDegree :=
        Polynomial.natDegree_comp_le
      _ = Ru.natDegree * 1 := by rw [← map_one C, Polynomial.natDegree_X_sub_C]
      _ ≤ n := by omega
  have hQ_comp : Q.comp (1 + 8 * X) = C (8 ^ n) * Rz := by
    dsimp [Q]
    rw [Polynomial.comp_assoc]
    have hsub : (X - 1 : Polynomial ℤ).comp (1 + 8 * X) = 8 * X := by
      simp only [sub_comp, X_comp, one_comp]
      ring
    rw [hsub, hRu_comp]
  refine ⟨Q, hQ_deg, ?_⟩
  apply comp_one_add_eight_X_inj
  rw [sub_comp, pow_comp, mul_comp, X_comp, pow_comp, sub_comp, X_comp, one_comp, hQ_comp]
  have h18sub : (1 + 8 * X - 1 : Polynomial ℤ) = 8 * X := by ring
  rw [h18sub, mul_pow, mul_pow]
  have h8pow2n : (8 : Polynomial ℤ) ^ (2 * n) = C (8 ^ (2 * n)) := by simp
  have hC8sq : (C ((8 : ℤ) ^ n)) ^ 2 = C (8 ^ (2 * n)) := by
    rw [← map_pow, ← pow_mul, Nat.mul_comm n 2]
  rw [h8pow2n, hC8sq, hRz_sq]
  dsimp [G]
  have hneg_prod : -(∏ i : Fin (2 * n + 1), (X - C (t i))) =
      ∏ i : Fin (2 * n + 1), (C (t i) - X) := by
    have h1 : ∏ i : Fin (2 * n + 1), (C (t i) - X) =
        ∏ i : Fin (2 * n + 1), (-1 : Polynomial ℤ) * (X - C (t i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hodd : (-1 : Polynomial ℤ) ^ (2 * n + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd]
    ring
  have hlhs : C (8 ^ (2 * n)) * (X ^ (2 * n) * (1 + 8 * X) - 8 * ∏ i : Fin (2 * n + 1), (X - C (t i))) -
      (1 + 8 * X) * (C (8 ^ (2 * n)) * X ^ (2 * n)) =
      C (8 ^ (2 * n + 1)) * ∏ i : Fin (2 * n + 1), (C (t i) - X) := by
    rw [← hneg_prod]
    have h8s : C ((8 : ℤ) ^ (2 * n + 1)) = C (8 ^ (2 * n)) * 8 := by
      rw [pow_succ, map_mul]
      simp
    rw [h8s]
    ring
  rw [hlhs, Polynomial.prod_comp]
  have h8prod : C ((8 : ℤ) ^ (2 * n + 1)) = ∏ _i : Fin (2 * n + 1), C (8 : ℤ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
  rw [h8prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, C_comp, X_comp]
  have h8i : (8 : ℤ) * t i = (2 * y i + 1) ^ 2 - 1 := by
    have := eight_mul_tri_add_one (y i)
    dsimp [t]
    omega
  rw [mul_sub, ← C_mul, h8i, map_sub, map_one]
  have h8c : C (8 : ℤ) * X = 8 * X := by simp
  rw [h8c]
  ring

end OMA.P_mo_503713_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1.H2 :=
  OMA.P_mo_503713_R1_H2_R1_H2.gauss_lift_square
