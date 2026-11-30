import OMAStatements.S_mo_484430

namespace MO484430Proof

open OMA.S_mo_484430 Polynomial

private noncomputable def polyOfVec {d : ℕ} : (Fin d → ℤ) →ₗ[ℤ] Polynomial ℤ where
  toFun v := ∑ i : Fin d, C (v i) * X ^ i.val
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, zsmul_eq_mul, eq_intCast, mul_assoc]

private lemma coeff_polyOfVec {d : ℕ} (v : Fin d → ℤ) (k : ℕ) :
    (polyOfVec v).coeff k = if hk : k < d then v ⟨k, hk⟩ else 0 := by
  simp only [polyOfVec, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul,
    coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hik
      have hne : k ≠ i.val := fun h => hik (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin d)) hmem
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ i.val := fun h => hk (h ▸ i.isLt)
    simp [hne]

private lemma polyOfVec_eq_of_dvd_sub {d : ℕ} {f : Polynomial ℤ} (_hf : f.Monic)
    (hdeg : f.natDegree = d) {u v : Fin d → ℤ} (hdvd : f ∣ polyOfVec u - polyOfVec v) :
    u = v := by
  let w : Polynomial ℤ := polyOfVec (u - v)
  have hw_eq : polyOfVec u - polyOfVec v = w := (map_sub polyOfVec u v).symm
  rw [hw_eq] at hdvd
  have hw0 : w = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlc : w.coeff w.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [coeff_polyOfVec] at hlc
    split_ifs at hlc with hlt
    · omega
    · exact hlc rfl
  ext i
  have hci : w.coeff i.val = 0 := by rw [hw0, coeff_zero]
  rw [coeff_polyOfVec, dif_pos i.isLt] at hci
  exact sub_eq_zero.mp hci

private lemma polyOfVec_modByMonic {d : ℕ} {f : Polynomial ℤ} (hf : f.Monic)
    (hdeg : f.natDegree = d) (g : Polynomial ℤ) :
    polyOfVec (fun i : Fin d => (g %ₘ f).coeff i.val) = g %ₘ f ∧ f ∣ g - g %ₘ f := by
  constructor
  · ext k
    rw [coeff_polyOfVec]
    split_ifs with hk
    · rfl
    · have hlt_deg : (g %ₘ f).degree < f.degree := Polynomial.degree_modByMonic_lt g hf
      have hfdeg : f.degree = (d : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hf.ne_zero, hdeg]
      have hdk : (d : WithBot ℕ) ≤ (k : WithBot ℕ) := Nat.cast_le.mpr (not_lt.mp hk)
      have hlt_k : (g %ₘ f).degree < (k : WithBot ℕ) := lt_of_lt_of_le (hfdeg ▸ hlt_deg) hdk
      exact (Polynomial.coeff_eq_zero_of_degree_lt hlt_k).symm
  · refine ⟨g /ₘ f, ?_⟩
    have h := Polynomial.modByMonic_add_div g f
    linear_combination -h

private lemma X_pow_sub_one_monic {n : ℕ} (hn : 0 < n) : (X ^ n - 1 : Polynomial ℤ).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) hn.ne'

private lemma X_pow_sub_one_natDegree {n : ℕ} : (X ^ n - 1 : Polynomial ℤ).natDegree = n := by
  simpa using Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := n) (r := (1 : ℤ))

private lemma jumpPolynomial_coeff_gt {r : ℕ} {S : Finset ℕ}
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) {k : ℕ} (hk : 2 * r < k) :
    (jumpPolynomial r S).coeff k = 0 := by
  simp only [jumpPolynomial, coeff_sub, finsetSum_coeff, coeff_add, coeff_X_pow,
    coeff_C_mul, mul_ite, mul_one, mul_zero]
  have h1 : ∑ j ∈ S, ((if k = r + j then (1 : ℤ) else 0) + if k = r - j then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjr := (hS j hj).2
    have hne1 : k ≠ r + j := by omega
    have hne2 : k ≠ r - j := by omega
    simp [hne1, hne2]
  have h2 : k ≠ r := by omega
  simp [h1, h2]

private lemma jumpPolynomial_coeff_top {r : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).coeff (2 * r) = 1 := by
  simp only [jumpPolynomial, coeff_sub, finsetSum_coeff, coeff_add, coeff_X_pow,
    coeff_C_mul, mul_ite, mul_one, mul_zero]
  have hne : 2 * r ≠ r := by omega
  rw [if_neg hne, sub_zero]
  rw [Finset.sum_eq_single r]
  · have h2r : 2 * r = r + r := by omega
    simp [h2r, hr.ne']
  · intro j hj hjr
    have hjr_le := (hS j hj).2
    have hne1 : 2 * r ≠ r + j := by omega
    have hne2 : 2 * r ≠ r - j := by omega
    simp [hne1, hne2]
  · intro hnot
    exact absurd hrS hnot

private lemma jumpPolynomial_monic_natDegree {r : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).Monic ∧ (jumpPolynomial r S).natDegree = 2 * r := by
  have htop := jumpPolynomial_coeff_top hr hrS hS
  have hdeg : (jumpPolynomial r S).natDegree = 2 * r := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [htop]; norm_num))
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact jumpPolynomial_coeff_gt hS hk
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop]

private lemma shift_mulVec_apply {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) (i : Fin n) :
    (shift n).mulVec v i =
      if i.val = 0 then v ⟨n - 1, by omega⟩ else v ⟨i.val - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, shift]
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · have hmod : ((n - 1) + 1) % n = 0 := by
        rw [Nat.sub_add_cancel hn, Nat.mod_self]
      simp [hi0, hmod]
    · intro j _ hj
      have hj_lt : j.val < n := j.isLt
      have hj_ne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
      have hmod : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hne : i.val ≠ (j.val + 1) % n := by rw [hi0, hmod]; omega
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)) hmem
  · rw [if_neg hi0]
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have h1 : (i.val - 1) + 1 = i.val := by omega
      have hmod : ((i.val - 1) + 1) % n = i.val := by
        rw [h1, Nat.mod_eq_of_lt i.isLt]
      simp [hmod]
    · intro j _ hj
      have hj_lt : j.val < n := j.isLt
      have hj_ne : j.val ≠ i.val - 1 := fun h => hj (Fin.ext h)
      have hne : i.val ≠ (j.val + 1) % n := by
        by_cases hjlast : j.val + 1 = n
        · rw [hjlast, Nat.mod_self]; exact hi0
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (⟨i.val - 1, by omega⟩ : Fin n)) hmem

private lemma shift_mulVec_polyOfVec {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) :
    (X ^ n - 1 : Polynomial ℤ) ∣ polyOfVec ((shift n).mulVec v) - X * polyOfVec v := by
  refine ⟨-C (v ⟨n - 1, by omega⟩), ?_⟩
  ext k
  rw [coeff_sub, ← map_neg, coeff_mul_C]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero, coeff_polyOfVec, dif_pos hn,
      shift_mulVec_apply hn v ⟨0, hn⟩]
    simp [coeff_X_pow, coeff_one, hn.ne', eq_comm]
  | succ k =>
    rw [coeff_X_mul, coeff_polyOfVec, coeff_polyOfVec]
    by_cases hkn : k + 1 < n
    · rw [dif_pos hkn, dif_pos (by omega : k < n), shift_mulVec_apply hn v ⟨k + 1, hkn⟩]
      have hk0' : (⟨k + 1, hkn⟩ : Fin n).val ≠ 0 := by simp
      rw [if_neg hk0']
      have hsub : (X ^ n - 1 : Polynomial ℤ).coeff (k + 1) = 0 := by
        simp [coeff_X_pow, coeff_one, hkn.ne]
      simp [hsub]
    · rw [dif_neg hkn]
      by_cases hkeq : k + 1 = n
      · have hk_eq : k = n - 1 := by omega
        subst hk_eq
        rw [dif_pos (by omega : n - 1 < n)]
        have hsub : (X ^ n - 1 : Polynomial ℤ).coeff (n - 1 + 1) = 1 := by
          have h1 : n - 1 + 1 = n := by omega
          rw [h1]
          simp [coeff_X_pow, coeff_one, hn.ne']
        simp [hsub]
      · rw [dif_neg (by omega : ¬ k < n)]
        have hsub : (X ^ n - 1 : Polynomial ℤ).coeff (k + 1) = 0 := by
          simp [coeff_X_pow, coeff_one, hkeq]
        simp [hsub]

private lemma shift_pow_mulVec_polyOfVec {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (v : Fin n → ℤ),
      (X ^ n - 1 : Polynomial ℤ) ∣ polyOfVec (((shift n) ^ k).mulVec v) - X ^ k * polyOfVec v
  | 0, v => by simp
  | k + 1, v => by
    have ih := shift_pow_mulVec_polyOfVec hn k v
    have hshift := shift_mulVec_polyOfVec hn (((shift n) ^ k).mulVec v)
    have hpow : ((shift n) ^ (k + 1)).mulVec v = (shift n).mulVec (((shift n) ^ k).mulVec v) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]
    have heq : polyOfVec ((shift n).mulVec (((shift n) ^ k).mulVec v)) - X ^ (k + 1) * polyOfVec v =
        (polyOfVec ((shift n).mulVec (((shift n) ^ k).mulVec v)) -
          X * polyOfVec (((shift n) ^ k).mulVec v)) +
        X * (polyOfVec (((shift n) ^ k).mulVec v) - X ^ k * polyOfVec v) := by
      rw [pow_succ']
      ring
    rw [heq]
    exact dvd_add hshift (dvd_mul_of_dvd_right ih X)

private noncomputable def lapPoly (n : ℕ) (S : Finset ℕ) : Polynomial ℤ :=
  C (2 * (S.card : ℤ)) - ∑ j ∈ S, (X ^ j + X ^ (n - j))

private lemma laplacian_mulVec_polyOfVec {n : ℕ} (hn : 0 < n) (S : Finset ℕ) (v : Fin n → ℤ) :
    (X ^ n - 1 : Polynomial ℤ) ∣ polyOfVec ((laplacian n S).mulVec v) - lapPoly n S * polyOfVec v := by
  have hmul : (laplacian n S).mulVec v =
      (2 * (S.card : ℤ)) • v - ∑ j ∈ S, (((shift n) ^ j).mulVec v + ((shift n) ^ (n - j)).mulVec v) := by
    simp only [laplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.sum_mulVec, Matrix.add_mulVec]
  rw [hmul, map_sub, map_smul, map_sum]
  have hsum_poly :
      (∑ j ∈ S, polyOfVec (((shift n) ^ j).mulVec v + ((shift n) ^ (n - j)).mulVec v)) =
        ∑ j ∈ S, (polyOfVec (((shift n) ^ j).mulVec v) + polyOfVec (((shift n) ^ (n - j)).mulVec v)) := by
    refine Finset.sum_congr rfl fun j _ => map_add _ _ _
  rw [hsum_poly]
  have hdiff :
      ((2 * (S.card : ℤ)) • polyOfVec v -
        ∑ j ∈ S, (polyOfVec (((shift n) ^ j).mulVec v) + polyOfVec (((shift n) ^ (n - j)).mulVec v))) -
        lapPoly n S * polyOfVec v =
      -∑ j ∈ S, ((polyOfVec (((shift n) ^ j).mulVec v) - X ^ j * polyOfVec v) +
        (polyOfVec (((shift n) ^ (n - j)).mulVec v) - X ^ (n - j) * polyOfVec v)) := by
    simp only [lapPoly, sub_mul, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, eq_intCast]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdiff, dvd_neg]
  refine Finset.dvd_sum fun j _ => ?_
  exact dvd_add (shift_pow_mulVec_polyOfVec hn j v) (shift_pow_mulVec_polyOfVec hn (n - j) v)

private lemma X_pow_r_mul_lapPoly_add_jump {n r : ℕ} {S : Finset ℕ}
    (h2rn : 2 * r < n) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (X ^ n - 1 : Polynomial ℤ) ∣ X ^ r * lapPoly n S + jumpPolynomial r S := by
  refine ⟨-(∑ j ∈ S, X ^ (r - j)), ?_⟩
  simp only [lapPoly, jumpPolynomial, mul_sub, Finset.mul_sum, mul_add]
  have hpow_sum : (∑ j ∈ S, ((X : Polynomial ℤ) ^ r * X ^ j + X ^ r * X ^ (n - j))) =
      ∑ j ∈ S, (X ^ (r + j) + X ^ (r + (n - j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add, ← pow_add]
  rw [hpow_sum]
  have h1 : X ^ r * C (2 * (S.card : ℤ)) - ∑ j ∈ S, (X ^ (r + j) + X ^ (r + (n - j))) +
      ((∑ j ∈ S, (X ^ (r + j) + X ^ (r - j))) - C (2 * (S.card : ℤ)) * X ^ r) =
      ∑ j ∈ S, (X ^ (r - j) - X ^ (r + (n - j))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have h2 : ∑ j ∈ S, (X ^ (r - j) - X ^ (r + (n - j))) =
      (X ^ n - (1 : Polynomial ℤ)) * -(∑ j ∈ S, X ^ (r - j)) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := (hS j hj).2
    have hexp : r + (n - j) = (r - j) + n := by omega
    rw [hexp, pow_add]
    ring
  rw [h1, h2]

private lemma lapPoly_mem_ideal {n r : ℕ} {S : Finset ℕ}
    (h2rn : 2 * r < n) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    lapPoly n S ∈ Ideal.span ({X ^ n - 1, jumpPolynomial r S} : Set (Polynomial ℤ)) := by
  rw [Ideal.mem_span_pair]
  rcases X_pow_r_mul_lapPoly_add_jump h2rn hS with ⟨q, hq⟩
  refine ⟨X ^ (n - r) * q - lapPoly n S, -X ^ (n - r), ?_⟩
  have hexp : X ^ (n - r) * X ^ r = (X : Polynomial ℤ) ^ n := by
    rw [← pow_add]
    congr 1
    omega
  linear_combination -X ^ (n - r) * hq + lapPoly n S * hexp

private lemma recurrenceMatrix_mulVec_apply {r : ℕ} (S : Finset ℕ) (hr : 0 < r)
    (v : Fin (2 * r) → ℤ) (i : Fin (2 * r)) :
    (recurrenceMatrix r S).mulVec v i =
      -(jumpPolynomial r S).coeff i.val * v ⟨2 * r - 1, by omega⟩ +
        if hi0 : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, recurrenceMatrix]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨2 * r - 1, by omega⟩ : Fin (2 * r)))]
  have hlast : (if (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val + 1 = 2 * r then
      -(jumpPolynomial r S).coeff i.val
    else if i.val = (⟨2 * r - 1, by omega⟩ : Fin (2 * r)).val + 1 then 1 else 0) *
      v ⟨2 * r - 1, by omega⟩ =
      -(jumpPolynomial r S).coeff i.val * v ⟨2 * r - 1, by omega⟩ := by
    have h1 : (2 * r - 1) + 1 = 2 * r := by omega
    simp [h1]
  rw [hlast]
  congr 1
  by_cases hi0 : i.val = 0
  · rw [dif_pos hi0]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_ne : j.val + 1 ≠ 2 * r := by
      have := (Finset.mem_erase.mp hj).1
      have hjlt : j.val < 2 * r := j.isLt
      intro heq
      apply this
      exact Fin.ext (by dsimp; omega)
    have hi_ne : i.val ≠ j.val + 1 := by omega
    simp [hj_ne, hi_ne]
  · rw [dif_neg hi0]
    have hm_mem : (⟨i.val - 1, by omega⟩ : Fin (2 * r)) ∈
        (Finset.univ : Finset (Fin (2 * r))).erase ⟨2 * r - 1, by omega⟩ := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval := congr_arg Fin.val heq
      dsimp at hval
      have := i.isLt
      omega
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have hj_ne : (i.val - 1) + 1 ≠ 2 * r := by have := i.isLt; omega
      have hi_eq : i.val = (i.val - 1) + 1 := by omega
      rw [if_neg hj_ne, if_pos hi_eq, one_mul]
    · intro j hj hjm
      have hj_ne : j.val + 1 ≠ 2 * r := by
        have := (Finset.mem_erase.mp hj).1
        have hjlt : j.val < 2 * r := j.isLt
        intro heq
        apply this
        exact Fin.ext (by dsimp; omega)
      have hi_ne : i.val ≠ j.val + 1 := by
        intro heq
        apply hjm
        exact Fin.ext (by dsimp; omega)
      simp [hj_ne, hi_ne]
    · intro hnot; exact absurd hm_mem hnot

private lemma recurrenceMatrix_mulVec_polyOfVec {r : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (v : Fin (2 * r) → ℤ) :
    jumpPolynomial r S ∣ polyOfVec ((recurrenceMatrix r S).mulVec v) - X * polyOfVec v := by
  refine ⟨-C (v ⟨2 * r - 1, by omega⟩), ?_⟩
  ext k
  rw [coeff_sub, ← map_neg, coeff_mul_C]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero, coeff_polyOfVec, dif_pos (by omega : 0 < 2 * r),
      recurrenceMatrix_mulVec_apply S hr v ⟨0, by omega⟩]
    simp
  | succ k =>
    rw [coeff_X_mul, coeff_polyOfVec, coeff_polyOfVec]
    by_cases hk_lt : k + 1 < 2 * r
    · rw [dif_pos hk_lt, dif_pos (by omega : k < 2 * r),
        recurrenceMatrix_mulVec_apply S hr v ⟨k + 1, hk_lt⟩]
      have hk0' : (⟨k + 1, hk_lt⟩ : Fin (2 * r)).val ≠ 0 := by simp
      rw [dif_neg hk0']
      have hfin : (⟨(⟨k + 1, hk_lt⟩ : Fin (2 * r)).val - 1, by omega⟩ : Fin (2 * r)) =
          ⟨k, by omega⟩ := Fin.ext (by dsimp)
      rw [hfin]
      ring
    · rw [dif_neg hk_lt]
      by_cases hkeq : k + 1 = 2 * r
      · have hk_eq : k = 2 * r - 1 := by omega
        subst hk_eq
        rw [dif_pos (by omega : 2 * r - 1 < 2 * r)]
        have htop : (jumpPolynomial r S).coeff (2 * r - 1 + 1) = 1 := by
          have h1 : 2 * r - 1 + 1 = 2 * r := by omega
          rw [h1, jumpPolynomial_coeff_top hr hrS hS]
        rw [htop]
        ring
      · rw [dif_neg (by omega : ¬ k < 2 * r)]
        rw [jumpPolynomial_coeff_gt hS (by omega)]
        ring

private lemma recurrenceMatrix_pow_mulVec_polyOfVec {r : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    ∀ (m : ℕ) (v : Fin (2 * r) → ℤ),
      jumpPolynomial r S ∣ polyOfVec (((recurrenceMatrix r S) ^ m).mulVec v) - X ^ m * polyOfVec v
  | 0, v => by simp
  | m + 1, v => by
    have ih := recurrenceMatrix_pow_mulVec_polyOfVec hr hrS hS m v
    have hstep := recurrenceMatrix_mulVec_polyOfVec hr hrS hS (((recurrenceMatrix r S) ^ m).mulVec v)
    have hpow : ((recurrenceMatrix r S) ^ (m + 1)).mulVec v =
        (recurrenceMatrix r S).mulVec (((recurrenceMatrix r S) ^ m).mulVec v) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]
    have heq : polyOfVec ((recurrenceMatrix r S).mulVec (((recurrenceMatrix r S) ^ m).mulVec v)) -
          X ^ (m + 1) * polyOfVec v =
        (polyOfVec ((recurrenceMatrix r S).mulVec (((recurrenceMatrix r S) ^ m).mulVec v)) -
          X * polyOfVec (((recurrenceMatrix r S) ^ m).mulVec v)) +
        X * (polyOfVec (((recurrenceMatrix r S) ^ m).mulVec v) - X ^ m * polyOfVec v) := by
      rw [pow_succ']
      ring
    rw [heq]
    exact dvd_add hstep (dvd_mul_of_dvd_right ih X)

private lemma recurrenceMatrix_pow_sub_one_mulVec_polyOfVec {n r : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (v : Fin (2 * r) → ℤ) :
    jumpPolynomial r S ∣
      polyOfVec (((recurrenceMatrix r S) ^ n - 1).mulVec v) - (X ^ n - 1) * polyOfVec v := by
  have hpow := recurrenceMatrix_pow_mulVec_polyOfVec hr hrS hS n v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
  have heq : (polyOfVec (((recurrenceMatrix r S) ^ n).mulVec v) - polyOfVec v) -
        (X ^ n - 1) * polyOfVec v =
      polyOfVec (((recurrenceMatrix r S) ^ n).mulVec v) - X ^ n * polyOfVec v := by ring
  rw [heq]
  exact hpow

private lemma cokernel_laplacian_equiv_recurrence {n r : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (h2rn : 2 * r < n) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Nonempty (Cokernel (laplacian n S) ≃ₗ[ℤ] Cokernel ((recurrenceMatrix r S) ^ n - 1)) := by
  have hn : 0 < n := by omega
  let Xn1 : Polynomial ℤ := X ^ n - 1
  let P : Polynomial ℤ := jumpPolynomial r S
  have hXn1_monic : Xn1.Monic := X_pow_sub_one_monic hn
  have hXn1_deg : Xn1.natDegree = n := X_pow_sub_one_natDegree
  have hP_pair := jumpPolynomial_monic_natDegree hr hrS hS
  have hP_monic : P.Monic := hP_pair.1
  have hP_deg : P.natDegree = 2 * r := hP_pair.2
  let I : Ideal (Polynomial ℤ) := Ideal.span {Xn1, P}
  let I_Z : Submodule ℤ (Polynomial ℤ) := I.restrictScalars ℤ
  let Q := Polynomial ℤ ⧸ I_Z
  have hXn1_mem : Xn1 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hP_mem : P ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hL_mem : lapPoly n S ∈ I := lapPoly_mem_ideal h2rn hS
  let Φ₁ : (Fin n → ℤ) →ₗ[ℤ] Q := I_Z.mkQ.comp polyOfVec
  have hΦ₁_surj : Function.Surjective Φ₁ := by
    intro y
    rcases I_Z.mkQ_surjective y with ⟨g, rfl⟩
    let v : Fin n → ℤ := fun i => (g %ₘ Xn1).coeff i.val
    refine ⟨v, ?_⟩
    have hmod := polyOfVec_modByMonic hXn1_monic hXn1_deg g
    change I_Z.mkQ (polyOfVec v) = I_Z.mkQ g
    rw [hmod.1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    show g %ₘ Xn1 - g ∈ I
    rcases hmod.2 with ⟨q, hq⟩
    have heq : g %ₘ Xn1 - g = -(Xn1 * q) := by linear_combination -hq
    rw [heq]
    exact I.neg_mem (I.mul_mem_right q hXn1_mem)
  have hΦ₁_ker : LinearMap.ker Φ₁ = LinearMap.range (laplacian n S).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker]
    simp only [Φ₁, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    change polyOfVec v ∈ I ↔ ∃ u, (laplacian n S).mulVec u = v
    constructor
    · intro hvI
      rw [Ideal.mem_span_pair] at hvI
      rcases hvI with ⟨a, b, hab⟩
      let w : Polynomial ℤ := (-X ^ r * b) %ₘ Xn1
      let u : Fin n → ℤ := fun i => w.coeff i.val
      refine ⟨u, ?_⟩
      have hmod := polyOfVec_modByMonic hXn1_monic hXn1_deg (-X ^ r * b)
      have hu_eq : polyOfVec u = w := hmod.1
      have hlap := laplacian_mulVec_polyOfVec hn S u
      have hXrLP := X_pow_r_mul_lapPoly_add_jump h2rn hS
      have hcomb : Xn1 ∣ (lapPoly n S * w + X ^ r * lapPoly n S * b) := by
        have : lapPoly n S * w + X ^ r * lapPoly n S * b = lapPoly n S * (w - (-X ^ r * b)) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right (by rcases hmod.2 with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩) _
      have hbP : Xn1 ∣ (lapPoly n S * w - b * P) := by
        have : lapPoly n S * w - b * P =
            (lapPoly n S * w + X ^ r * lapPoly n S * b) - b * (X ^ r * lapPoly n S + P) := by ring
        rw [this]
        exact dvd_sub hcomb (dvd_mul_of_dvd_right hXrLP b)
      have hsub_dvd : Xn1 ∣ polyOfVec ((laplacian n S).mulVec u) - polyOfVec v := by
        have : polyOfVec ((laplacian n S).mulVec u) - polyOfVec v =
            (polyOfVec ((laplacian n S).mulVec u) - lapPoly n S * polyOfVec u) +
              (lapPoly n S * w - b * P) - a * Xn1 := by
          rw [hu_eq, ← hab]
          ring
        rw [this]
        exact dvd_sub (dvd_add hlap hbP) (dvd_mul_left Xn1 a)
      exact polyOfVec_eq_of_dvd_sub hXn1_monic hXn1_deg hsub_dvd
    · rintro ⟨u, rfl⟩
      rcases laplacian_mulVec_polyOfVec hn S u with ⟨q, hq⟩
      have heq : polyOfVec ((laplacian n S).mulVec u) =
          lapPoly n S * polyOfVec u + Xn1 * q := by linear_combination hq
      rw [heq]
      exact I.add_mem (I.mul_mem_right _ hL_mem) (I.mul_mem_right _ hXn1_mem)
  let e₁ : Cokernel (laplacian n S) ≃ₗ[ℤ] Q :=
    (Submodule.quotEquivOfEq _ _ hΦ₁_ker.symm).trans (LinearMap.quotKerEquivOfSurjective Φ₁ hΦ₁_surj)
  let Φ₂ : (Fin (2 * r) → ℤ) →ₗ[ℤ] Q := I_Z.mkQ.comp polyOfVec
  have hΦ₂_surj : Function.Surjective Φ₂ := by
    intro y
    rcases I_Z.mkQ_surjective y with ⟨g, rfl⟩
    let v : Fin (2 * r) → ℤ := fun i => (g %ₘ P).coeff i.val
    refine ⟨v, ?_⟩
    have hmod := polyOfVec_modByMonic hP_monic hP_deg g
    change I_Z.mkQ (polyOfVec v) = I_Z.mkQ g
    rw [hmod.1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    show g %ₘ P - g ∈ I
    rcases hmod.2 with ⟨q, hq⟩
    have heq : g %ₘ P - g = -(P * q) := by linear_combination -hq
    rw [heq]
    exact I.neg_mem (I.mul_mem_right q hP_mem)
  have hΦ₂_ker : LinearMap.ker Φ₂ = LinearMap.range ((recurrenceMatrix r S) ^ n - 1).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker]
    simp only [Φ₂, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    change polyOfVec v ∈ I ↔ ∃ u, ((recurrenceMatrix r S) ^ n - 1).mulVec u = v
    constructor
    · intro hvI
      rw [Ideal.mem_span_pair] at hvI
      rcases hvI with ⟨a, b, hab⟩
      let w : Polynomial ℤ := a %ₘ P
      let u : Fin (2 * r) → ℤ := fun i => w.coeff i.val
      refine ⟨u, ?_⟩
      have hmod := polyOfVec_modByMonic hP_monic hP_deg a
      have hu_eq : polyOfVec u = w := hmod.1
      have hrec := recurrenceMatrix_pow_sub_one_mulVec_polyOfVec (n := n) hr hrS hS u
      have hwa : P ∣ Xn1 * (w - a) := by
        rcases hmod.2 with ⟨q, hq⟩
        exact ⟨-(Xn1 * q), by linear_combination -Xn1 * hq⟩
      have hsub_dvd : P ∣ polyOfVec (((recurrenceMatrix r S) ^ n - 1).mulVec u) - polyOfVec v := by
        have : polyOfVec (((recurrenceMatrix r S) ^ n - 1).mulVec u) - polyOfVec v =
            (polyOfVec (((recurrenceMatrix r S) ^ n - 1).mulVec u) - Xn1 * polyOfVec u) +
              Xn1 * (w - a) - b * P := by
          rw [hu_eq, ← hab]
          ring
        rw [this]
        exact dvd_sub (dvd_add hrec hwa) (dvd_mul_left P b)
      exact polyOfVec_eq_of_dvd_sub hP_monic hP_deg hsub_dvd
    · rintro ⟨u, rfl⟩
      rcases recurrenceMatrix_pow_sub_one_mulVec_polyOfVec (n := n) hr hrS hS u with ⟨q, hq⟩
      have heq : polyOfVec (((recurrenceMatrix r S) ^ n - 1).mulVec u) =
          Xn1 * polyOfVec u + P * q := by linear_combination hq
      rw [heq]
      exact I.add_mem (I.mul_mem_right _ hXn1_mem) (I.mul_mem_right _ hP_mem)
  let e₂ : Cokernel ((recurrenceMatrix r S) ^ n - 1) ≃ₗ[ℤ] Q :=
    (Submodule.quotEquivOfEq _ _ hΦ₂_ker.symm).trans (LinearMap.quotKerEquivOfSurjective Φ₂ hΦ₂_surj)
  exact ⟨e₁.trans e₂.symm⟩

private lemma recurrence_cycle_entries :
    recurrenceMatrix 1 {1} 0 0 = 0 ∧
    recurrenceMatrix 1 {1} 0 1 = -1 ∧
    recurrenceMatrix 1 {1} 1 0 = 1 ∧
    recurrenceMatrix 1 {1} 1 1 = 2 := by
  have hj : jumpPolynomial 1 {1} = (X ^ 2 + 1) - C 2 * X := by
    simp [jumpPolynomial]
  have hc0 : (jumpPolynomial 1 {1}).coeff 0 = 1 := by rw [hj]; simp
  have hc1 : (jumpPolynomial 1 {1}).coeff 1 = -2 := by rw [hj]; simp [coeff_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [recurrenceMatrix, hc0, hc1]

private lemma sum_fin_two_mul_one {α : Type*} [AddCommMonoid α] (f : Fin (2 * 1) → α) :
    ∑ i : Fin (2 * 1), f i = f 0 + f 1 := Fin.sum_univ_two f

private lemma recurrence_cycle_pow : ∀ m : ℕ,
    ((recurrenceMatrix 1 {1}) ^ m) 0 0 = 1 - (m : ℤ) ∧
    ((recurrenceMatrix 1 {1}) ^ m) 0 1 = -(m : ℤ) ∧
    ((recurrenceMatrix 1 {1}) ^ m) 1 0 = (m : ℤ) ∧
    ((recurrenceMatrix 1 {1}) ^ m) 1 1 = 1 + (m : ℤ)
  | 0 => by simp
  | m + 1 => by
    have ih := recurrence_cycle_pow m
    have hc := recurrence_cycle_entries
    rw [pow_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, sum_fin_two_mul_one]
      rw [ih.1, ih.2.1, hc.1, hc.2.2.1]
      push_cast; ring
    · simp only [Matrix.mul_apply, sum_fin_two_mul_one]
      rw [ih.1, ih.2.1, hc.2.1, hc.2.2.2]
      push_cast; ring
    · simp only [Matrix.mul_apply, sum_fin_two_mul_one]
      rw [ih.2.2.1, ih.2.2.2, hc.1, hc.2.2.1]
      push_cast; ring
    · simp only [Matrix.mul_apply, sum_fin_two_mul_one]
      rw [ih.2.2.1, ih.2.2.2, hc.2.1, hc.2.2.2]
      push_cast; ring

private lemma cokernel_cycle_equiv (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (Cokernel (laplacian n {1}) ≃ₗ[ℤ] (ℤ × ZMod n)) := by
  have h1 : Nonempty (Cokernel (laplacian n {1}) ≃ₗ[ℤ] Cokernel ((recurrenceMatrix 1 {1}) ^ n - 1)) :=
    cokernel_laplacian_equiv_recurrence (by norm_num) (by omega) (Finset.mem_singleton_self 1)
      fun j hj => by rw [Finset.mem_singleton.mp hj]; norm_num
  rcases h1 with ⟨e1⟩
  let ψ : (Fin 2 → ℤ) →ₗ[ℤ] (ℤ × ZMod n) :=
    { toFun := fun v => (v 0 + v 1, (v 1 : ZMod n))
      map_add' := fun u v => by ext <;> simp [add_assoc, add_left_comm, add_comm]
      map_smul' := fun c v => by ext <;> simp [mul_add] }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨a, b⟩
    rcases ZMod.intCast_surjective b with ⟨b', hb'⟩
    refine ⟨![a - b', b'], ?_⟩
    ext <;> simp [ψ, hb']
  have hpow := recurrence_cycle_pow n
  have hmul_eq : ∀ (u : Fin (2 * 1) → ℤ),
      ((recurrenceMatrix 1 {1}) ^ n - 1).mulVec u 0 = -(n : ℤ) * (u 0 + u 1) ∧
      ((recurrenceMatrix 1 {1}) ^ n - 1).mulVec u 1 = (n : ℤ) * (u 0 + u 1) := by
    intro u
    constructor
    · simp only [Matrix.mulVec, dotProduct, sum_fin_two_mul_one, Matrix.sub_apply]
      have h00 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) 0 0 = 1 := Matrix.one_apply_eq 0
      have h01 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) 0 1 = 0 :=
        Matrix.one_apply_ne (by decide : (0 : Fin (2 * 1)) ≠ 1)
      rw [hpow.1, hpow.2.1, h00, h01]
      ring
    · simp only [Matrix.mulVec, dotProduct, sum_fin_two_mul_one, Matrix.sub_apply]
      have h10 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) 1 0 = 0 :=
        Matrix.one_apply_ne (by decide : (1 : Fin (2 * 1)) ≠ 0)
      have h11 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ) 1 1 = 1 := Matrix.one_apply_eq 1
      rw [hpow.2.2.1, hpow.2.2.2, h10, h11]
      ring
  have hψ_ker : LinearMap.ker ψ = LinearMap.range ((recurrenceMatrix 1 {1}) ^ n - 1).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      have hv01 : v 0 + v 1 = 0 := congr_arg Prod.fst hv
      have hv1z : (v 1 : ZMod n) = 0 := congr_arg Prod.snd hv
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hv1z
      rcases hv1z with ⟨k, hk⟩
      refine ⟨![k, 0], ?_⟩
      ext i
      rw [Matrix.mulVecLin_apply]
      fin_cases i
      · change ((recurrenceMatrix 1 {1}) ^ n - 1).mulVec ![k, 0] 0 = v 0
        rw [(hmul_eq ![k, 0]).1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hmul : -↑n * (k + 0) = -(v 1) := by rw [hk]; ring
        linarith
      · change ((recurrenceMatrix 1 {1}) ^ n - 1).mulVec ![k, 0] 1 = v 1
        rw [(hmul_eq ![k, 0]).2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk]
        ring
    · rintro ⟨u, rfl⟩
      have hu := hmul_eq u
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      ext
      · simp [hu.1, hu.2]
      · simp [hu.2]
  let e2 : Cokernel ((recurrenceMatrix 1 {1}) ^ n - 1) ≃ₗ[ℤ] (ℤ × ZMod n) :=
    (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  exact ⟨e1.trans e2⟩

end MO484430Proof

theorem OMA.solution : type_of% @OMA.S_mo_484430.main := by
  refine ⟨?_, ?_⟩
  · intro n r S hr h2rn hrS hS
    exact MO484430Proof.cokernel_laplacian_equiv_recurrence hr h2rn hrS hS
  · intro n hn
    exact MO484430Proof.cokernel_cycle_equiv n hn
