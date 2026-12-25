import OMAStatements.S_mo_151845

open OMA.S_mo_151845
open scoped Matrix BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_151845.main := by
  constructor
  · intro I K _ _ _ i0 S Sinv hSS hSinvS hnz
    have hdiag : ∀ i j m : I,
        (∑ k : I, verlindeCoeff i0 S Sinv i j k * S k m) =
        S i m * S j m * (S i0 m)⁻¹ := by
      intro i j m
      calc ∑ k : I, verlindeCoeff i0 S Sinv i j k * S k m
          = ∑ k : I, ∑ t : I, S i t * S j t * Sinv t k * (S i0 t)⁻¹ * S k m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [verlindeCoeff, Finset.sum_mul]
        _ = ∑ t : I, ∑ k : I, S i t * S j t * (S i0 t)⁻¹ * (Sinv t k * S k m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ t : I, S i t * S j t * (S i0 t)⁻¹ * (∑ k : I, Sinv t k * S k m) := by
            refine Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]
        _ = ∑ t : I, S i t * S j t * (S i0 t)⁻¹ * (if t = m then (1 : K) else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have h := congr_fun (congr_fun hSinvS t) m
            simp only [Matrix.mul_apply, Matrix.one_apply] at h
            rw [h]
        _ = S i m * S j m * (S i0 m)⁻¹ := by
            simp [mul_ite]
    have hcomm : ∀ i j k : I, verlindeCoeff i0 S Sinv i j k = verlindeCoeff i0 S Sinv j i k := by
      intro i j k
      simp only [verlindeCoeff]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hunit_l : ∀ j k : I, verlindeCoeff i0 S Sinv i0 j k = if j = k then 1 else 0 := by
      intro j k
      simp only [verlindeCoeff]
      have h : ∑ m : I, S i0 m * S j m * Sinv m k * (S i0 m)⁻¹ =
          ∑ m : I, S j m * Sinv m k := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm := hnz m
        field_simp [hm]
      rw [h]
      have := congr_fun (congr_fun hSS j) k
      simpa only [Matrix.mul_apply, Matrix.one_apply] using this
    have hunit_r : ∀ i k : I, verlindeCoeff i0 S Sinv i i0 k = if i = k then 1 else 0 := by
      intro i k
      rw [hcomm i i0 k]
      exact hunit_l i k
    have hassoc : ∀ i j k l : I,
        (∑ r : I, verlindeCoeff i0 S Sinv i j r * verlindeCoeff i0 S Sinv r k l) =
        (∑ r : I, verlindeCoeff i0 S Sinv j k r * verlindeCoeff i0 S Sinv i r l) := by
      intro i j k l
      have hlhs : (∑ r : I, verlindeCoeff i0 S Sinv i j r * verlindeCoeff i0 S Sinv r k l) =
          ∑ m : I, S i m * S j m * S k m * Sinv m l * (S i0 m)⁻¹ * (S i0 m)⁻¹ := by
        calc ∑ r : I, verlindeCoeff i0 S Sinv i j r * verlindeCoeff i0 S Sinv r k l
            = ∑ r : I, ∑ m : I,
                verlindeCoeff i0 S Sinv i j r * (S r m * S k m * Sinv m l * (S i0 m)⁻¹) := by
              refine Finset.sum_congr rfl fun r _ => by simp only [verlindeCoeff, Finset.mul_sum]
          _ = ∑ m : I,
                (∑ r : I, verlindeCoeff i0 S Sinv i j r * S r m) *
                  (S k m * Sinv m l * (S i0 m)⁻¹) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ m : I, S i m * S j m * S k m * Sinv m l * (S i0 m)⁻¹ * (S i0 m)⁻¹ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hdiag i j m]; ring
      have hrhs : (∑ r : I, verlindeCoeff i0 S Sinv j k r * verlindeCoeff i0 S Sinv i r l) =
          ∑ m : I, S i m * S j m * S k m * Sinv m l * (S i0 m)⁻¹ * (S i0 m)⁻¹ := by
        calc ∑ r : I, verlindeCoeff i0 S Sinv j k r * verlindeCoeff i0 S Sinv i r l
            = ∑ r : I, ∑ m : I,
                verlindeCoeff i0 S Sinv j k r * (S i m * S r m * Sinv m l * (S i0 m)⁻¹) := by
              refine Finset.sum_congr rfl fun r _ => by simp only [verlindeCoeff, Finset.mul_sum]
          _ = ∑ m : I,
                (∑ r : I, verlindeCoeff i0 S Sinv j k r * S r m) *
                  (S i m * Sinv m l * (S i0 m)⁻¹) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ m : I, S i m * S j m * S k m * Sinv m l * (S i0 m)⁻¹ * (S i0 m)⁻¹ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [hdiag j k m]; ring
      rw [hlhs, hrhs]
    have hchar : ∀ i j m : I,
        (∑ k : I, verlindeCoeff i0 S Sinv i j k * (S k m * (S i0 m)⁻¹)) =
        (S i m * (S i0 m)⁻¹) * (S j m * (S i0 m)⁻¹) := by
      intro i j m
      calc ∑ k : I, verlindeCoeff i0 S Sinv i j k * (S k m * (S i0 m)⁻¹)
          = (∑ k : I, verlindeCoeff i0 S Sinv i j k * S k m) * (S i0 m)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (S i m * S j m * (S i0 m)⁻¹) * (S i0 m)⁻¹ := by rw [hdiag i j m]
        _ = (S i m * (S i0 m)⁻¹) * (S j m * (S i0 m)⁻¹) := by ring
    exact ⟨hcomm, hunit_l, hunit_r, hassoc, hchar⟩
  · intro K _ r i hr hr2 hi2
    have h2ne : (2 : K) ≠ 0 := by
      intro h0
      exact hr (eq_zero_of_pow_eq_zero (hr2.trans h0))
    have hz2 : ((1 + i) * r⁻¹) ^ 2 = i := by
      field_simp [hr]
      have h1 : (1 + i) ^ 2 = 2 * i := by linear_combination hi2
      rw [h1, hr2]
      ring
    have hz8 : ((1 + i) * r⁻¹) ^ 8 = 1 := by
      calc ((1 + i) * r⁻¹) ^ 8
          = (((1 + i) * r⁻¹) ^ 2) ^ 4 := by ring
        _ = i ^ 4 := by rw [hz2]
        _ = (i ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hi2]
        _ = 1 := by ring
    have hSS : !![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] = (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.head_cons,
          Matrix.head_fin_const, Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, zero_ne_one, one_ne_zero]
      · field_simp [hr]; linear_combination -hr2
      · field_simp [hr]; ring
      · field_simp [hr]; ring
      · field_simp [hr]; linear_combination -hr2
    have hS4 : (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![r⁻¹, r⁻¹; r⁻¹, -r⁻¹]) *
        !![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] = (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [hSS, one_mul, hSS]
    have hST3 : (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![1, 0; 0, i]) *
        (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![1, 0; 0, i]) *
        (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![1, 0; 0, i]) =
        ((1 + i) * r⁻¹) • (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![r⁻¹, r⁻¹; r⁻¹, -r⁻¹]) := by
      rw [hSS]
      have hST2 : (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![1, 0; 0, i]) *
          (!![r⁻¹, r⁻¹; r⁻¹, -r⁻¹] * !![1, 0; 0, i]) =
          !![r⁻¹ * r⁻¹ * (1 + i), r⁻¹ * r⁻¹ * (1 + i);
             r⁻¹ * r⁻¹ * (1 - i), r⁻¹ * r⁻¹ * (-1 + i)] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · ring
        · linear_combination -(r⁻¹ * r⁻¹) * hi2
        · ring
        · linear_combination (r⁻¹ * r⁻¹) * hi2
      rw [hST2]
      have h2r : (2 : K) * (r⁻¹ * r⁻¹) = 1 := by
        field_simp [hr]; linear_combination -hr2
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
        try ring
      · field_simp [hr]; linear_combination -(1 + i) * hr2
      · field_simp [hr]; linear_combination -(1 + i) * hr2 - 2 * hi2
    have hT4 : (!![1, 0; 0, i] * !![1, 0; 0, i]) * !![1, 0; 0, i] * !![1, 0; 0, i] =
        (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      calc i * i * i * i = (i ^ 2) * (i ^ 2) := by ring
        _ = (-1) * (-1) := by rw [hi2]
        _ = 1 := by ring
    exact ⟨hz2, hz8, hSS, hS4, hST3, hT4⟩
