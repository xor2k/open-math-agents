import OMAStatements.S_mo_82424
import Mathlib

open Matrix OMA.S_mo_82424

namespace OMA_Helpers

variable {K : Type*} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

lemma diag (v : Valuation K Γ) (i : Matrix (Fin 2) (Fin 2) K) (h : Iwahori v i) :
    v (i 0 0) = 1 ∧ v (i 1 1) = 1 := by
  obtain ⟨hd, h00, h01, h10, h11⟩ := h
  rw [Matrix.det_fin_two] at hd
  have h1 : v (i 0 1 * i 1 0) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' h01).trans_lt h10
  have h2 : v (i 0 0) * v (i 1 1) = 1 := by
    rw [← map_mul, show i 0 0 * i 1 1 = 1 + i 0 1 * i 1 0 by linear_combination hd]
    exact Valuation.map_one_add_of_lt v h1
  constructor
  · refine le_antisymm h00 (not_lt.mp fun h => ?_)
    exact ((mul_le_of_le_one_right' h11).trans_lt h).ne h2
  · refine le_antisymm h11 (not_lt.mp fun h => ?_)
    exact ((mul_le_of_le_one_left' h00).trans_lt h).ne h2

lemma keyT (v : Valuation K Γ) (t : K) (ht : t ≠ 0) (i n : Matrix (Fin 2) (Fin 2) K)
    (hi : Iwahori v i) (hn : LowerUnipotent n) :
    v ((i * weylRep true t * n) 0 1) = v t ∧ v ((i * weylRep true t * n) 1 1) < v t := by
  obtain ⟨h0, h1⟩ := diag v i hi
  obtain ⟨-, n01, n11⟩ := hn
  have hp : 0 < v t := (Valuation.pos_iff v).2 ht
  have e0 : (i * weylRep true t * n) 0 1 = i 0 0 * t := by
    simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two, n01, n11]
  have e1 : (i * weylRep true t * n) 1 1 = i 1 0 * t := by
    simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two, n01, n11]
  rw [e0, e1, map_mul, map_mul, h0, one_mul]
  exact ⟨rfl, mul_lt_of_lt_one_left hp hi.2.2.2.1⟩

lemma keyF (v : Valuation K Γ) (t : K) (i n : Matrix (Fin 2) (Fin 2) K)
    (hi : Iwahori v i) (hn : LowerUnipotent n) :
    v ((i * weylRep false t * n) 0 1) ≤ v t ∧ v ((i * weylRep false t * n) 1 1) = v t := by
  obtain ⟨h0, h1⟩ := diag v i hi
  obtain ⟨-, n01, n11⟩ := hn
  have e0 : (i * weylRep false t * n) 0 1 = i 0 1 * t := by
    simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two, n01, n11]
  have e1 : (i * weylRep false t * n) 1 1 = i 1 1 * t := by
    simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two, n01, n11]
  rw [e0, e1, map_mul, map_mul, h1, one_mul]
  exact ⟨mul_le_of_le_one_left' hi.2.2.1, rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_82424.main := by
  intro K _ Γ _ v
  constructor
  · intro g hg
    rw [Matrix.det_fin_two] at hg
    by_cases h : v (g 1 1) < v (g 0 1)
    · have hb : g 0 1 ≠ 0 := by
        intro h0
        simp [h0] at h
      have hp : 0 < v (g 0 1) := (Valuation.pos_iff v).2 hb
      refine ⟨true, g 0 1, !![1, 0; g 1 1 / g 0 1, 1], !![1, 0; g 0 0 / g 0 1, 1], hb,
        ⟨by simp [Matrix.det_fin_two], by simp, by simp, ?_, by simp⟩, by simp [LowerUnipotent], ?_⟩
      · simpa [map_div₀] using (div_lt_one₀ hp).2 h
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
        linear_combination -hg
    · have h := not_lt.mp h
      have hd : g 1 1 ≠ 0 := by
        intro h0
        have hb : g 0 1 = 0 := by simpa [h0] using h
        simp [h0, hb] at hg
      have hp : 0 < v (g 1 1) := (Valuation.pos_iff v).2 hd
      refine ⟨false, g 1 1, !![1, g 0 1 / g 1 1; 0, 1], !![1, 0; g 1 0 / g 1 1, 1], hd,
        ⟨by simp [Matrix.det_fin_two], by simp, ?_, by simp, by simp⟩, by simp [LowerUnipotent], ?_⟩
      · simpa [map_div₀] using (div_le_one₀ hp).2 h
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [weylRep, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
        linear_combination hg
  · intro s s' t t' i i' n n' ht ht' hi hi' hn hn' h
    cases s <;> cases s'
    · have h1 := OMA_Helpers.keyF v t i n hi hn
      have h2 := OMA_Helpers.keyF v t' i' n' hi' hn'
      rw [h] at h1
      exact ⟨rfl, h1.2.symm.trans h2.2⟩
    · have h1 := OMA_Helpers.keyF v t i n hi hn
      have h2 := OMA_Helpers.keyT v t' ht' i' n' hi' hn'
      rw [h] at h1
      exact absurd (h1.1.trans_eq h1.2.symm) (not_le.2 (h2.2.trans_eq h2.1.symm))
    · have h1 := OMA_Helpers.keyT v t ht i n hi hn
      have h2 := OMA_Helpers.keyF v t' i' n' hi' hn'
      rw [h] at h1
      exact absurd (h2.1.trans_eq h2.2.symm) (not_le.2 (h1.2.trans_eq h1.1.symm))
    · have h1 := OMA_Helpers.keyT v t ht i n hi hn
      have h2 := OMA_Helpers.keyT v t' ht' i' n' hi' hn'
      rw [h] at h1
      exact ⟨rfl, h1.1.symm.trans h2.1⟩
