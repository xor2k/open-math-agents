import OMAStatements.S_mo_222297
import Mathlib

open OMA.S_mo_222297

private lemma inv_fin2_eq (h : Matrix (Fin 2) (Fin 2) ℝ) (hd : h.det ≠ 0) :
    h⁻¹ = h.det⁻¹ • Matrix.of ![![h 1 1, -h 0 1], ![-h 1 0, h 0 0]] := by
  refine Matrix.inv_eq_right_inv ?_
  have hd_eq : h 0 0 * h 1 1 - h 0 1 * h 1 0 = h.det := (Matrix.det_fin_two h).symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · calc h 0 0 * (h.det⁻¹ * h 1 1) + -(h 0 1 * (h.det⁻¹ * h 1 0))
        = h.det⁻¹ * (h 0 0 * h 1 1 - h 0 1 * h 1 0) := by ring
      _ = h.det⁻¹ * h.det := by rw [hd_eq]
      _ = 1 := inv_mul_cancel₀ hd
  · ring
  · ring
  · calc -(h 1 0 * (h.det⁻¹ * h 0 1)) + h 1 1 * (h.det⁻¹ * h 0 0)
        = h.det⁻¹ * (h 0 0 * h 1 1 - h 0 1 * h 1 0) := by ring
      _ = h.det⁻¹ * h.det := by rw [hd_eq]
      _ = 1 := inv_mul_cancel₀ hd

theorem OMA.solution : type_of% @OMA.S_mo_222297.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 2D Weyl invariance
    intro n h u v lam hunit hlam
    have hdet_smul : (lam • h).det = lam ^ 2 * h.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    have hinv_smul : (lam • h)⁻¹ = lam⁻¹ • h⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
        Matrix.mul_nonsing_inv h hunit]
    have hsq : Real.sqrt |(lam • h).det| = lam * Real.sqrt |h.det| := by
      rw [hdet_smul, abs_mul, abs_of_pos (pow_pos hlam 2),
        Real.sqrt_mul (pow_pos hlam 2).le, Real.sqrt_sq hlam.le]
    have hmat : Real.sqrt |(lam • h).det| • (lam • h)⁻¹ = Real.sqrt |h.det| • h⁻¹ := by
      rw [hsq, hinv_smul, smul_smul, show lam * Real.sqrt |h.det| * lam⁻¹ = Real.sqrt |h.det| by
        field_simp [hlam.ne']]
    refine ⟨hmat, ?_⟩
    unfold polyakov2D
    rw [hsq, hinv_smul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hc : lam * Real.sqrt |h.det| *
        (lam⁻¹ * h⁻¹ 0 0 * ∑ k : Fin n, u k ^ 2 +
         (lam⁻¹ * h⁻¹ 0 1 + lam⁻¹ * h⁻¹ 1 0) * ∑ k : Fin n, u k * v k +
         lam⁻¹ * h⁻¹ 1 1 * ∑ k : Fin n, v k ^ 2) =
        (lam * lam⁻¹) * (Real.sqrt |h.det| *
          (h⁻¹ 0 0 * ∑ k : Fin n, u k ^ 2 +
           (h⁻¹ 0 1 + h⁻¹ 1 0) * ∑ k : Fin n, u k * v k +
           h⁻¹ 1 1 * ∑ k : Fin n, v k ^ 2)) := by ring
    rw [hc, mul_inv_cancel₀ hlam.ne', one_mul]
  · -- (2) d = 3 Weyl scaling fails
    intro lam hlam hne h1
    have hsq : Real.sqrt lam = 1 := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
      exact h1
    exact hne (by rw [← Real.sq_sqrt hlam.le, hsq]; norm_num)
  · -- (3) Euclidean Dirichlet energy reduction for conformal h = c I_2
    intro n c u v hc
    have hdet : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = c ^ 2 := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hinv : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, Matrix.one_mul]
    have hval : polyakov2D (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u v =
        (∑ k : Fin n, u k ^ 2) + ∑ k : Fin n, v k ^ 2 := by
      unfold polyakov2D
      rw [hdet, abs_of_pos (pow_pos hc 2), Real.sqrt_sq hc.le, hinv]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      field_simp [hc.ne']; ring
    rw [hval]
    have hu_nn : 0 ≤ ∑ k : Fin n, u k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hv_nn : 0 ≤ ∑ k : Fin n, v k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    refine ⟨rfl, add_nonneg hu_nn hv_nn, ?_, ?_⟩
    · intro h0
      have hu0 : ∑ k : Fin n, u k ^ 2 = 0 := by linarith
      have hv0 : ∑ k : Fin n, v k ^ 2 = 0 := by linarith
      refine ⟨funext fun k => ?_, funext fun k => ?_⟩
      · have := Finset.single_le_sum (f := fun j : Fin n => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      · have := Finset.single_le_sum (f := fun j : Fin n => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    · rintro ⟨rfl, rfl⟩; simp
  · -- (4) Polyakov vs Nambu-Goto bound and conformality equality
    intro n u v
    set U : ℝ := ∑ k : Fin n, u k ^ 2
    set V : ℝ := ∑ k : Fin n, v k ^ 2
    set W : ℝ := ∑ k : Fin n, u k * v k
    have hU_nn : 0 ≤ U := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hcs : W ^ 2 ≤ U * V := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have harea_nn : 0 ≤ U * V - W ^ 2 := by linarith
    have hsq_le : (2 * Real.sqrt (U * V - W ^ 2)) ^ 2 ≤ (U + V) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt harea_nn]
      nlinarith [sq_nonneg (U - V), sq_nonneg W]
    have hle : 2 * Real.sqrt (U * V - W ^ 2) ≤ U + V := by
      nlinarith [Real.sqrt_nonneg (U * V - W ^ 2)]
    refine ⟨harea_nn, hle, ?_, ?_⟩
    · intro heq
      have hsq_eq : (2 * Real.sqrt (U * V - W ^ 2)) ^ 2 = (U + V) ^ 2 := by rw [heq]
      rw [mul_pow, Real.sq_sqrt harea_nn] at hsq_eq
      have hsum0 : (U - V) ^ 2 + 4 * W ^ 2 = 0 := by linarith
      have hW0 : W = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (U - V), sq_nonneg W])
      have hUV : U = V := by
        have : (U - V) ^ 2 = 0 := by nlinarith [sq_nonneg (U - V), sq_nonneg W]
        linarith [sq_eq_zero_iff.mp this]
      exact ⟨hUV, hW0⟩
    · rintro ⟨hUV, hW0⟩
      rw [hUV, hW0]
      have : V * V - 0 ^ 2 = V ^ 2 := by ring
      rw [this, Real.sqrt_sq hV_nn]; ring
  · -- (5) Positive-definiteness for general 2x2 PD symmetric worldsheet metric
    intro n h u v hsym h00 hdet
    have hinv := inv_fin2_eq h hdet.ne'
    have hval : polyakov2D h u v = (Real.sqrt h.det)⁻¹ *
        ∑ k : Fin n, (h 1 1 * u k ^ 2 - 2 * h 0 1 * u k * v k + h 0 0 * v k ^ 2) := by
      unfold polyakov2D
      rw [abs_of_pos hdet, hinv]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hsym]
      have hsd : Real.sqrt h.det * h.det⁻¹ = (Real.sqrt h.det)⁻¹ := by
        have hp : 0 < Real.sqrt h.det := Real.sqrt_pos.mpr hdet
        have hsq : Real.sqrt h.det ^ 2 = h.det := Real.sq_sqrt hdet.le
        field_simp [hp.ne', hdet.ne']; linarith
      have hsum_eq : ∑ k : Fin n, (h 1 1 * u k ^ 2 - 2 * h 1 0 * u k * v k + h 0 0 * v k ^ 2) =
          h 1 1 * ∑ k : Fin n, u k ^ 2 + (-h 1 0 + -h 1 0) * ∑ k : Fin n, u k * v k +
            h 0 0 * ∑ k : Fin n, v k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_eq, ← hsd]; ring
    have hd_eq : h 0 0 * h 1 1 - h 0 1 ^ 2 = h.det := by
      have := Matrix.det_fin_two h; rw [← hsym] at this; nlinarith
    have hq_eq : ∀ a b : ℝ, h 0 0 * (h 1 1 * a ^ 2 - 2 * h 0 1 * a * b + h 0 0 * b ^ 2) =
        (h 0 0 * b - h 0 1 * a) ^ 2 + h.det * a ^ 2 := fun a b => by
      nlinarith
    have hq_nn : ∀ k : Fin n, 0 ≤ h 1 1 * u k ^ 2 - 2 * h 0 1 * u k * v k + h 0 0 * v k ^ 2 :=
      fun k => by nlinarith [hq_eq (u k) (v k), sq_nonneg (h 0 0 * v k - h 0 1 * u k), sq_nonneg (u k)]
    have hsd_pos : 0 < (Real.sqrt h.det)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hdet)
    rw [hval]
    refine ⟨mul_nonneg hsd_pos.le (Finset.sum_nonneg fun k _ => hq_nn k), ?_, ?_⟩
    · intro h0
      have hs0 : ∑ k : Fin n, (h 1 1 * u k ^ 2 - 2 * h 0 1 * u k * v k + h 0 0 * v k ^ 2) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hsd_pos.ne'
      have hk0 : ∀ k : Fin n, u k = 0 ∧ v k = 0 := fun k => by
        have hle := Finset.single_le_sum (f := fun j : Fin n => h 1 1 * u j ^ 2 - 2 * h 0 1 * u j * v j + h 0 0 * v j ^ 2)
          (fun j _ => hq_nn j) (Finset.mem_univ k)
        have hqk : h 1 1 * u k ^ 2 - 2 * h 0 1 * u k * v k + h 0 0 * v k ^ 2 = 0 :=
          le_antisymm (by linarith) (hq_nn k)
        have hsum0 : (h 0 0 * v k - h 0 1 * u k) ^ 2 + h.det * u k ^ 2 = 0 := by
          rw [← hq_eq, hqk, mul_zero]
        have hu_sq0 : u k ^ 2 = 0 := by
          nlinarith [sq_nonneg (h 0 0 * v k - h 0 1 * u k), sq_nonneg (u k)]
        have hu0 : u k = 0 := sq_eq_zero_iff.mp hu_sq0
        have hv_sq0 : (h 0 0 * v k) ^ 2 = 0 := by rw [hu0] at hsum0; linarith
        have hv0 : v k = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hv_sq0)).resolve_left h00.ne'
        exact ⟨hu0, hv0⟩
      exact ⟨funext fun k => (hk0 k).1, funext fun k => (hk0 k).2⟩
    · rintro ⟨rfl, rfl⟩; simp
