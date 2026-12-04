import OMAStatements.S_mo_280054

open OMA.S_mo_280054

namespace OMA.Mo280054

def A : Matrix (Fin 1) (Fin 3) ℤ := !![0, 1, 4]

def v : Fin 3 → ℤ := ![1, 0, 0]

def W : Matrix (Fin 1) (Fin 3) ℤ := !![1, 0, 0]

def V : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, 0; 0, -4, 1]

lemma minor_one : (A.submatrix id (fun _ : Fin 1 => (1 : Fin 3))).det = 1 := by
  simp [A, Matrix.submatrix_apply]

lemma full_rank : IsFullRowRank A := by
  refine ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  rw [minor_one]
  norm_num

lemma gcd_one : IsMinorGCD A 1 := by
  constructor
  · intro f hf
    exact one_dvd _
  · intro e he
    have h := he (fun _ => 1) (fun _ _ _ => Subsingleton.elim _ _)
    rw [minor_one] at h
    exact_mod_cast h

lemma kernel_v : KernelVec A v := by
  intro i
  fin_cases i
  norm_num [A, v, Fin.sum_univ_succ]

lemma norm_v (j : Fin 3) : |v j| ≤ (1 : ℤ) := by
  fin_cases j <;> norm_num [v]

lemma shortest_le : shortest A ≤ 1 := by
  unfold shortest
  exact Nat.sInf_le ⟨v, kernel_v, ⟨0, by decide⟩, norm_v⟩

lemma first_le : successiveMin A 1 ≤ 1 := by
  unfold successiveMin
  apply Nat.sInf_le
  refine ⟨W, ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, ?_⟩, ?_, ?_⟩
  · norm_num [W, Matrix.det_fin_one, Matrix.submatrix_apply]
  · intro r
    fin_cases r
    exact kernel_v
  · intro r j
    fin_cases r
    exact norm_v j

lemma second_le : successiveMin A 2 ≤ 4 := by
  unfold successiveMin
  apply Nat.sInf_le
  refine ⟨V, ⟨![0, 1], ?_, ?_⟩, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · norm_num [V, Matrix.det_fin_two, Matrix.submatrix_apply]
  · intro r i
    fin_cases r <;> fin_cases i <;> norm_num [A, V, Fin.sum_univ_succ]
  · intro r j
    fin_cases r <;> fin_cases j <;> norm_num [V]

lemma covolume_eq : covolume A 1 = Real.sqrt 17 := by
  let Ar : Matrix (Fin 1) (Fin 3) ℝ := fun i j => (A i j : ℝ)
  change Real.sqrt ((Ar * Ar.transpose).det) / ((1 : ℕ) : ℝ) = Real.sqrt 17
  rw [Matrix.det_fin_one, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  norm_num [Ar, A, Fin.sum_univ_succ]

lemma four_lt_covolume : 4 < covolume A 1 := by
  rw [covolume_eq]
  have hs : (Real.sqrt 17)^2 = 17 := Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg 17
  by_contra! h
  nlinarith

lemma two_lt_bound : 2 < BVBound A 1 := by
  have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 4) four_lt_covolume
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  exact h

lemma product_eq :
    minimaProduct A = (successiveMin A 1 : ℝ) * (successiveMin A 2 : ℝ) := by
  unfold minimaProduct
  rw [show 3 - 1 = 2 by decide, Fin.prod_univ_two]
  rfl

end OMA.Mo280054

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280054.main) := by
  intro h
  open OMA.Mo280054 in
    have hclaim := h 1 3 (by decide) (by decide) A full_rank 1 (by decide) gcd_one
      (1 / 2) (by norm_num) (by norm_num)
    have hT : ∃ T : ℕ,
        (1 / 2 : ℝ) ^ (3 - 1 : ℕ) * (T : ℝ) ≤ minimaProduct A ∧
        minimaProduct A ≤ (T : ℝ) ∧
        (T : ℝ) ≤ Real.rpow ((3 - 1 : ℕ) : ℝ)
          (((3 - 1 : ℕ) : ℝ) / 2) * covolume A 1 := by
      let T := successiveMin A 1 * successiveMin A 2
      have hTP : (T : ℝ) = minimaProduct A := by
        rw [product_eq]
        exact Nat.cast_mul _ _
      refine ⟨T, ?_, hTP.ge, ?_⟩
      · rw [← hTP]
        norm_num
        have hnonneg : (0 : ℝ) ≤ (T : ℝ) := by positivity
        linarith
      · have hb : T ≤ 4 := by
          calc
            T ≤ 1 * 4 := Nat.mul_le_mul first_le second_le
            _ = 4 := by decide
        have hb' : (T : ℝ) ≤ 4 := by exact_mod_cast hb
        norm_num
        linarith [four_lt_covolume]
    have hlo := (hclaim hT).1
    have hs : (shortest A : ℝ) ≤ 1 := by exact_mod_cast shortest_le
    linarith [two_lt_bound]
