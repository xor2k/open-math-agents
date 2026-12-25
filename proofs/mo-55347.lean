import OMAStatements.S_mo_55347

open OMA.S_mo_55347

namespace OMA.P_mo_55347

theorem rat_cyclic_of (B : Matrix (Fin 2) (Fin 2) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h : ∀ w : Fin 2 → ℤ, ∃ s y : ℤ, s • ![1, 0] + y • (B.mulVec ![1, 0]) = d • w) :
    RationallyCyclic B := by
  refine ⟨![1, 0], fun w => ?_⟩
  obtain ⟨s, y, hsy⟩ := h w
  refine ⟨d, hd, s • (1 : Matrix (Fin 2) (Fin 2) ℤ) + y • B, ?_, ?_⟩
  · exact Subring.add_mem _ (Subring.zsmul_mem _ (Subring.one_mem _) s)
      (Subring.zsmul_mem _ (Subring.subset_closure (Set.mem_singleton B)) y)
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact hsy

theorem zmod5_a : ∀ x z : ZMod 5, 3 * x ^ 2 - x * z - 2 * z ^ 2 ≠ 1 ∧
    3 * x ^ 2 - x * z - 2 * z ^ 2 ≠ -1 := by
  decide +kernel

theorem zmod5_b : ∀ x z : ZMod 5, 2 * x ^ 2 - x * z - 3 * z ^ 2 ≠ 1 ∧
    2 * x ^ 2 - x * z - 3 * z ^ 2 ≠ -1 := by
  decide +kernel

theorem det_mod5_a (a b : ℤ) : 3 * a ^ 2 - a * b - 2 * b ^ 2 ≠ 1 ∧
    3 * a ^ 2 - a * b - 2 * b ^ 2 ≠ -1 := by
  constructor <;> intro h
  · have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h5
    exact (zmod5_a a b).1 h5
  · have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h5
    exact (zmod5_a a b).2 h5

theorem det_mod5_b (a b : ℤ) : 2 * a ^ 2 - a * b - 3 * b ^ 2 ≠ 1 ∧
    2 * a ^ 2 - a * b - 3 * b ^ 2 ≠ -1 := by
  constructor <;> intro h
  · have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h5
    exact (zmod5_b a b).1 h5
  · have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h5
    exact (zmod5_b a b).2 h5

theorem comm_a (C : Matrix (Fin 2) (Fin 2) ℤ) (h : C * brandt2 = brandt2 * C) :
    ∃ s y : ℤ, C 0 0 = s + y ∧ C 0 1 = 2 * y ∧ C 1 0 = 3 * y ∧ C 1 1 = s := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, brandt2] at e00 e01
  exact ⟨C 1 1, C 1 0 - C 0 1, by omega, by omega, by omega, rfl⟩

theorem comm_b (C : Matrix (Fin 2) (Fin 2) ℤ) (h : C * brandt2.transpose = brandt2.transpose * C) :
    ∃ s y : ℤ, C 0 0 = s + y ∧ C 0 1 = 3 * y ∧ C 1 0 = 2 * y ∧ C 1 1 = s := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, brandt2, Matrix.transpose_apply] at e00 e01
  exact ⟨C 1 1, C 0 1 - C 1 0, by omega, by omega, by omega, rfl⟩

theorem mulVec0 (C : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (C.mulVec v) 0 = C 0 0 * v 0 + C 0 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mulVec1 (C : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (C.mulVec v) 1 = C 1 0 * v 0 + C 1 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem never_a : NeverCyclic brandt2 := by
  intro T hB hcomm ⟨v, hv⟩
  obtain ⟨C1, hC1, h1⟩ := hv ![1, 0]
  obtain ⟨C2, hC2, h2⟩ := hv ![0, 1]
  obtain ⟨s1, y1, a00, a01, a10, a11⟩ := comm_a C1 (hcomm _ hC1 _ hB)
  obtain ⟨s2, y2, b00, b01, b10, b11⟩ := comm_a C2 (hcomm _ hC2 _ hB)
  have h11 := congrFun h1 0
  have h21 := congrFun h1 1
  have h12 := congrFun h2 0
  have h22 := congrFun h2 1
  rw [mulVec0] at h11 h12
  rw [mulVec1] at h21 h22
  simp only [a00, a01, a10, a11, b00, b01, b10, b11] at h11 h21 h12 h22
  simp at h11 h21 h12 h22
  have key : (3 * v 0 ^ 2 - v 0 * v 1 - 2 * v 1 ^ 2) * (s1 * y2 - s2 * y1) = 1 := by
    linear_combination (3 * y2 * v 0 + s2 * v 1) * h11 + h22 - (3 * y1 * v 0 + s1 * v 1) * h12
  rcases Int.eq_one_or_neg_one_of_mul_eq_one key with h | h
  · exact (det_mod5_a (v 0) (v 1)).1 h
  · exact (det_mod5_a (v 0) (v 1)).2 h

theorem never_b : NeverCyclic brandt2.transpose := by
  intro T hB hcomm ⟨v, hv⟩
  obtain ⟨C1, hC1, h1⟩ := hv ![1, 0]
  obtain ⟨C2, hC2, h2⟩ := hv ![0, 1]
  obtain ⟨s1, y1, a00, a01, a10, a11⟩ := comm_b C1 (hcomm _ hC1 _ hB)
  obtain ⟨s2, y2, b00, b01, b10, b11⟩ := comm_b C2 (hcomm _ hC2 _ hB)
  have h11 := congrFun h1 0
  have h21 := congrFun h1 1
  have h12 := congrFun h2 0
  have h22 := congrFun h2 1
  rw [mulVec0] at h11 h12
  rw [mulVec1] at h21 h22
  simp only [a00, a01, a10, a11, b00, b01, b10, b11] at h11 h21 h12 h22
  simp at h11 h21 h12 h22
  have key : (2 * v 0 ^ 2 - v 0 * v 1 - 3 * v 1 ^ 2) * (s1 * y2 - s2 * y1) = 1 := by
    linear_combination (2 * y2 * v 0 + s2 * v 1) * h11 + h22 - (2 * y1 * v 0 + s1 * v 1) * h12
  rcases Int.eq_one_or_neg_one_of_mul_eq_one key with h | h
  · exact (det_mod5_b (v 0) (v 1)).1 h
  · exact (det_mod5_b (v 0) (v 1)).2 h

end OMA.P_mo_55347

open OMA.P_mo_55347 in
theorem OMA.solution : type_of% @OMA.S_mo_55347.main := by
  refine ⟨rat_cyclic_of _ 3 (by norm_num) fun w => ⟨3 * w 0 - w 1, w 1, ?_⟩, never_a,
    rat_cyclic_of _ 2 (by norm_num) fun w => ⟨2 * w 0 - w 1, w 1, ?_⟩, never_b⟩
  · ext i
    fin_cases i <;> simp [brandt2] <;> ring
  · ext i
    fin_cases i <;> simp [brandt2] <;> ring
