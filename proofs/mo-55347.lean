import OMAStatements.S_mo_55347
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_55347

lemma key (d k d' k' x y p q : ℤ) (h1 : d * x + k * p = 1) (h2 : d * y + k * q = 0)
    (h3 : d' * x + k' * p = 0) (h4 : d' * y + k' * q = 1) :
    x * q - y * p = 1 ∨ x * q - y * p = -1 := by
  have h : (x * q - y * p) * (d * k' - d' * k) = 1 := by
    have e : (x * q - y * p) * (d * k' - d' * k) =
      (d * x + k * p) * (d' * y + k' * q) - (d' * x + k' * p) * (d * y + k * q) := by ring
    rw [e, h1, h2, h3, h4]; norm_num
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma mod1 : ∀ x y : ZMod 5, x * (3 * x) - y * (x + 2 * y) ≠ 1 ∧
    x * (3 * x) - y * (x + 2 * y) ≠ -1 := by decide

lemma mod2 : ∀ x y : ZMod 5, x * (2 * x) - y * (x + 3 * y) ≠ 1 ∧
    x * (2 * x) - y * (x + 3 * y) ≠ -1 := by decide

lemma no1 (x y : ℤ) : ¬ (x * (3 * x) - y * (x + 2 * y) = 1 ∨
    x * (3 * x) - y * (x + 2 * y) = -1) := by
  rintro (h | h)
  · have h' := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h'
    exact (mod1 _ _).1 h'
  · have h' := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h'
    exact (mod1 _ _).2 h'

lemma no2 (x y : ℤ) : ¬ (x * (2 * x) - y * (x + 3 * y) = 1 ∨
    x * (2 * x) - y * (x + 3 * y) = -1) := by
  rintro (h | h)
  · have h' := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h'
    exact (mod2 _ _).1 h'
  · have h' := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h'
    exact (mod2 _ _).2 h'

lemma comm1 (C : Matrix (Fin 2) (Fin 2) ℤ) (h : C * brandt2 = brandt2 * C) :
    ∃ d k : ℤ, C = !![d + k, 2 * k; 3 * k, d] := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [brandt2, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  refine ⟨C 1 1, C 1 0 - C 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

lemma comm2 (C : Matrix (Fin 2) (Fin 2) ℤ)
    (h : C * brandt2.transpose = brandt2.transpose * C) :
    ∃ d k : ℤ, C = !![d + k, 3 * k; 2 * k, d] := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [brandt2, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  refine ⟨C 1 1, C 0 1 - C 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

lemma mem_cl (B : Matrix (Fin 2) (Fin 2) ℤ) (a b : ℤ) :
    a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • B ∈
      Subring.closure ({B} : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hB : B ∈ Subring.closure ({B} : Set (Matrix (Fin 2) (Fin 2) ℤ)) :=
    Subring.subset_closure (Set.mem_singleton B)
  exact Subring.add_mem _ (Subring.zsmul_mem _ (Subring.one_mem _) a)
    (Subring.zsmul_mem _ hB b)

lemma rat1 : RationallyCyclic brandt2 := by
  refine ⟨![1, 0], fun w => ⟨3, by norm_num, _, mem_cl _ (3 * w 0 - w 1) (w 1), ?_⟩⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [brandt2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma rat2 : RationallyCyclic brandt2.transpose := by
  refine ⟨![1, 0], fun w => ⟨2, by norm_num, _, mem_cl _ (2 * w 0 - w 1) (w 1), ?_⟩⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [brandt2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma nev1 : NeverCyclic brandt2 := by
  rintro T hB hT ⟨v, hv⟩
  obtain ⟨C, hC, h1⟩ := hv ![1, 0]
  obtain ⟨D, hD, h2⟩ := hv ![0, 1]
  obtain ⟨d, k, rfl⟩ := comm1 C (hT _ hC _ hB)
  obtain ⟨d', k', rfl⟩ := comm1 D (hT _ hD _ hB)
  have a1 := congrFun h1 0
  have a2 := congrFun h1 1
  have a3 := congrFun h2 0
  have a4 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a1 a2 a3 a4
  exact no1 (v 0) (v 1) (key d k d' k' (v 0) (v 1) (v 0 + 2 * v 1) (3 * v 0)
    (by linarith) (by linarith) (by linarith) (by linarith))

lemma nev2 : NeverCyclic brandt2.transpose := by
  rintro T hB hT ⟨v, hv⟩
  obtain ⟨C, hC, h1⟩ := hv ![1, 0]
  obtain ⟨D, hD, h2⟩ := hv ![0, 1]
  obtain ⟨d, k, rfl⟩ := comm2 C (hT _ hC _ hB)
  obtain ⟨d', k', rfl⟩ := comm2 D (hT _ hD _ hB)
  have a1 := congrFun h1 0
  have a2 := congrFun h1 1
  have a3 := congrFun h2 0
  have a4 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a1 a2 a3 a4
  exact no2 (v 0) (v 1) (key d k d' k' (v 0) (v 1) (v 0 + 3 * v 1) (2 * v 0)
    (by linarith) (by linarith) (by linarith) (by linarith))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_55347.main := by
  exact ⟨OMA_Helpers.rat1, OMA_Helpers.nev1, OMA_Helpers.rat2, OMA_Helpers.nev2⟩
