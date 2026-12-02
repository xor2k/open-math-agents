import OMAStatements.S_mo_436713
import Mathlib

open Matrix
open scoped Kronecker

namespace OMA.H436713

lemma prodTri {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (h : ∀ M ∈ L, BlockTriangular M id ∧ ∀ j, 0 ≤ M j j) :
    BlockTriangular L.prod id ∧ ∀ j, 0 ≤ L.prod j j := by
  induction L with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [List.prod_nil]
      rw [Matrix.one_apply_ne]; exact ne_of_gt hij
    · intro j; simp
  | cons M L ih =>
    have hM := h M (by simp)
    have hL := ih (fun N hN => h N (by simp [hN]))
    rw [List.prod_cons]
    refine ⟨hM.1.mul hL.1, ?_⟩
    intro j
    rw [Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro k _
    by_cases hk : k = j
    · subst hk; exact mul_nonneg (hM.2 _) (hL.2 _)
    · rcases lt_or_gt_of_ne hk with h1 | h1
      · rw [hM.1 (show id k < id j from h1)]; simp
      · rw [hL.1 (show id j < id k from h1)]; simp

lemma conjProd {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (w : List (Fin m)) :
    (w.map fun i => (P : Matrix _ _ ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)).prod
      = (P : Matrix _ _ ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have : (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix _ _ ℝ) = 1 := by
      rw [← Units.val_mul]; simp
    calc _ = (P : Matrix _ _ ℝ) * A i * ((↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) * (P : Matrix _ _ ℝ)) *
          (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]; simp [Matrix.mul_assoc]

lemma kronProd {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (w : List (Fin m)) :
    (w.map fun i => A i ⊗ₖ (A i).map star).prod
      = (w.map A).prod ⊗ₖ ((w.map A).prod).map star := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.one_apply, Matrix.kroneckerMap_apply]
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [← Matrix.mul_kronecker_mul]
    congr 1
    ext a b
    have := congrArg (fun f => f a b) (Matrix.map_mul (f := (starRingEnd ℂ)) (L := A i) (M := (w.map A).prod))
    simpa using this.symm

end OMA.H436713

theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  constructor
  · intro m n A P h w
    rw [← Matrix.trace_units_conj P]
    rw [← OMA.H436713.conjProd A P w]
    have := OMA.H436713.prodTri (n := n) (w.map fun i => (P : Matrix _ _ ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ))
      (by
        intro M hM
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hM
        exact h i)
    exact Finset.sum_nonneg (fun j _ => this.2 j)
  · intro m n A w
    simp only
    rw [OMA.H436713.kronProd, Matrix.trace_kronecker]
    have : Matrix.trace (((w.map A).prod).map star) = star (Matrix.trace (w.map A).prod) := by
      simp [Matrix.trace]
    rw [this]
    set z := Matrix.trace (w.map A).prod
    constructor
    · simp [Complex.mul_im]; ring
    · simp [Complex.mul_re]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
