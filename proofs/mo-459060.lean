import OMAStatements.S_mo_459060
import Mathlib

namespace H
open OMA.S_mo_459060 Matrix

lemma q1 : Question1 := by
  let w : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
  refine ⟨3, w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  · intro i; fin_cases i <;> simp [w]
  have hq : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (laplacian w *ᵥ x) ≤ 3 * (x ⬝ᵥ x) := by
    intro x
    simp [laplacian, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]
    nlinarith [sq_nonneg (x 0 + x 2 + x 1 * 0), sq_nonneg (x 0 - 2 * x 1 + x 2), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 + x 1 + x 2)]
  have hA : 9 ≤ eigenvalueBound w := by
    unfold eigenvalueBound
    have : (3:ℝ) ≤ sSup ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x)) '' {x | x ≠ 0}) := by
      apply le_csSup
      · refine ⟨3, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          (fun h => hx (dotProduct_self_eq_zero.1 h.symm))
        rw [div_le_iff₀ hpos]; exact hq x
      · refine ⟨![1, -2, 1], by simp, ?_⟩
        simp [laplacian, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal]
        norm_num
    norm_num at this ⊢; linarith
  have hB : sdpBound w ≤ 8 := by
    unfold sdpBound
    have : (-4:ℝ) ≤ sInf ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, w i j * X i j) ''
      {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) := by
      apply le_csInf
      · exact ⟨_, 1, ⟨fun i => by simp, Matrix.PosSemidef.one⟩, rfl⟩
      · rintro _ ⟨X, ⟨hd, hX⟩, rfl⟩
        have k1 := hX.dotProduct_mulVec_nonneg ![(1:ℝ), 1, 0]
        have k2 := hX.dotProduct_mulVec_nonneg ![(0:ℝ), 1, 1]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd] at k1 k2
        simp [w, Fin.sum_univ_three]
        linarith
    have h4 : (∑ i, ∑ j, w i j) = 4 := by simp [w, Fin.sum_univ_three]; norm_num
    rw [h4]; linarith
  intro h; linarith

def Kw (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => 1 - if i = j then 1 else 0

lemma Kw_graph (n : ℕ) : IsWeightedGraph (Kw n) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [Kw, eq_comm]
  · simp only [Kw]; split_ifs <;> norm_num
  · simp [Kw]

lemma Kw_mul (n : ℕ) (u : Fin n → ℝ) : laplacian (Kw n) *ᵥ u = fun i => n * u i - ∑ j, u j := by
  ext i
  simp [laplacian, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Kw,
    Finset.sum_sub_distrib, sub_mul, Matrix.diagonal_apply]

lemma Kw_cut (n : ℕ) (x : Fin n → ℝ) (hx : IsSignVector x) :
    cutValue (Kw n) x = n ^ 2 - (∑ i, x i) ^ 2 := by
  have : ∀ i j, Kw n i j * (1 - x i * x j) = 1 - x i * x j := by
    intro i j
    by_cases h : i = j
    · subst h; rcases hx i with h | h <;> simp [Kw, h]
    · simp [Kw, h]
  simp only [cutValue, this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp; ring

lemma altsum (m : ℕ) : ∑ i : Fin (2 * m), ((-1 : ℝ) ^ (i : ℕ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1:ℝ) ^ i)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [pow_succ, pow_mul]; norm_num

lemma sum0 (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    ∑ i : Fin n, (if (i : ℕ) = 0 then a else b) = a + ((n:ℝ) - 1) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  rw [Finset.sum_congr rfl (g := fun _ => b)]
  · simp [Finset.card_erase_of_mem, Nat.cast_sub hn]
  · intro i hi
    have : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
    simp [this]

lemma q2 : ¬ Question2 := by
  rintro ⟨α, hα, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / α)
  set n := 2 * (m + 1) with hn
  have hn2 : (2:ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  let v : Fin n → ℝ := fun i => if (i : ℕ) = 0 then -((n:ℝ) - 1) else 1
  have hsum : ∑ i, v i = 0 := by
    simp only [v]; rw [sum0 n (by omega)]; ring
  have hv : IsDominantEigenvector (Kw n) v := by
    refine ⟨?_, n, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨1, by omega⟩
      simp [v] at this
    · rw [Kw_mul, hsum]; ext i; simp
    · intro ν u hu hνu
      rw [Kw_mul] at hνu
      have hpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          (fun h => hu (dotProduct_self_eq_zero.1 h.symm))
      have e : ν * (u ⬝ᵥ u) = n * (u ⬝ᵥ u) - (∑ j, u j) ^ 2 := by
        have := congrArg (fun f => u ⬝ᵥ f) hνu
        simp only [dotProduct_smul, smul_eq_mul] at this
        rw [← this]
        simp [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun x _ => by ring)
        · rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      nlinarith [sq_nonneg (∑ j, u j)]
  have hnz : ∀ i, v i ≠ 0 := by
    intro i; simp only [v]; split_ifs <;> [skip; norm_num]; intro h; linarith
  let y : Fin n → ℝ := fun i => (-1) ^ (i : ℕ)
  have hy : IsSignVector y := fun i => by rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> simp [y, h]
  have hr : signRound v = fun i : Fin n => if (i : ℕ) = 0 then (-1:ℝ) else 1 := by
    ext i; simp only [signRound, v]; split_ifs <;> first | rfl | linarith | norm_num at *
  have := h n (Kw n) (Kw_graph n) v hv hnz y hy
  rw [Kw_cut n y hy, Kw_cut n _ (by rw [hr]; intro i; dsimp only; split_ifs <;> simp), hr] at this
  have hy0 : ∑ i, y i = 0 := altsum (m + 1)
  have hr0 : ∑ i : Fin n, (if (i : ℕ) = 0 then (-1:ℝ) else 1) = n - 2 := by
    rw [sum0 n (by omega)]; ring
  rw [hy0, hr0] at this
  have : α * n > 4 := by
    rw [div_lt_iff₀ hα] at hm
    rw [hn]; push_cast; nlinarith
  nlinarith

end H

theorem OMA.solution : type_of% @OMA.S_mo_459060.main := ⟨H.q1, H.q2⟩
