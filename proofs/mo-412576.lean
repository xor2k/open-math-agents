import OMAStatements.S_mo_412576
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_412576 Finset

namespace WalshProof

variable {n : ℕ}

private def bits (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i = true
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

private lemma swap (S T : Finset (Fin n)) :
    walshChar S (bits n T) = walshChar T (bits n S) := by
  unfold walshChar
  rw [← Fintype.prod_ite_mem S, ← Fintype.prod_ite_mem T]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [bits, hs, ht]

private lemma kernel (x y : Fin n → Bool) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      if x = y then 1 else 0 := by
  let g (i : Fin n) := (if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1)
  have h : (∑ S : Finset (Fin n), walshChar S x * walshChar S y) =
      ∏ i, (1 + g i) := by
    rw [prod_one_add, powerset_univ]
    simp only [g, prod_mul_distrib, walshChar]
  rw [h]
  by_cases he : x = y
  · rw [if_pos he]
    subst y
    have hg : ∀ i, 1 + g i = 2 := by
      intro i
      cases hx : x i <;> simp [g, hx, one_add_one_eq_two]
    simp only [hg, prod_const, card_univ, Fintype.card_fin]
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have hz : 1 + g i = 0 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [g]
    rw [prod_eq_zero (mem_univ i) hz, mul_zero]

private lemma orthogonal (S T : Finset (Fin n)) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
      if S = T then 1 else 0 := by
  rw [← Equiv.sum_comp (bits n) (fun x => walshChar S x * walshChar T x)]
  simp_rw [swap S, swap T]
  simp only [kernel, (bits n).injective.eq_iff]

private lemma pairing (f : (Fin n → Bool) → ℝ) (a : Finset (Fin n) → ℝ) :
    ∑ S, fourierCoeff f S * a S =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y, f y * ∑ S, a S * walshChar S y := by
  simp only [fourierCoeff, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro S _
  ring

private lemma inversion (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S, fourierCoeff f S * walshChar S x := by
  rw [pairing f (fun S => walshChar S x), mul_sum]
  simp_rw [mul_left_comm ((2 : ℝ) ^ n)⁻¹ (f _) _, kernel]
  simp

end WalshProof

open WalshProof

theorem OMA.solution : type_of% @OMA.S_mo_412576.main := by
  intro n
  refine ⟨orthogonal, inversion, ?_⟩
  intro f
  simp only [sq]
  rw [pairing f (fourierCoeff f)]
  simp_rw [← inversion f]
