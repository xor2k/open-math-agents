import OMAStatements.S_mo_417294
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_417294

section
variable {R : Type} [Ring R] {n : ℕ} (α : Fin n → Rˣ)

lemma eval_append (u v : FreeWord n) : evalWord α (u ++ v) = evalWord α u * evalWord α v := by
  induction u with
  | nil => simp [evalWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [evalWord, ih, mul_assoc]

lemma fox_append (j : Fin n) (u v : FreeWord n) :
    foxDeriv α j (u ++ v) = foxDeriv α j u + (evalWord α u : R) * foxDeriv α j v := by
  induction u with
  | nil => simp [evalWord, foxDeriv]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp only [List.cons_append, evalWord, foxDeriv, ih, Units.val_mul, mul_add,
      mul_assoc, add_assoc]

lemma inv_cons (i : Fin n) (b : Bool) (w : FreeWord n) :
    invWord ((i, b) :: w) = invWord w ++ [(i, !b)] := by
  simp [invWord]

lemma eval_inv (w : FreeWord n) : evalWord α (invWord w) = (evalWord α w)⁻¹ := by
  induction w with
  | nil => simp [evalWord, invWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [inv_cons, eval_append, ih]
    cases b <;> simp [evalWord]

lemma fox_inv (j : Fin n) (w : FreeWord n) :
    foxDeriv α j (invWord w) = -(((evalWord α w)⁻¹ : Rˣ) : R) * foxDeriv α j w := by
  induction w with
  | nil => simp [foxDeriv, invWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [inv_cons, fox_append, ih, eval_inv]
    cases b <;> by_cases h : i = j <;>
      simp [evalWord, foxDeriv, h, mul_add, mul_assoc, add_comm]

lemma fox_fund (w : FreeWord n) :
    ∑ j : Fin n, foxDeriv α j w * ((α j : R) - 1) = (evalWord α w : R) - 1 := by
  induction w with
  | nil => simp [foxDeriv, evalWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp only [foxDeriv, evalWord, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, ih, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Units.val_mul] <;> simp [mul_sub] <;> abel
end

lemma seifert_one {m : ℕ} (V : Matrix (Fin m) (Fin m) ℤ) (h : Matrix.det (V - V.transpose) = 1)
    (R : Type) [CommRing R] : seifertAlexander V (1 : R) = 1 := by
  have h2 := congrArg (Int.castRingHom R) h
  rw [RingHom.map_det, map_one] at h2
  refine Eq.trans ?_ h2
  unfold seifertAlexander
  congr 1
  ext i j
  simp

lemma seifert_symm (g : ℕ) (V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (R : Type) [CommRing R] (u : Rˣ) :
    (u : R) ^ (2 * g) * seifertAlexander V (((u⁻¹ : Rˣ) : R)) = seifertAlexander V (u : R) := by
  unfold seifertAlexander
  have h1 := Matrix.det_smul (((u⁻¹ : Rˣ) : R) • V.map (Int.castRingHom R)
    - V.transpose.map (Int.castRingHom R)) (u : R)
  rw [Fintype.card_fin] at h1
  rw [← h1, ← Matrix.det_transpose]
  have h2 := Matrix.det_neg ((u : R) • V.map (Int.castRingHom R)
    - V.transpose.map (Int.castRingHom R))
  rw [Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul] at h2
  rw [← h2]
  congr 1
  ext i j
  simp [mul_sub]

end OMA_Helpers

open OMA.S_mo_417294 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_417294.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro R _ n α
    refine ⟨fox_append α, fox_inv α, ?_, fox_fund α, ?_⟩
    · intro j i u v
      constructor <;> by_cases h : i = j <;>
        simp [fox_append, eval_append, foxDeriv, evalWord, h, mul_add]
    · intro j u v
      simp only [commWord, fox_append, eval_append, fox_inv, eval_inv, Units.val_mul]
      noncomm_ring
  · intro R _ A B h α
    have e0 : α 0 = A := rfl
    have e1 : α 1 = B := rfl
    have k1 : A * (B * (A * (B⁻¹ * A⁻¹))) = B := by
      calc _ = (A * B * A) * (B⁻¹ * A⁻¹) := by group
        _ = B := by rw [h]; group
    have k2 : A * (B * (A * B⁻¹)) = B * A := by
      calc _ = (A * B * A) * B⁻¹ := by group
        _ = B * A := by rw [h]; group
    have k3 : A * (B * (A * (B⁻¹ * (A⁻¹ * B⁻¹)))) = 1 := by
      calc _ = (A * B * A) * (B⁻¹ * A⁻¹ * B⁻¹) := by group
        _ = 1 := by rw [h]; group
    have k1' := congrArg (Units.val) k1
    have k2' := congrArg (Units.val) k2
    have k3' := congrArg (Units.val) k3
    have h' := congrArg (Units.val) h
    simp only [Units.val_mul, Units.val_one] at k1' k2' k3' h'
    have d0 : foxDeriv α 0 trefoilRelator = 1 - (B : R) + (A : R) * (B : R) := by
      simp only [trefoilRelator, foxDeriv, e0, e1]
      simp [mul_add, k1']
      abel
    have d1 : foxDeriv α 1 trefoilRelator = -1 + (A : R) - (B : R) * (A : R) := by
      simp only [trefoilRelator, foxDeriv, e0, e1]
      simp [mul_add, k2', k3']
      abel
    refine ⟨d0, d1, ?_⟩
    rw [d0, d1]
    have : (1 - (B : R) + A * B) * (A - 1) + (-1 + (A : R) - B * A) * (B - 1)
        = A * B * A - B * A * B := by noncomm_ring
    rw [this, h', sub_self]
  · decide
  · decide
  · decide
  · decide
  · intro R _ t
    constructor <;>
    · simp [trefoilMatA, trefoilMatB, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      try ring
  · intro g V h R _
    exact ⟨seifert_one V h R, seifert_symm g V R⟩
  · decide
  · decide
  · intro R _ t
    constructor <;>
    · simp [seifertAlexander, trefoilSeifert, figureEightSeifert, Matrix.det_fin_two]
      try ring
