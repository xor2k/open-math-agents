import OMAStatements.S_mo_417294

open OMA.S_mo_417294

namespace OMA.P_mo_417294

section Fox
variable {R : Type} [Ring R] {n : ℕ} (α : Fin n → Rˣ)

theorem evalAppend (u v : FreeWord n) :
    evalWord α (u ++ v) = evalWord α u * evalWord α v := by
  induction u with
  | nil => simp [evalWord]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [evalWord, ih, mul_assoc]

theorem foxAppend (j : Fin n) (u v : FreeWord n) :
    foxDeriv α j (u ++ v) = foxDeriv α j u + (evalWord α u : R) * foxDeriv α j v := by
  induction u with
  | nil => simp [foxDeriv, evalWord]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [foxDeriv, evalWord, ih, mul_add, mul_assoc, add_assoc]

theorem evalInv (w : FreeWord n) : evalWord α (invWord w) = (evalWord α w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    have hc : invWord ((i, b) :: w) = invWord w ++ [(i, !b)] := by
      simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [hc, evalAppend, ih]
    cases b <;> simp [evalWord, mul_inv_rev]

theorem foxInv (j : Fin n) (w : FreeWord n) :
    foxDeriv α j (invWord w) = -(↑((evalWord α w)⁻¹) : R) * foxDeriv α j w := by
  induction w with
  | nil => simp [invWord, foxDeriv]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    cases b <;>
      simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] <;>
      change foxDeriv α j (invWord w ++ [(i, _)]) = _ <;>
      rw [foxAppend, ih, evalInv] <;>
      by_cases e : i = j <;>
      simp [foxDeriv, evalWord, e, mul_inv_rev, mul_add, neg_mul, mul_neg, mul_assoc] <;>
      abel

theorem foxCancel (j i : Fin n) (u v : FreeWord n) :
    foxDeriv α j (u ++ [(i, true), (i, false)] ++ v) = foxDeriv α j (u ++ v) ∧
    foxDeriv α j (u ++ [(i, false), (i, true)] ++ v) = foxDeriv α j (u ++ v) := by
  simp only [List.append_assoc, foxAppend]
  by_cases e : i = j <;> simp [foxDeriv, evalWord, e, mul_add, mul_neg]

theorem foxFund (w : FreeWord n) :
    ∑ j : Fin n, foxDeriv α j w * ((α j : R) - 1) = (evalWord α w : R) - 1 := by
  induction w with
  | nil => simp [foxDeriv, evalWord]
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    cases b <;>
      simp only [foxDeriv, evalWord, Units.val_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, ih] <;>
      simp [ite_mul, mul_sub, neg_mul] <;> abel

theorem foxComm (j : Fin n) (u v : FreeWord n) :
    foxDeriv α j (commWord u v) =
      (1 - (evalWord α (u ++ v ++ invWord u) : R)) * foxDeriv α j u +
      ((evalWord α u : R) - (evalWord α (commWord u v) : R)) * foxDeriv α j v := by
  have h₁ : (evalWord α (u ++ v) : R) * (↑((evalWord α u)⁻¹) : R) =
      (evalWord α (u ++ v ++ invWord u) : R) := by rw [evalAppend α (u ++ v), evalInv, Units.val_mul]
  have h₂ : (evalWord α (u ++ v ++ invWord u) : R) * (↑((evalWord α v)⁻¹) : R) =
      (evalWord α (u ++ v ++ invWord u ++ invWord v) : R) := by
    rw [evalAppend α (u ++ v ++ invWord u), evalInv, Units.val_mul]
  rw [commWord, foxAppend, foxAppend, foxAppend, foxInv, foxInv]
  simp only [sub_mul, one_mul, mul_neg, neg_mul, ← mul_assoc, h₁, h₂]
  abel
end Fox

theorem trefoilFox (R : Type) [Ring R] (A B : Rˣ) (h : A * B * A = B * A * B) :
    let α : Fin 2 → Rˣ := Fin.cases A (fun _ => B)
    foxDeriv α 0 trefoilRelator = 1 - (B : R) + (A : R) * (B : R) ∧
    foxDeriv α 1 trefoilRelator = -1 + (A : R) - (B * A : Rˣ).val ∧
    foxDeriv α 0 trefoilRelator * ((A : R) - 1) +
      foxDeriv α 1 trefoilRelator * ((B : R) - 1) = 0 := by
  let α : Fin 2 → Rˣ := Fin.cases A (fun _ => B)
  have hp : A * B * A * B⁻¹ = B * A := by rw [h, mul_inv_cancel_right]
  have hq : A * B * A * B⁻¹ * A⁻¹ = B := by rw [hp, mul_inv_cancel_right]
  have hr : A * B * A * B⁻¹ * A⁻¹ * B⁻¹ = 1 := by rw [hq, mul_inv_cancel]
  refine ⟨?_, ?_, ?_⟩
  · calc
      foxDeriv α 0 trefoilRelator = 1 + (↑(A * B) : R) - ↑(A * B * A * B⁻¹ * A⁻¹) := by
        simp [trefoilRelator, foxDeriv, α] <;> noncomm_ring
      _ = _ := by rw [hq, Units.val_mul]; abel
  · calc
      foxDeriv α 1 trefoilRelator = (A : R) - ↑(A * B * A * B⁻¹) - ↑(A * B * A * B⁻¹ * A⁻¹ * B⁻¹) := by
        simp [trefoilRelator, foxDeriv, α] <;> noncomm_ring
      _ = _ := by rw [hr, hp, Units.val_one]; abel
  · have he : evalWord α trefoilRelator = 1 := by
      change A * (B * (A * (B⁻¹ * (A⁻¹ * (B⁻¹ * 1))))) = 1
      simpa only [mul_one, mul_assoc] using hr
    have hf := foxFund α trefoilRelator
    change foxDeriv α 0 trefoilRelator * ((α 0 : R) - 1) +
      foxDeriv α 1 trefoilRelator * ((α 1 : R) - 1) = 0
    simpa only [Fin.sum_univ_two, he, Units.val_one, sub_self] using hf

theorem seifertSymm {g : ℕ} (V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (h : Matrix.det (V - V.transpose) = 1) (R : Type) [CommRing R] :
    seifertAlexander V (1 : R) = 1 ∧
      ∀ u : Rˣ, (u : R) ^ (2 * g) * seifertAlexander V (↑(u⁻¹) : R) =
        seifertAlexander V (u : R) := by
  constructor
  · change Matrix.det (1 • V.map (Int.castRingHom R) - V.transpose.map (Int.castRingHom R)) = 1
    rw [one_smul, ← Matrix.map_sub _ (map_sub (Int.castRingHom R))]
    change Matrix.det ((Int.castRingHom R).mapMatrix (V - V.transpose)) = 1
    rw [← RingHom.map_det, h, map_one]
  · intro u
    let M := V.map (Int.castRingHom R)
    simp only [seifertAlexander, Matrix.transpose_map]
    change (u : R) ^ (2 * g) * Matrix.det ((↑(u⁻¹) : R) • M - M.transpose) =
      Matrix.det ((u : R) • M - M.transpose)
    calc
      _ = Matrix.det ((u : R) • ((↑(u⁻¹) : R) • M - M.transpose)) := by
        rw [Matrix.det_smul, Fintype.card_fin]
      _ = Matrix.det (-( ((u : R) • M - M.transpose).transpose)) := by
        rw [smul_sub, smul_smul, Units.mul_inv, one_smul, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_transpose, neg_sub]
      _ = _ := by
        simp only [Matrix.det_neg, Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul,
          Matrix.det_transpose]

end OMA.P_mo_417294

open OMA.P_mo_417294

theorem OMA.solution : type_of% @OMA.S_mo_417294.main := by
  refine ⟨fun R _ n α => ⟨foxAppend α, foxInv α, foxCancel α, foxFund α, foxComm α⟩,
    ⟨trefoilFox, ?_⟩, ⟨fun g => @seifertSymm g, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · intro h
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      norm_num [trefoilMatA, trefoilMatB, Matrix.mul_apply, Fin.sum_univ_two] at he
    · norm_num [trefoilMatA, Matrix.det_fin_two]
    · norm_num [trefoilMatB, Matrix.det_fin_two]
    · intro R _ t
      constructor <;>
        norm_num [trefoilMatA, trefoilMatB, Matrix.det_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [trefoilSeifert, Matrix.det_fin_two, Matrix.transpose_apply]
    · norm_num [figureEightSeifert, Matrix.det_fin_two, Matrix.transpose_apply]
    · intro R _ t
      constructor <;>
        norm_num [seifertAlexander, trefoilSeifert, figureEightSeifert, Matrix.det_fin_two,
          Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
