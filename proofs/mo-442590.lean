import OMAStatements.S_mo_442590
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace OMA.Mo442590

open OMA.S_mo_442590
open scoped BigOperators

private theorem sum_eq (n : ℕ) (f : Fin n → ℚ) :
    finSumQ n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih => rw [finSumQ, Fin.sum_univ_succ, ih]

private theorem matrix_bracket {n : ℕ} (A B : Fin n → Fin n → ℚ) :
    Matrix.of (matNBracket A B) = Matrix.of A * Matrix.of B - Matrix.of B * Matrix.of A := by
  apply Matrix.ext
  intro i j
  simp [matNBracket, matNMul, Matrix.mul_apply, sum_eq]

private theorem weight {n : ℕ} (H A B : Fin n → Fin n → ℚ) (lam mu : ℚ)
    (ha : ∀ i j, matNBracket H A i j = lam * A i j)
    (hb : ∀ i j, matNBracket H B i j = mu * B i j) :
    ∀ i j, matNBracket H (matNBracket A B) i j =
      (lam + mu) * matNBracket A B i j := by
  let h := Matrix.of H
  let a := Matrix.of A
  let b := Matrix.of B
  have ha' : h * a - a * h = lam • a := by
    change Matrix.of H * Matrix.of A - Matrix.of A * Matrix.of H = lam • Matrix.of A
    rw [← matrix_bracket]
    exact Matrix.ext ha
  have hb' : h * b - b * h = mu • b := by
    change Matrix.of H * Matrix.of B - Matrix.of B * Matrix.of H = mu • Matrix.of B
    rw [← matrix_bracket]
    exact Matrix.ext hb
  have hw : h * (a * b - b * a) - (a * b - b * a) * h =
      (lam + mu) • (a * b - b * a) := by
    calc
      _ = ((h * a - a * h) * b - b * (h * a - a * h)) +
          (a * (h * b - b * h) - (h * b - b * h) * a) := by noncomm_ring
      _ = _ := by
        rw [ha', hb']
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, add_smul]
  have hw' : Matrix.of (matNBracket H (matNBracket A B)) =
      (lam + mu) • Matrix.of (matNBracket A B) := by
    rw [matrix_bracket H, matrix_bracket A B]
    exact hw
  intro i j
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) hw'

private theorem contact (f : FPS3) (a b c : ℕ) :
    vfBracket vf1 vf2 f a b c = -(dz3 f a b c) := by
  cases b <;> simp [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3, Nat.cast_succ]
  all_goals ring

end OMA.Mo442590

open OMA.S_mo_442590 OMA.Mo442590 in
theorem OMA.solution : type_of% @OMA.S_mo_442590.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨contact, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, sl2H, sl2X]
  · norm_num [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, sl2H, sl2Y]
  · norm_num [mat2Bracket, mat2Mul, mat2Sub, sl2H, sl2X, sl2Y]
  · intro a b
    simp [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, sl2X]
  · intro a b
    simp [mat2Bracket, mat2Mul, mat2Sub, mat2Smul, sl2Y]
  · intro a₁ a₂ b₁ b₂
    refine ⟨2 * (a₂ * b₁ - a₁ * b₂), 0, ?_⟩
    simp [mat2Bracket, mat2Mul, mat2Sub, mat2Add, mat2Smul, sl2H, sl2X,
      Prod.mk.injEq] <;> (repeat' constructor) <;> ring
  · intro a₁ a₂ b₁ b₂
    refine ⟨-2 * (a₂ * b₁ - a₁ * b₂), 0, ?_⟩
    simp [mat2Bracket, mat2Mul, mat2Sub, mat2Add, mat2Smul, sl2H, sl2Y,
      Prod.mk.injEq] <;> (repeat' constructor) <;> ring
  · rintro ⟨a, b, hab⟩
    have h := congrArg (fun M : Mat2 => M.1.1) hab
    norm_num [mat2Bracket, mat2Mul, mat2Sub, mat2Add, mat2Smul, sl2X, sl2Y] at h
  · intro n H A B lam mu ha hb
    exact ⟨weight H A B lam mu ha hb, add_neg, add_pos, add_nonpos, add_nonneg⟩
  · intros
    exact sub_self _
  · intros
    exact sub_self _
  · rintro ⟨p, q, hpq⟩
    let f : FPS3 := fun _ _ c => if c = 1 then 1 else 0
    have h := hpq f 0 0 0
    rw [contact] at h
    norm_num [fps3Mul, finSumQ, vf1, vf2, dx3, dy3, dz3, mulY3, f] at h
  · rintro ⟨phi, hx, hy⟩
    have hx' := congrFun (congrFun hx 0) 1
    have hy' := congrFun (congrFun hy 1) 0
    norm_num [dx2, dy2, coordY2] at hx' hy'
    rw [hy'] at hx'
    exact zero_ne_one hx'
