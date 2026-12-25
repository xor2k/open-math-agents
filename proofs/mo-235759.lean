import OMAStatements.S_mo_235759
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_235759

lemma writhe_cons (a : Gen3) (w : BraidWord3) : writhe (a :: w) = genWrithe a + writhe w := by
  simp [writhe]

lemma burau_cons (a : Gen3) (w : BraidWord3) : burauMat (a :: w) = genBurau a * burauMat w := by
  simp [burauMat]

lemma det_burau (w : BraidWord3) : Matrix.det (burauMat w) = 1 := by
  induction w with
  | nil => simp [burauMat]
  | cons a w ih =>
    rw [burau_cons, Matrix.det_mul, ih]
    cases a <;> simp [genBurau, Matrix.det_fin_two]

lemma mirror_mirror (w : BraidWord3) : mirror (mirror w) = w := by
  have h : genMirror ∘ genMirror = id := by funext a; cases a <;> rfl
  simp [mirror, h]

lemma rot_rot (w : BraidWord3) : rot180 (rot180 w) = w := by
  have h : genSwap ∘ genSwap = id := by funext a; cases a <;> rfl
  simp [rot180, h]

lemma writhe_mirror (w : BraidWord3) : writhe (mirror w) = -writhe w := by
  induction w with
  | nil => simp [writhe, mirror]
  | cons a w ih =>
    have : mirror (a :: w) = genMirror a :: mirror w := rfl
    rw [this, writhe_cons, writhe_cons, ih]
    cases a <;> simp [genMirror, genWrithe] <;> ring

lemma writhe_rot (w : BraidWord3) : writhe (rot180 w) = writhe w := by
  have h : genWrithe ∘ genSwap = genWrithe := by funext a; cases a <;> rfl
  simp [writhe, rot180, h, List.sum_reverse]

lemma writhe_parity (w : BraidWord3) : ∃ m : ℤ, writhe w = w.length + 2 * m := by
  induction w with
  | nil => exact ⟨0, by simp [writhe]⟩
  | cons a w ih =>
    obtain ⟨m, hm⟩ := ih
    rw [writhe_cons, hm]
    cases a
    · exact ⟨m, by simp [genWrithe]; ring⟩
    · exact ⟨m - 1, by simp [genWrithe]; ring⟩
    · exact ⟨m, by simp [genWrithe]; ring⟩
    · exact ⟨m - 1, by simp [genWrithe]; ring⟩

lemma alt_len (k : ℕ) : (altBraid k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [altBraid, ih]; ring

lemma alt_writhe (k : ℕ) : writhe (altBraid k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change writhe (.s1 :: .s2Inv :: altBraid k) = 0
    rw [writhe_cons, writhe_cons, ih]; rfl

lemma alt_comm (k : ℕ) : mirror (altBraid k) ++ [.s1Inv, .s2] =
    [.s1Inv, .s2] ++ mirror (altBraid k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change .s1Inv :: .s2 :: (mirror (altBraid k) ++ [.s1Inv, .s2]) = _
    rw [ih]; rfl

lemma alt_mirror (k : ℕ) : mirror (altBraid k) = rot180 (altBraid k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : rot180 (altBraid (k+1)) = rot180 (altBraid k) ++ [.s1Inv, .s2] := by
      simp [rot180, altBraid, genSwap]
    rw [h, ← ih, alt_comm]; rfl

lemma alt_burau (k : ℕ) : burauMat (altBraid (k+1)) =
    !![(Nat.fib (2 * k + 3) : ℤ), (Nat.fib (2 * k + 2) : ℤ);
       (Nat.fib (2 * k + 2) : ℤ), (Nat.fib (2 * k + 1) : ℤ)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    change burauMat (.s1 :: .s2Inv :: altBraid (k+1)) = _
    rw [burau_cons, burau_cons, ih]
    have h1 : Nat.fib (2*k+3) = Nat.fib (2*k+1) + Nat.fib (2*k+2) := Nat.fib_add_two
    have h2 : Nat.fib (2*k+4) = Nat.fib (2*k+2) + Nat.fib (2*k+3) := Nat.fib_add_two
    have h3 : Nat.fib (2*k+5) = Nat.fib (2*k+3) + Nat.fib (2*k+4) := Nat.fib_add_two
    rw [show 2*(k+1)+3 = 2*k+5 by ring, show 2*(k+1)+2 = 2*k+4 by ring,
      show 2*(k+1)+1 = 2*k+3 by ring, h3, h2, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [genBurau, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma det_sub (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M.det = 1) :
    (M - 1).det = -(M 0 0 + M 1 1 - 2) := by
  rw [Matrix.det_fin_two] at *
  simp
  linarith

lemma alt_closure (k : ℕ) : closureDet (altBraid (k+1)) =
    ((Nat.fib (2 * k + 3) : ℤ) + (Nat.fib (2 * k + 1) : ℤ) - 2).natAbs := by
  rw [closureDet, det_sub _ (det_burau _), Int.natAbs_neg, alt_burau]
  simp

lemma act_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℝ) :
    actR3 (A * B) v = actR3 A (actR3 B v) := by
  have h : (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [actR3, h, Matrix.mulVec_mulVec]

lemma act_one (v : Fin 3 → ℝ) : actR3 1 v = v := by
  simp [actR3]

lemma image_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (T : Set (Fin 3 → ℝ)) :
    actR3 (A * B) '' T = actR3 A '' (actR3 B '' T) := by
  rw [Set.image_image]; simp only [act_mul]

lemma image_one (T : Set (Fin 3 → ℝ)) : actR3 1 '' T = T := by
  simp [act_one]

lemma act_axis (M : Matrix (Fin 3) (Fin 3) ℤ) (f : Fin 3 → Fin 3) (g : Fin 3 → Bool)
    (h : ∀ i j, M j i = if j = f i then (if g i then 1 else -1) else 0) :
    ∀ v ∈ axisEndSet, actR3 M v ∈ axisEndSet := by
  rintro v ⟨i, s, rfl⟩
  refine ⟨f i, (s == g i), ?_⟩
  funext j
  have : actR3 M (axisEnd i s) j = (M j i : ℝ) * (if s then 1 else -1) := by
    simp [actR3, axisEnd, Matrix.mulVec, dotProduct]
  rw [this, h]
  unfold axisEnd
  by_cases hj : j = f i <;> cases s <;> cases g i <;> simp [hj]

end OMA_Helpers

open OMA.S_mo_235759 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_235759.main := by
  refine ⟨⟨by decide, fun w => ⟨det_burau w, mirror_mirror w, rot_rot w, writhe_mirror w,
    writhe_rot w⟩, ?_⟩, ⟨fun k => ⟨alt_len k, alt_writhe k, alt_mirror k⟩, ?_, ?_, ?_⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩, ?_, ?_⟩⟩
  · intro w h
    rw [writhe_mirror, writhe_rot] at h
    have h0 : writhe w = 0 := by omega
    obtain ⟨m, hm⟩ := writhe_parity w
    exact ⟨h0, Nat.even_iff.mpr (by omega)⟩
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨alt_burau k, alt_closure k⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show k + 2 = (k + 1) + 1 from rfl, alt_closure]
    have h1 : Nat.fib 5 ≤ Nat.fib (2*(k+1)+3) := Nat.fib_mono (by omega)
    have h2 : Nat.fib 3 ≤ Nat.fib (2*(k+1)+1) := Nat.fib_mono (by omega)
    have e1 : Nat.fib 5 = 5 := by decide
    have e2 : Nat.fib 3 = 2 := by decide
    omega
  · intro v hv
    exact ⟨act_axis _ id ![true, true, false] (by decide) v hv,
      act_axis _ ![1, 0, 2] ![true, true, false] (by decide) v hv,
      act_axis _ ![1, 0, 2] ![true, false, false] (by decide) v hv⟩
  · intro R Q hR dR hQ dQ
    have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
    refine ⟨?_, by simp [Matrix.det_mul, dR, dQ], fun T => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q, hQ', Matrix.one_mul, hR]
    · rw [image_mul, ← h, ← image_mul, hQ, image_one]
    · conv_lhs => rw [← h]
      rw [← image_mul, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
      simp [actR3, rotoreflS4, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
