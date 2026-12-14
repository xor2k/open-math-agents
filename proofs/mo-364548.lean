import OMAStatements.S_mo_364548

open OMA.S_mo_364548
open scoped Kronecker

namespace SpinCalc

variable {m : ℕ} (s : SpinAction m)

private theorem moveGen (i : Fin (2*m)) (l : List (Fin (2*m))) (h : l.Nodup) :
    s.c i * (l.map s.c).prod =
      if (l.length % 2 = 0 ↔ i ∉ l) then (l.map s.c).prod * s.c i
      else -((l.map s.c).prod * s.c i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp h
    specialize ih hl
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.mem_cons]
    by_cases hij : i = j
    · subst j
      rw [← mul_assoc, mul_assoc (s.c i) (s.c i), ih]
      split_ifs <;> simp only [mul_neg, mul_assoc] <;> grind
    · rw [← mul_assoc, s.anti i j hij, neg_mul, mul_assoc, ih]
      split_ifs <;> simp only [mul_neg, neg_neg, mul_assoc] <;> grind

private theorem squareWord (l : List (Fin (2*m))) (h : l.Nodup) :
    (l.map s.c).prod * (l.map s.c).prod =
      (-1 : ℂ) ^ ((l.length + 1) / 2) • (1 : Mat (2^m)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, moveGen s i l hl]
    split
    · next he =>
        have e : (l.length + 1 + 1) / 2 = (l.length + 1) / 2 + 1 := by
          have := he.mpr hi
          omega
        rw [mul_assoc _ (s.c i) (s.c i), s.sq, mul_neg, mul_one, neg_mul, ih hl, e, pow_succ]
        simp
    · next he =>
        have e : (l.length + 1 + 1) / 2 = (l.length + 1) / 2 := by
          have ht : l.length % 2 ≠ 0 := fun ht => he (iff_of_true ht hi)
          omega
        rw [neg_mul, mul_assoc _ (s.c i) (s.c i), s.sq, mul_neg, mul_one, neg_neg, ih hl, e]

private theorem lowerTrace (J : Finset (Fin (2*m))) (h : J ≠ Finset.univ) :
    Matrix.trace (word s Finset.univ * word s J) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (J.card % 2 = 0 ↔ i ∉ J) := by
    by_cases he : J.card % 2 = 0
    · obtain ⟨i, hi⟩ := show ∃ i, i ∉ J from by
        by_contra! hall
        exact h (Finset.eq_univ_of_forall hall)
      exact ⟨i, iff_of_true he hi⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
      exact ⟨i, iff_of_false he (not_not.mpr hi)⟩
  have hj : s.c i * word s J = word s J * s.c i := by
    unfold word
    rw [moveGen s i _ (Finset.sort_nodup _ _), if_pos]
    simpa using hi
  have hu : s.c i * word s Finset.univ = -(word s Finset.univ * s.c i) := by
    unfold word
    rw [moveGen s i _ (Finset.sort_nodup _ _), if_neg]
    simp
  let X := word s Finset.univ * word s J
  have hx : s.c i * X = -(X * s.c i) := by
    dsimp [X]
    rw [← mul_assoc, hu, neg_mul, mul_assoc, hj, mul_assoc]
  have ht := Matrix.trace_mul_comm (s.c i * X) (s.c i)
  rw [← mul_assoc (s.c i) (s.c i), s.sq, neg_mul, one_mul, hx, neg_mul,
      mul_assoc, s.sq, mul_neg, mul_one, neg_neg, Matrix.trace_neg] at ht
  change Matrix.trace X = 0
  linear_combination ht / 2

private theorem spinTrace (a : SymbolCoeffs m) :
    Matrix.trace (chirality s * spinActionOf s a) =
      (-2 * Complex.I) ^ m * berezin a := by
  have hs : word s Finset.univ * word s Finset.univ =
      (-1 : ℂ)^m • (1 : Mat (2^m)) := by
    unfold word
    rw [squareWord s _ (Finset.sort_nodup _ _)]
    simp only [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
    rw [show (2*m+1)/2 = m by omega]
  unfold chirality spinActionOf berezin
  rw [smul_mul_assoc, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
      Finset.sum_eq_single Finset.univ]
  · rw [mul_smul_comm, hs, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [smul_eq_mul, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (-2 : ℂ) * Complex.I = (-1) * 2 * Complex.I by ring, mul_pow, mul_pow]
    ring
  · intro J _ hJ
    rw [mul_smul_comm, Matrix.trace_smul, lowerTrace s J hJ, smul_zero]
  · simp

end SpinCalc

theorem OMA.solution : type_of% @OMA.S_mo_364548.main := by
  intro m d s g hg a b
  dsimp only [supertrace]
  have ht : Matrix.trace (g * (g * b * g)) = Matrix.trace (g * b) := by
    rw [← mul_assoc, ← mul_assoc, hg, one_mul, Matrix.trace_mul_comm]
  rw [mul_add, Matrix.trace_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, SpinCalc.spinTrace]
  rw [mul_smul_comm, mul_smul_comm, mul_add, mul_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, ht]
  simp only [smul_eq_mul]
  ring
