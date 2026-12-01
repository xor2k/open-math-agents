import OMAStatements.S_arxiv_2511_17811

open OMA.S_arxiv_2511_17811
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_17811.main := by
  intro P _ _ stabilizerOrder positive coinvariant divides squareZero
  let weighted := invariantDifferential stabilizerOrder coinvariant
  have clearEntry (q p : P) :
      weighted q p * stabilizerOrder p = stabilizerOrder q * coinvariant q p := by
    by_cases h : coinvariant q p = 0
    · simp [weighted, invariantDifferential, h]
    · change (stabilizerOrder q / stabilizerOrder p * coinvariant q p) *
        stabilizerOrder p = stabilizerOrder q * coinvariant q p
      rw [mul_right_comm, Int.ediv_mul_cancel (divides q p h)]
  apply Matrix.ext
  intro q p
  change (weighted * weighted) q p = 0
  have entryZero : (coinvariant * coinvariant) q p = 0 :=
    congrArg (fun M : Matrix P P ℤ => M q p) squareZero
  have clearSquare : (weighted * weighted) q p * stabilizerOrder p = 0 := by
    calc
      (weighted * weighted) q p * stabilizerOrder p =
          ∑ r : P, (weighted q r * weighted r p) * stabilizerOrder p := by
        rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ r : P, stabilizerOrder q * (coinvariant q r * coinvariant r p) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [mul_assoc, clearEntry r p, ← mul_assoc, clearEntry q r, mul_assoc]
      _ = stabilizerOrder q * (coinvariant * coinvariant) q p := by
        rw [Matrix.mul_apply, Finset.mul_sum]
      _ = 0 := by rw [entryZero, mul_zero]
  exact (mul_eq_zero.mp clearSquare).resolve_right (ne_of_gt (positive p))
