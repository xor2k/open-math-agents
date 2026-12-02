import OMAStatements.S_mo_166303

namespace OMA

open S_mo_166303 Finset

private def positions (n : ℕ) : Finset (ℕ × ℕ) :=
  range n ×ˢ Icc 1 n

private def occurs {n : ℕ} (k : ℕ) (w : Fin n → Bool) (p : ℕ × ℕ) : Prop :=
  p.1 + k * p.2 ≤ n ∧ ∀ j < k * p.2, letter w (p.1 + j) = letter w (p.1 + j % p.2)

private instance {n : ℕ} (k : ℕ) (w : Fin n → Bool) (p : ℕ × ℕ) :
    Decidable (occurs k w p) := by
  unfold occurs
  infer_instance

private def firstTotal (n k : ℕ) : ℕ :=
  ∑ p ∈ positions n, (univ.filter fun w : Fin n → Bool => occurs k w p).card

private def jointTotal (n a b : ℕ) : ℕ :=
  ∑ p ∈ positions n, ∑ q ∈ positions n,
    (univ.filter fun w : Fin n → Bool => occurs a w p ∧ occurs b w q).card

/-- An occurrence count is the sum of the indicators of its possible occurrences. -/
private lemma occ_eq_sum {n : ℕ} (k : ℕ) (w : Fin n → Bool) :
    occ k w = ∑ p ∈ positions n, if occurs k w p then 1 else 0 :=
  card_filter _ _

private lemma sum_occ (n k : ℕ) :
    (∑ w : Fin n → Bool, occ k w) = firstTotal n k := by
  simp_rw [occ_eq_sum]
  rw [sum_comm]
  simp only [sum_boole, firstTotal, Nat.cast_id]

/-- A product of occurrence indicators is the indicator of their intersection.
Adapted from `indicator_mul_sum` in proofs/Erdos653.erdos_653.R2.H1.lean. -/
private lemma sum_occ_mul (n a b : ℕ) :
    (∑ w : Fin n → Bool, occ a w * occ b w) = jointTotal n a b := by
  simp_rw [occ_eq_sum, sum_mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Fin n → Bool)))]
  unfold jointTotal
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have h (w : Fin n → Bool) :
      (if occurs a w p then 1 else 0) * (if occurs b w q then 1 else 0) =
        (if occurs a w p ∧ occurs b w q then 1 else 0 : ℕ) := by
    split_ifs <;> simp_all
  simp_rw [h, sum_boole, Nat.cast_id]

private lemma cov_eq_totals (n a b : ℕ) :
    cov n a b =
      (jointTotal n a b : ℚ) / 2 ^ n -
        ((firstTotal n a : ℚ) / 2 ^ n) * ((firstTotal n b : ℚ) / 2 ^ n) := by
  unfold cov
  rw [← sum_occ_mul, ← sum_occ, ← sum_occ]
  simp only [Nat.cast_sum, Nat.cast_mul]

end OMA

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_166303.main := by
  simp only [OMA.cov_eq_totals]
  decide +kernel
