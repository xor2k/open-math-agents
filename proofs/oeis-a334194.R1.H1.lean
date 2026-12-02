import OMAReductions.R_oeis_a334194_R1
import Mathlib

namespace OMA.R_oeis_a334194_R1

private def firstPrime (candidates : List ℕ) : ℕ :=
  (candidates.find? fun p => decide p.Prime).getD 0

private def lowerPrime (n : ℕ) : ℕ := firstPrime (List.range n).reverse

private def upperPrime (n : ℕ) : ℕ := firstPrime (List.range' (n + 1) (251 - n))

/-- Primes on either side of each admissible integer in the finite range. -/
private theorem bracket (i : Fin 251) :
    3 ≤ i.val → i.val ≠ 7 → i.val ≠ 23 →
    (lowerPrime i.val).Prime ∧ (upperPrime i.val).Prime ∧
      lowerPrime i.val < i.val ∧ i.val < upperPrime i.val ∧
      (i.val - lowerPrime i.val) * (upperPrime i.val - i.val) < i.val := by
  revert i
  decide +kernel

end OMA.R_oeis_a334194_R1

theorem OMA.solution : OMA.R_oeis_a334194_R1.H1 := by
  intro n hn hn3 hn7 hn23 p q _hp _hq _hpn _hnq noPrimeLeft noPrimeRight
  obtain ⟨haPrime, hbPrime, han, hnb, hprod⟩ :=
    R_oeis_a334194_R1.bracket ⟨n, Nat.lt_succ_of_le hn⟩ hn3 hn7 hn23
  have ha : R_oeis_a334194_R1.lowerPrime n ≤ p :=
    le_of_not_gt fun h => noPrimeLeft _ h han haPrime
  have hb : q ≤ R_oeis_a334194_R1.upperPrime n :=
    le_of_not_gt fun h => noPrimeRight _ hnb h hbPrime
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le_sub_left ha n)
    (Nat.sub_le_sub_right hb n)) hprod
