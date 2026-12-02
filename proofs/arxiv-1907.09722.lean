import OMAStatements.S_arxiv_1907_09722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722.main := by
  intro m
  unfold OMA.S_arxiv_1907_09722.starNearChromatic
  have := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin m)))
    (fun r : ℕ => MvPolynomial.C (((-1 : ℚ) ^ r + 1) / 2) * MvPolynomial.X (r + 1) * MvPolynomial.X 1 ^ (m - r) : ℕ → MvPolynomial ℕ ℚ)

  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : Even r
  · have h2 : ((-1 : ℚ) ^ r + 1) / 2 = 1 := by rw [h.neg_one_pow]; norm_num
    rw [if_pos h, h2, map_one, one_mul, nsmul_eq_mul, mul_assoc, map_natCast]
  · have : (-1 : ℚ) ^ r = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)
    simp [h, this]
