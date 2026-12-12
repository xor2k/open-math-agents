import OMAStatements.S_mo_237129
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OMA.S_mo_237129.Proof

lemma smul_idempotent_pow {A : Type} [Ring A] [Algebra ℂ A] {p : A} (hp : p * p = p)
    (z : ℂ) : ∀ n : ℕ, (z • p) ^ (n + 1) = z ^ (n + 1) • p
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, smul_idempotent_pow hp z n, smul_mul_smul_comm, hp, ← pow_succ]

lemma exp_smul_idempotent {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {p : A} (hp : p * p = p) (z : ℂ) :
    NormedSpace.exp (z • p) = 1 + (Complex.exp z - 1) • p := by
  have hs := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp z)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    ← Complex.exp_eq_exp_ℂ] at hs
  rw [NormedSpace.exp_eq_tsum ℂ]
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul, add_sub_cancel_left, smul_idempotent_pow hp, ← mul_smul]
  simpa only [div_eq_inv_mul] using hs.smul_const p

lemma one_add_sub_one_smul_mul {A : Type} [Ring A] [Algebra ℂ A] {p : A} (hp : p * p = p)
    (c d : ℂ) :
    (1 + (c - 1) • p) * (1 + (d - 1) • p) = 1 + (c * d - 1) • p := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hp, add_assoc,
    ← add_smul, ← add_smul]
  congr 2
  ring

end OMA.S_mo_237129.Proof

open OMA.S_mo_237129.Proof

theorem OMA.solution : type_of% @OMA.S_mo_237129.main := by
  intro A _ _ _ _ _ p hp hstar γ
  have hclosed : ∀ t : ℝ,
      γ t = 1 + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) • p :=
    fun t => exp_smul_idempotent hp _
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := by
    rw [hclosed, hclosed, hclosed, one_add_sub_one_smul_mul hp, Complex.ofReal_add,
      mul_add, Complex.exp_add]
  have hzero : γ 0 = 1 := by simp [hclosed]
  refine ⟨hclosed, hadd, hzero, ?_, ?_⟩
  · simp [hclosed, Complex.exp_two_pi_mul_I]
  · intro t
    have hneg : star (γ t) = γ (-t) := by
      simp only [hclosed, star_add, star_one, star_smul, hstar, star_sub, Complex.star_def,
        ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg, mul_neg, neg_mul]
    rw [hneg, ← hadd, ← hadd, neg_add_cancel, add_neg_cancel, hzero]
    exact ⟨rfl, rfl⟩
