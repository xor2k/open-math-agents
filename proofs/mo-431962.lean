import OMAStatements.S_mo_431962
import Mathlib

open OMA.S_mo_431962

namespace FrobProof

private theorem powers (p : Int) (m : Nat) (v : Int × Int) :
    intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) ∧
    intFrobPow p (2 * m + 1) v = (p ^ (m + 1) * v.2, p ^ m * v.1) := by
  have even : intFrobPow p (2 * m) v = (p ^ m * v.1, p ^ m * v.2) := by
    induction m with
    | zero => simp [intFrobPow]
    | succ m ih =>
      rw [Nat.mul_succ]
      simp only [intFrobPow, ih, pow_succ', mul_assoc]
  exact ⟨even, by simp only [intFrobPow, even, pow_succ', mul_assoc]⟩

private theorem strictPower (p : Int) (hp : 2 ≤ p) (m : Nat) :
    ¬ p ^ (m + 1) ∣ p ^ m := by
  intro h
  exact (pow_lt_pow_right₀ (show 1 < p by omega) (Nat.lt_succ_self m)).not_ge
    (Int.le_of_dvd (pow_pos (by omega : 0 < p) m) h)

private theorem nilpotence (p : Int) (n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∀ v : Int × Int, zeroModPair (p ^ n) (intFrobPow p (2 * n) v)) ∧
    ¬ zeroModPair (p ^ n) (intFrobPow p (2 * n - 1) (1, 0)) := by
  constructor
  · intro v
    rw [(powers p n v).1]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · cases n with
    | zero => omega
    | succ m =>
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, (powers p m (1, 0)).2]
      intro h
      exact strictPower p hp m (by simpa using h.2)

end FrobProof

open FrobProof

theorem OMA.solution : type_of% @OMA.S_mo_431962.main := by
  refine ⟨?_, ?_, ?_, powers, nilpotence, ?_⟩
  · intro R _ W v a b
    have hv : W.σInv (W.p * W.σ v.2) = W.p * v.2 := by
      simpa only [W.σ_mul, W.σ_p] using W.σ_left (W.p * v.2)
    simp only [frob11, versch11, sympPairing, sub_eq_add_neg, W.σ_add,
      W.σ_neg, W.σ_mul, W.σ_p, W.σ_left, W.σ_right, hv]
    exact ⟨trivial, trivial, by ring, by ring⟩
  · intro R _ W a c ha hc v
    have inj : Function.Injective W.σ := Function.LeftInverse.injective W.σ_left
    constructor
    · apply Prod.ext <;>
        simp only [quatEnd, frob11, W.σ_add, W.σ_mul, W.σ_p, ha, hc] <;> ring
    · apply Prod.ext <;> apply inj <;>
        simp only [quatEnd, versch11, W.σ_add, W.σ_mul, W.σ_p, W.σ_right, ha, hc] <;> ring
  · intro M F V pmul e hFV hVF he
    exact ⟨rfl, (congrArg F he).trans (hFV e), he.symm, hVF e⟩
  · intro p hp
    obtain ⟨h4, h3⟩ := nilpotence p 2 hp (by decide)
    refine ⟨?_, h4, h3, ?_⟩
    · intro v
      exact ⟨fun h => h.2, fun h => ⟨dvd_mul_right p v.2, h⟩⟩
    · intro h
      exact strictPower p hp 1 (by simpa using h.1)
