import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4
import Mathlib

/-! The mod-four criterion for powers of two and the resulting five-adic prime-count bound. -/

open scoped BigOperators

private theorem mod_four_eq_two_iff_five_dvd_two_pow_add_one (a : ℕ) :
    a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1 := by
  have hcycle : 2 ^ 4 ≡ 1 [MOD 5] := by decide
  have hpow : 2 ^ a ≡ 2 ^ (a % 4) [MOD 5] := calc
    2 ^ a = 2 ^ (a % 4) * (2 ^ 4) ^ (a / 4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (a % 4) [MOD 5] := by
      simpa only [one_pow, mul_one] using (hcycle.pow (a / 4)).mul_left (2 ^ (a % 4))
  have hadd := hpow.add_right 1
  change (2 ^ a + 1) % 5 = (2 ^ (a % 4) + 1) % 5 at hadd
  rw [Nat.dvd_iff_mod_eq_zero, hadd]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hn h5 hbalance
  have hp : Nat.Prime 5 := by decide
  have hmod := mod_four_eq_two_iff_five_dvd_two_pow_add_one (padicValNat 2 n)
  refine ⟨(hp.dvd_iff_one_le_factorization hn.2.ne').mp h5, hmod, ?_⟩
  have htwo :
      (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
        (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with ha
    · apply (hp.dvd_iff_one_le_factorization (by positivity)).mp
      simpa only [add_comm 1] using hmod.mp ha
    · exact Nat.zero_le _
  have hcount :
      (((n.primeFactors.erase 2).erase 5).filter
          (fun p => p ^ n.factorization p % 5 = 4)).card ≤
        ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with hr
    · apply (hp.dvd_iff_one_le_factorization (by positivity)).mp
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hr]
    · exact Nat.zero_le _
  rw [hbalance]
  simpa only [Nat.add_comm] using Nat.add_le_add hcount htwo
