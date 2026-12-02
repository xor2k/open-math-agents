import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1
import Mathlib

/-! Residue-window normalization: for an odd composite `n > 1` and a prime `p ≥ 5` coprime to `n`
with `p ∤ n² - 1`, we have `3 ≤ minFac n`, `21 ≤ n`, `p % 6 ∈ {1,5}` and `2 ≤ n % p ≤ p - 2`;
a prime power `q ^ k` with `q` prime and `k ≥ 1` is a prime power. -/


theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1
  intro h n p hn hnp hodd hp hp5 hcop hle hdiv
  have hmin : 3 ≤ n.minFac := by
    have hpr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : n.minFac ≠ 2 := by
      intro h2
      have : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
    have := hpr.two_le
    omega
  have hn21 : 21 ≤ n := by
    have : 7 ≤ p + 2 := by omega
    calc 21 ≤ (p + 2) * 3 := by omega
      _ ≤ (p + 2) * n.minFac := Nat.mul_le_mul_left _ hmin
      _ ≤ n := hle
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p ≠ 2 := by omega
    have h3 : p ≠ 3 := by omega
    have h2' : ¬ 2 ∣ p := fun d => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm
    have h3' : ¬ 3 ∣ p := fun d => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
    omega
  have hpos : 0 < p := hp.pos
  have hmod : n % p < p := Nat.mod_lt _ hpos
  have h0 : n % p ≠ 0 := by
    intro h0
    have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
    have := Nat.eq_one_of_dvd_coprimes hcop hd (dvd_refl p)
    omega
  have h1 : n % p ≠ 1 := by
    intro h1
    apply hdiv
    have : n ≡ 1 [MOD p] := by simpa [Nat.ModEq] using h1.trans (Nat.mod_eq_of_lt hp.one_lt).symm
    have h2 : n ^ 2 ≡ 1 ^ 2 [MOD p] := this.pow 2
    simpa using (Nat.modEq_iff_dvd' (by nlinarith)).mp h2.symm
  have h3 : n % p + 1 ≠ p := by
    intro h3
    apply hdiv
    have hd : p ∣ n + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt, h3]
      simp
    have e : n ^ 2 - 1 = (n + 1) * (n - 1) := by
      obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show (b+1)^2 - 1 = b * (b+2) by
        have : (b+1)^2 = b*(b+2) + 1 := by ring
        omega]
      ring
    rw [e]
    exact Dvd.dvd.mul_right hd _
  obtain ⟨q, k, hq, hk, hqk, hnd⟩ := h n p hn21 hnp hodd hmin hp hp6 (by omega) (by omega) hle
  exact ⟨q ^ k, (hq.isPrimePow.pow (by omega)), hqk, hnd⟩
