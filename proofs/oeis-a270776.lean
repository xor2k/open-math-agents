import OMAStatements.S_oeis_a270776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a270776.main := by
  intro n k ε hn _ _ _ _
  have hne : {q : ℕ | q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1}.Nonempty := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    refine ⟨p, hp, ?_⟩
    have h2 := hp.two_le
    have hd : p ∣ n ^ (p - 1) := dvd_pow hpn (by omega)
    intro h
    have h3 : p ∣ n ^ (p - 1) % p ^ 2 := by
      exact (Nat.dvd_mod_iff (dvd_pow_self p (by norm_num))).2 hd
    rw [h] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  exact ⟨sInf _, Nat.sInf_mem hne, fun q hq => Nat.sInf_le hq⟩
