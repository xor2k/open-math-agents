import OMAStatements.S_mo_108612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  apply (Set.finite_Iic (n * (n+1).factorial)).subset
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_Iic]
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · exact Nat.zero_le _
  have hn : 0 < n := by rw [← hx]; exact Nat.totient_pos.mpr hx0
  apply Nat.le_of_dvd (by positivity)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases k with _ | k
  · simp
  have h1 : Nat.totient (p^(k+1)) ∣ n := hx ▸ Nat.totient_dvd_of_dvd hpk
  rw [Nat.totient_prime_pow_succ hp] at h1
  have h2 : p ^ k ∣ n := Dvd.dvd.trans (Dvd.intro _ rfl) h1
  have h3 : p - 1 ≤ n := Nat.le_of_dvd hn (Dvd.dvd.trans (Dvd.intro_left _ rfl) h1)
  have h4 : p ∣ (n+1).factorial := Nat.dvd_factorial hp.pos (by omega)
  rw [pow_succ]
  exact Nat.mul_dvd_mul h2 h4
