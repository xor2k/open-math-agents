import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib

/-! The Euclidean triangle with parameters $2p,1$ has area
$2p(2p-1)(2p+1)$. Dividing its sides by the square root of the square factor gives a
triangle of squarefree area. -/

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H2 := by
  intro p hp ho
  have hp2 := hp.two_le
  have hpodd := Nat.odd_iff.mp ho
  have hle : 1 ≤ 2 * p := by omega
  let M := 2 * p * (2 * p - 1) * (2 * p + 1)
  have hM : 0 < M := by
    have : 0 < 2 * p - 1 := by omega
    dsimp [M]
    positivity
  obtain ⟨n, d, hn, hd, heq, hs⟩ := Nat.sq_mul_squarefree_of_pos hM
  refine ⟨n, d, hn, hd, heq, hs, ?_, ?_, ?_⟩
  · -- The prime p occurs exactly once in M.
    have htwo : ¬ p ∣ 2 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hminus : ¬ p ∣ 2 * p - 1 := by
      intro h
      have h' := Nat.dvd_sub (dvd_mul_left p 2) h
      have hsub : 2 * p - (2 * p - 1) = 1 := by omega
      exact hp.ne_one (Nat.dvd_one.mp (hsub ▸ h'))
    have hplus : ¬ p ∣ 2 * p + 1 := by
      intro h
      have h' := Nat.dvd_sub h (dvd_mul_left p 2)
      exact hp.ne_one (by simpa using h')
    have hfactor : M = p * (2 * ((2 * p - 1) * (2 * p + 1))) := by
      dsimp [M]
      ring
    have hpM : p ∣ M := ⟨_, hfactor⟩
    have hpd : ¬ p ∣ d := by
      intro h
      have hsq : p * p ∣ M := by
        rw [← heq, pow_two]
        exact dvd_mul_of_dvd_left (mul_dvd_mul h h) n
      rw [hfactor, mul_dvd_mul_iff_left hp.ne_zero] at hsq
      simp only [hp.dvd_mul, htwo, hminus, hplus, or_self] at hsq
    rw [← heq] at hpM
    exact (hp.dvd_mul.mp hpM).resolve_left (fun h => hpd (hp.dvd_of_dvd_pow h))
  · -- Removing an odd square preserves the residue modulo eight.
    have hmod : M % 8 = (6 * p) % 8 := by
      apply (ZMod.natCast_eq_natCast_iff M (6 * p) 8).mp
      push_cast [M, Nat.cast_sub hle]
      have h : ∀ x : ZMod 8, 2 * x * (2 * x - 1) * (2 * x + 1) = 6 * x := by decide
      exact h (p : ZMod 8)
    have hfour : ¬ 4 ∣ M := by
      intro h
      have hm := Nat.dvd_iff_mod_eq_zero.mp h
      omega
    have hdodd : Odd d := by
      apply Nat.not_even_iff_odd.mp
      intro h
      have htwo := even_iff_two_dvd.mp h
      apply hfour
      rw [← heq, pow_two]
      exact dvd_mul_of_dvd_left (mul_dvd_mul htwo htwo) n
    have hdsq : (d : ZMod 8) ^ 2 = 1 := by
      obtain ⟨k, hk⟩ := hdodd
      rw [hk]
      push_cast
      have h : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1 := by decide
      exact h (k : ZMod 8)
    have hcast := congrArg (fun a : ℕ => (a : ZMod 8)) heq
    push_cast at hcast
    rw [hdsq, one_mul] at hcast
    exact ((ZMod.natCast_eq_natCast_iff n M 8).mp hcast).trans hmod
  · let t : ℚ := 2 * p
    have hdq : (d : ℚ) ≠ 0 := by positivity
    have harea : (d : ℚ) ^ 2 * n = t * (t - 1) * (t + 1) := by
      simpa only [M, t, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        Nat.cast_sub hle, Nat.cast_pow] using congrArg (fun a : ℕ => (a : ℚ)) heq
    refine ⟨(t ^ 2 - 1) / d, 2 * t / d, (t ^ 2 + 1) / d, ?_, ?_⟩
    · field_simp
      ring
    · calc
        (n : ℚ) = (t * (t - 1) * (t + 1)) / (d : ℚ) ^ 2 :=
          (eq_div_iff (pow_ne_zero _ hdq)).2 ((mul_comm _ _).trans harea)
        _ = (2⁻¹ : ℚ) * ((t ^ 2 - 1) / d) * (2 * t / d) := by
          field_simp
          ring
