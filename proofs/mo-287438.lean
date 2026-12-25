import OMAStatements.S_mo_287438

open OMA.S_mo_287438

private lemma not_sq_eq_four_prime {p : ℕ} (hp : Nat.Prime p) (t : ℤ) :
    t ^ 2 ≠ 4 * (p : ℤ) := by
  intro h
  have h2 : (2 : ℤ) ∣ t := by
    have : (2 : ℤ) ∣ t ^ 2 := by rw [h]; exact ⟨2 * p, by ring⟩
    exact Prime.dvd_of_dvd_pow Int.prime_two this
  rcases h2 with ⟨k, rfl⟩
  have hk : k ^ 2 = (p : ℤ) := by linarith
  have hk_nat : k.natAbs ^ 2 = p := by
    zify
    simpa [Int.natAbs_sq] using hk
  have hdvd : k.natAbs ∣ p := ⟨k.natAbs, by rw [← hk_nat]; ring⟩
  rcases hp.eq_one_or_self_of_dvd k.natAbs hdvd with h1 | heq
  · rw [h1] at hk_nat
    norm_num at hk_nat
    exact hp.ne_one hk_nat.symm
  · rw [heq] at hk_nat
    have : p = 1 := by nlinarith [hp.pos]
    exact hp.ne_one this

theorem OMA.solution : type_of% @OMA.S_mo_287438.main := by
  intro p g t hg
  have hg_pos : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · intro hp
    exact not_sq_eq_four_prime hp t
  · intro h
    nlinarith
  · rintro ⟨h1, h2⟩
    omega
  · norm_num
  · norm_num
