import OMAStatements.S_mo_164855

/-!
Source: https://mathoverflow.net/questions/164855
Credit: @Kay0k1

Exact spectral-integrality and Hoffman-Singleton feasibility classification for
finite triangle-free strongly regular graphs (diameter 2, girth >= 4, lambda = 0),
which govern Cameron's case (iv) of triple-transitive graphs:
1. For any (v, k, 0, mu) parameter tuple with mu >= 1, k >= 2, and distinct
   non-principal eigenvalue multiplicities (m1 != m2) with eigenvalues
   r = (-mu + s)/2, t = (-mu - s)/2 satisfying s^2 = mu^2 + 4*(k - mu),
   the discriminant root s divides the exact polynomial in mu:
     s | mu * (v - 1) - 2 * k.
2. For mu = 1 (diameter-2 Moore graphs, girth 5):
   - Either m1 = m2, forcing k = 2 and v = 5 (the 5-cycle C_5);
   - Or m1 != m2, forcing s | 15 and therefore k in {3, 7, 57} and
     v in {10, 50, 3250} (Petersen, Hoffman-Singleton, and the open k=57 case).
Does not classify triple-transitive group actions on k = 57 or larger mu.
-/

open OMA.S_mo_164855

private lemma dvd_15_cases {n : ℕ} (h : n ∣ 15) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 15 := by
  have h5p : Nat.Prime 5 := by decide
  have hprime_cases : ∀ q : ℕ, q.Prime → q ∣ 15 → q = 3 ∨ q = 5 := by
    intro q hqp hqd
    rcases hqp.dvd_mul.mp (show q ∣ 3 * 5 from hqd) with h3 | h5
    · left; exact (Nat.prime_three.eq_one_or_self_of_dvd q h3).resolve_left hqp.ne_one
    · right; exact (h5p.eq_one_or_self_of_dvd q h5).resolve_left hqp.ne_one
  by_cases h1 : n = 1
  · left; exact h1
  · obtain ⟨q, hqp, hqs⟩ := Nat.exists_prime_and_dvd h1
    rcases hprime_cases q hqp (dvd_trans hqs h) with rfl | rfl
    · obtain ⟨m, hm⟩ := hqs
      have hm5 : m ∣ 5 := by
        rw [hm] at h
        exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℕ) ≠ 0)).mp h
      rcases h5p.eq_one_or_self_of_dvd m hm5 with rfl | rfl
      · right; left; omega
      · right; right; right; omega
    · obtain ⟨m, hm⟩ := hqs
      have hm3 : m ∣ 3 := by
        rw [hm] at h
        exact (mul_dvd_mul_iff_left (by norm_num : (5 : ℕ) ≠ 0)).mp h
      rcases Nat.prime_three.eq_one_or_self_of_dvd m hm3 with rfl | rfl
      · right; right; left; omega
      · right; right; right; omega

theorem OMA.solution : type_of% @OMA.S_mo_164855.main := by
  intro v k mu m1 m2 r t hmu hk hparam hmsum htr hsum hprod
  have hdisc : (r - t) ^ 2 = (mu : ℤ) ^ 2 + 4 * ((k : ℤ) - (mu : ℤ)) := by
    nlinarith [hsum, hprod]
  have hv_ge : 1 ≤ v := by
    by_contra hv0
    have : v = 0 := by omega
    subst this
    simp at hparam
    omega
  have hmult : (r - t) * ((m1 : ℤ) - (m2 : ℤ)) = (mu : ℤ) * ((v : ℤ) - 1) - 2 * (k : ℤ) := by
    have hmsum_z : (m1 : ℤ) + (m2 : ℤ) = (v : ℤ) - 1 := by omega
    linear_combination 2 * htr - ((m1 : ℤ) + (m2 : ℤ)) * hsum + (mu : ℤ) * hmsum_z
  have hmu1 : mu = 1 →
      (k = 2 ∧ v = 5 ∧ m1 = 2 ∧ m2 = 2) ∨
      (k = 3 ∧ v = 10) ∨
      (k = 7 ∧ v = 50) ∨
      (k = 57 ∧ v = 3250) := by
    intro h1
    subst h1
    have hv_eq : v = k * k + 1 := by
      have hk1 : k - 1 + 1 = k := by omega
      rw [one_mul, hk1] at hparam
      omega
    have hv_z : (v : ℤ) - 1 = (k : ℤ) ^ 2 := by
      have : (v : ℤ) = (k : ℤ) ^ 2 + 1 := by
        exact_mod_cast (by nlinarith [hv_eq] : v = k ^ 2 + 1)
      linarith
    set s : ℤ := r - t
    have hs2 : s ^ 2 = 4 * (k : ℤ) - 3 := by
      change (r - t) ^ 2 = _ at hdisc
      push_cast at hdisc
      linarith
    have hsm : s * ((m1 : ℤ) - (m2 : ℤ)) = (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
      rw [hv_z] at hmult
      push_cast at hmult
      linarith
    by_cases hmeq : m1 = m2
    · left
      have h0 : (k : ℤ) ^ 2 - 2 * (k : ℤ) = 0 := by
        rw [hmeq, sub_self, mul_zero] at hsm; exact hsm.symm
      have hk2 : k = 2 := by nlinarith
      have hv5 : v = 5 := by omega
      have hm2 : m1 = 2 ∧ m2 = 2 := by omega
      exact ⟨hk2, hv5, hm2.1, hm2.2⟩
    · have hdvd15 : s.natAbs ∣ 15 := by
        have hdvd_z : s ∣ 15 := by
          refine ⟨s ^ 3 - 2 * s - 16 * ((m1 : ℤ) - (m2 : ℤ)), ?_⟩
          have h16 : 16 * ((k : ℤ) ^ 2 - 2 * (k : ℤ)) = s ^ 4 - 2 * s ^ 2 - 15 := by
            have h4k : 4 * (k : ℤ) = s ^ 2 + 3 := by linarith
            nlinarith
          nlinarith
        exact Int.natAbs_dvd_natAbs.mpr hdvd_z
      have hs_sq_z : (s.natAbs : ℤ) ^ 2 = 4 * (k : ℤ) - 3 := by
        rw [Int.natCast_natAbs, sq_abs, hs2]
      rcases dvd_15_cases hdvd15 with h | h | h | h
      · rw [h] at hs_sq_z; norm_num at hs_sq_z; omega
      · right; left; rw [h] at hs_sq_z; norm_num at hs_sq_z
        have hk3 : k = 3 := by omega
        exact ⟨hk3, by rw [hv_eq, hk3]⟩
      · right; right; left; rw [h] at hs_sq_z; norm_num at hs_sq_z
        have hk7 : k = 7 := by omega
        exact ⟨hk7, by rw [hv_eq, hk7]⟩
      · right; right; right; rw [h] at hs_sq_z; norm_num at hs_sq_z
        have hk57 : k = 57 := by omega
        exact ⟨hk57, by rw [hv_eq, hk57]⟩
  exact ⟨hdisc, hmult, hmu1⟩
