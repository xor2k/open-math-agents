import OMAStatements.S_mo_256854
import Mathlib

open OMA.S_mo_256854

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y hy
  obtain ⟨r, hr_def⟩ : ∃ r : ℚ, r = 3 * y := ⟨3 * y, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℤ, n = 9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x :=
    ⟨9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x, rfl⟩
  have hr2 : r ^ 2 = (n : ℚ) := by
    rw [hr_def, hn_def]
    try push_cast at hy
    push_cast
    rw [show (3 * y) ^ 2 = 9 * y ^ 2 by ring, hy]
    ring
  have hden_ne : (r.den : ℚ) ≠ 0 := by
    exact_mod_cast r.den_nz
  have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have h2 : (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) = r * (r.den : ℚ) :=
      congrArg (fun q : ℚ => q * (r.den : ℚ)) h1
    have h3 : (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) = (r.num : ℚ) :=
      div_mul_cancel₀ (r.num : ℚ) hden_ne
    exact Eq.trans h3.symm h2
  obtain ⟨a, ha_def⟩ : ∃ a : ℤ, a = r.num := ⟨r.num, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℤ, b = r.den := ⟨r.den, rfl⟩
  have hsq_q : (a : ℚ) ^ 2 = (n : ℚ) * (b : ℚ) ^ 2 := by
    rw [ha_def, hb_def]
    push_cast
    rw [hnum, mul_pow, hr2]
  have hsq_z : a ^ 2 = n * b ^ 2 := by
    exact_mod_cast hsq_q
  obtain ⟨qa, ra, ha, hra_cases⟩ :
      ∃ qa ra : ℤ, 3 * qa + ra = a ∧ (ra = 0 ∨ ra = 1 ∨ ra = 2) :=
    ⟨a / 3, a % 3, by omega, by omega⟩
  obtain ⟨qb, rb, hb, hrb_cases⟩ :
      ∃ qb rb : ℤ, 3 * qb + rb = b ∧ (rb = 0 ∨ rb = 1 ∨ rb = 2) :=
    ⟨b / 3, b % 3, by omega, by omega⟩
  obtain ⟨qx, rx, hx, hrx_cases⟩ :
      ∃ qx rx : ℤ, 3 * qx + rx = x ∧ (rx = 0 ∨ rx = 1 ∨ rx = 2) :=
    ⟨x / 3, x % 3, by omega, by omega⟩
  obtain ⟨K, hmod⟩ : ∃ K : ℤ, 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 = 0 := by
    refine ⟨3 * qa ^ 2 + 2 * qa * ra -
      (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) * (3 * qb + rb) ^ 2 -
      2 * (3 * qx ^ 2 + 2 * qx * rx) * (3 * qb + rb) ^ 2 -
      2 * rx ^ 2 * (3 * qb ^ 2 + 2 * qb * rb), ?_⟩
    calc 3 * (3 * qa ^ 2 + 2 * qa * ra -
            (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) * (3 * qb + rb) ^ 2 -
            2 * (3 * qx ^ 2 + 2 * qx * rx) * (3 * qb + rb) ^ 2 -
            2 * rx ^ 2 * (3 * qb ^ 2 + 2 * qb * rb)) + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2
        = (3 * qa + ra) ^ 2 -
            (3 * (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) + 2 * (3 * qx + rx) ^ 2) * (3 * qb + rb) ^ 2 := by
          ring
      _ = a ^ 2 - (3 * (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) + 2 * x ^ 2) * b ^ 2 := by
          rw [ha, hb, hx]
      _ = a ^ 2 - n * b ^ 2 := by
          rw [hn_def]
          ring
      _ = 0 := by
          rw [hsq_z]
          ring
  have hrb_ne : rb ≠ 0 := by
    intro hrb0
    have hra0 : ra = 0 := by
      rcases hra_cases with hra | hra | hra
      · exact hra
      · exfalso
        have hmod1 : 3 * K + 1 = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by
          rw [hrb0, hra]
          ring
        rw [hmod] at hmod1
        omega
      · exfalso
        have hmod2 : 3 * K + 4 = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by
          rw [hrb0, hra]
          ring
        rw [hmod] at hmod2
        omega
    have hrnum : r.num = 3 * qa := by omega
    have hrden : (r.den : ℤ) = 3 * qb := by omega
    have hdvd_num : (3 : ℕ) ∣ r.num.natAbs := by
      refine ⟨qa.natAbs, ?_⟩
      have h1 : r.num.natAbs = (3 * qa).natAbs := congrArg Int.natAbs hrnum
      rw [Int.natAbs_mul] at h1
      exact h1
    have hdvd_den : (3 : ℕ) ∣ r.den := by
      refine ⟨qb.natAbs, ?_⟩
      have h1 : (r.den : ℤ).natAbs = (3 * qb).natAbs := congrArg Int.natAbs hrden
      rw [Int.natAbs_mul] at h1
      exact h1
    have hdvd_gcd : (3 : ℕ) ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdvd_num hdvd_den
    have hcop : Nat.gcd r.num.natAbs r.den = 1 := r.reduced
    rw [hcop] at hdvd_gcd
    rcases hdvd_gcd with ⟨k, hk⟩
    omega
  have hrb2 : ∃ kb : ℤ, rb ^ 2 = 3 * kb + 1 := by
    rcases hrb_cases with hrb | hrb | hrb
    · exfalso
      exact hrb_ne hrb
    · exact ⟨0, by rw [hrb]; ring⟩
    · exact ⟨1, by rw [hrb]; ring⟩
  rcases hrx_cases with hrx | hrx | hrx
  · refine ⟨qx, ?_⟩
    omega
  · exfalso
    obtain ⟨kb, hkb⟩ := hrb2
    rcases hra_cases with hra | hra | hra
    · obtain ⟨M, hM⟩ : ∃ M : ℤ, 3 * M + 1 = 0 := by
        refine ⟨K - 2 * kb - 1, ?_⟩
        calc 3 * (K - 2 * kb - 1) + 1
            = 3 * K + 0 ^ 2 - 2 * 1 ^ 2 * (3 * kb + 1) := by ring
          _ = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by rw [hra, hrx, hkb]
          _ = 0 := hmod
      omega
    · obtain ⟨M, hM⟩ : ∃ M : ℤ, 3 * M + 2 = 0 := by
        refine ⟨K - 2 * kb - 1, ?_⟩
        calc 3 * (K - 2 * kb - 1) + 2
            = 3 * K + 1 ^ 2 - 2 * 1 ^ 2 * (3 * kb + 1) := by ring
          _ = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by rw [hra, hrx, hkb]
          _ = 0 := hmod
      omega
    · obtain ⟨M, hM⟩ : ∃ M : ℤ, 3 * M + 2 = 0 := by
        refine ⟨K - 2 * kb, ?_⟩
        calc 3 * (K - 2 * kb) + 2
            = 3 * K + 2 ^ 2 - 2 * 1 ^ 2 * (3 * kb + 1) := by ring
          _ = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by rw [hra, hrx, hkb]
          _ = 0 := hmod
      omega
  · exfalso
    obtain ⟨kb, hkb⟩ := hrb2
    rcases hra_cases with hra | hra | hra
    · obtain ⟨M, hM⟩ : ∃ M : ℤ, 3 * M + 1 = 0 := by
        refine ⟨K - 8 * kb - 3, ?_⟩
        calc 3 * (K - 8 * kb - 3) + 1
            = 3 * K + 0 ^ 2 - 2 * 2 ^ 2 * (3 * kb + 1) := by ring
          _ = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by rw [hra, hrx, hkb]
          _ = 0 := hmod
      omega
    · obtain ⟨M, hM⟩ : ∃ M : ℤ, 3 * M + 2 = 0 := by
        refine ⟨K - 8 * kb - 3, ?_⟩
        calc 3 * (K - 8 * kb - 3) + 2
            = 3 * K + 1 ^ 2 - 2 * 2 ^ 2 * (3 * kb + 1) := by ring
          _ = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by rw [hra, hrx, hkb]
          _ = 0 := hmod
      omega
    · obtain ⟨M, hM⟩ : ∃ M : ℤ, 3 * M + 2 = 0 := by
        refine ⟨K - 8 * kb - 2, ?_⟩
        calc 3 * (K - 8 * kb - 2) + 2
            = 3 * K + 2 ^ 2 - 2 * 2 ^ 2 * (3 * kb + 1) := by ring
          _ = 3 * K + ra ^ 2 - 2 * rx ^ 2 * rb ^ 2 := by rw [hra, hrx, hkb]
          _ = 0 := hmod
      omega
