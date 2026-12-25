import OMAStatements.S_mo_293695

open OMA.S_mo_293695

private lemma pow5_mod5 (n : ℕ) (hn : 1 ≤ n) : 5 ∣ 5 ^ n :=
  dvd_pow_self 5 (by omega)

private lemma lambda_mod5 (n : ℕ) (hn : 1 ≤ n) : (4 * 5 ^ n - 1) % 5 = 4 := by
  have h5 : 1 ≤ 5 ^ n := Nat.one_le_pow n 5 (by omega)
  have hd : 5 ∣ 5 ^ n := pow5_mod5 n hn
  rcases hd with ⟨k, hk⟩
  rw [hk]
  omega

private lemma lambda_mod4 (n : ℕ) (hn : 1 ≤ n) : (4 * 5 ^ n - 1) % 4 = 3 := by
  have h5 : 1 ≤ 5 ^ n := Nat.one_le_pow n 5 (by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_293695.main := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro R _ ζ h5 hcyc
    dsimp only
    have h6 : ζ ^ 6 = ζ := by rw [pow_succ, h5, one_mul]
    have h7 : ζ ^ 7 = ζ ^ 2 := by rw [show (7 : ℕ) = 5 + 2 by norm_num, pow_add, h5, one_mul]
    have h8 : ζ ^ 8 = ζ ^ 3 := by rw [show (8 : ℕ) = 5 + 3 by norm_num, pow_add, h5, one_mul]
    have h9 : ζ ^ 9 = ζ ^ 4 := by rw [show (9 : ℕ) = 5 + 4 by norm_num, pow_add, h5, one_mul]
    have h10 : ζ ^ 10 = 1 := by rw [show (10 : ℕ) = 5 + 5 by norm_num, pow_add, h5, one_mul]
    have hphi : (ζ + ζ ^ 4) ^ 2 + (ζ + ζ ^ 4) - 1 = 0 := by
      have : (ζ + ζ ^ 4) ^ 2 + (ζ + ζ ^ 4) - 1 =
          (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) + (ζ ^ 8 - ζ ^ 3) - 2 + 2 * ζ ^ 5 := by
        ring
      rw [this, hcyc, h8, h5]
      ring
    have hs : (1 + 2 * (ζ + ζ ^ 4)) ^ 2 = 5 := by
      linear_combination 4 * hphi
    have hsum : (ζ + ζ ^ 4) + (ζ ^ 2 + ζ ^ 3) = -1 := by
      linear_combination hcyc
    have hprod : (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3) = -1 := by
      have hexp : (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3) = ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 7 := by ring
      rw [hexp, h6, h7]
      linear_combination hcyc
    have hram : (1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4) = 5 := by
      have h14 : (1 - ζ) * (1 - ζ ^ 4) = 2 - (ζ + ζ ^ 4) := by
        linear_combination h5
      have h23 : (1 - ζ ^ 2) * (1 - ζ ^ 3) = 2 - (ζ ^ 2 + ζ ^ 3) := by
        linear_combination h5
      have : (1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4) =
          (2 - (ζ + ζ ^ 4)) * (2 - (ζ ^ 2 + ζ ^ 3)) := by
        calc (1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4)
            = ((1 - ζ) * (1 - ζ ^ 4)) * ((1 - ζ ^ 2) * (1 - ζ ^ 3)) := by ring
          _ = (2 - (ζ + ζ ^ 4)) * (2 - (ζ ^ 2 + ζ ^ 3)) := by rw [h14, h23]
      rw [this]
      linear_combination -2 * hsum + hprod
    exact ⟨hphi, hs, hsum, hprod, hram⟩
  · intro n hn hp
    have hm5 : (4 * 5 ^ n - 1) % 5 = 4 := lambda_mod5 n hn
    have hm4 : (4 * 5 ^ n - 1) % 4 = 3 := lambda_mod4 n hn
    refine ⟨hm5, hm4, ?_⟩
    set p := 4 * 5 ^ n - 1
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hp2 : p ≠ 2 := by
      intro h2
      omega
    have h5p : (5 : ℕ) ≠ p := by
      intro h5eq
      omega
    have hleg : legendreSym p 5 = 1 := by
      have hrec := legendreSym.quadratic_reciprocity_one_mod_four (by norm_num : (5 : ℕ) % 4 = 1) hp2
      rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, hrec, legendreSym.mod 5 (p : ℤ)]
      have hmod : (p : ℤ) % ((5 : ℕ) : ℤ) = 4 := by exact_mod_cast hm5
      rw [hmod]
      have h4 : legendreSym 5 (2 ^ 2) = 1 := by
        apply legendreSym.sq_one'
        intro h
        have hd : (5 : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).mp h
        omega
      simpa using h4
    simpa using (legendreSym.eq_one_iff p (by
      intro hz
      have hd : p ∣ 5 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 5 p).mp hz
      have : p ≤ 5 := Nat.le_of_dvd (by norm_num) hd
      omega)).mp hleg
  · intro G _ ψ hψ
    constructor
    · rintro x ⟨y, rfl⟩
      exact ⟨ψ y, hψ y⟩
    · intro x hx
      rw [← hψ x, hx, map_zero]
  · intro G _ _ ψ hψ hcop
    have h5_inj : Function.Injective (fun x : G => 5 • x) := by
      intro x y hxy
      have hsub : 5 • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
      have hcard : Fintype.card G • (x - y) = 0 := by
        simpa [Nat.card_eq_fintype_card] using (card_nsmul_eq_zero' (x := x - y))
      have hgcd : (Nat.gcd (Fintype.card G) 5 : ℤ) = 1 := by exact_mod_cast hcop
      have hbez := Int.gcd_eq_gcd_ab (Fintype.card G : ℤ) (5 : ℤ)
      have h1 : (1 : ℤ) = (Fintype.card G : ℤ) * Int.gcdA (Fintype.card G) 5 +
          (5 : ℤ) * Int.gcdB (Fintype.card G) 5 := by
        have hg : (Int.gcd (Fintype.card G : ℤ) (5 : ℤ) : ℤ) = 1 := by
          exact_mod_cast hcop
        linarith
      have hzero : x - y = 0 := by
        calc x - y = (1 : ℤ) • (x - y) := (one_zsmul _).symm
          _ = ((Fintype.card G : ℤ) * Int.gcdA (Fintype.card G) 5 +
                (5 : ℤ) * Int.gcdB (Fintype.card G) 5) • (x - y) := by rw [h1]
          _ = Int.gcdA (Fintype.card G) 5 • (Fintype.card G • (x - y)) +
                Int.gcdB (Fintype.card G) 5 • (5 • (x - y)) := by
              rw [add_zsmul, mul_comm (Fintype.card G : ℤ), mul_zsmul,
                mul_comm (5 : ℤ), mul_zsmul]
              norm_cast
          _ = 0 := by rw [hcard, hsub, smul_zero, smul_zero, add_zero]
      exact sub_eq_zero.mp hzero
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      apply h5_inj
      dsimp only
      rw [← hψ x, ← hψ y, hxy]
    exact Finite.injective_iff_bijective.mp hψ_inj
