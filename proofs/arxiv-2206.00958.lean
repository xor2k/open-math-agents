import OMAStatements.S_arxiv_2206_00958

private lemma square_sub_one (x : ℕ) :
    x ^ 2 - 1 = (x + 1) * (x - 1) := by
  rw [Nat.mul_sub_left_distrib, mul_one]
  have heq : x * x + x = (x + 1) * x := by ring
  rw [← heq, pow_two]
  omega

-- adapted from `one_add_pow_dvd_of_mod` in
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H2.R1.H1.lean
private lemma pow_add_one_dvd_of_odd {p d a : ℕ} (ha : Odd a) :
    p ^ d + 1 ∣ p ^ (d * a) + 1 := by
  simpa only [one_pow, ← pow_mul] using ha.nat_add_dvd_pow_add_pow (p ^ d) 1

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro p k l hp hk hl
  let d := Nat.gcd k l
  let a := k / d
  let b := l / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left l hk
  have hka : a * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k l)
  have hlb : b * d = l := Nat.div_mul_cancel (Nat.gcd_dvd_right k l)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hd
  have hbase (n : ℕ) : 1 ≤ p ^ n := Nat.one_le_pow n p hp.one_lt.le
  have hexp : Nat.gcd (2 * k) l = Nat.gcd 2 b * d := by
    calc
      Nat.gcd (2 * k) l = Nat.gcd ((2 * a) * d) (b * d) := by
        rw [mul_assoc, hka, hlb]
      _ = Nat.gcd 2 b * d := by
        rw [Nat.gcd_mul_right, hab.gcd_mul_right_cancel]
  let g := Nat.gcd (p ^ k + 1) (p ^ l - 1)
  have hplus : g ∣ p ^ k + 1 := Nat.gcd_dvd_left _ _
  have hminus : g ∣ p ^ l - 1 := Nat.gcd_dvd_right _ _
  -- Every common divisor also divides the difference of powers with exponents 2k and l.
  have hbound : g ∣ p ^ (Nat.gcd 2 b * d) - 1 := by
    rw [← hexp, ← Nat.pow_sub_one_gcd_pow_sub_one]
    apply Nat.dvd_gcd _ hminus
    rw [mul_comm 2 k, pow_mul, square_sub_one]
    exact dvd_mul_of_dvd_left hplus _
  have htwo (hb : Odd b) : g ∣ 2 := by
    have hcop := (Nat.coprime_two_left.mpr hb).gcd_eq_one
    rw [hcop, one_mul] at hbound
    have hdiv := hbound.trans (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.gcd_dvd_left k l))
    have h := Nat.dvd_sub hplus hdiv
    have heq : p ^ k + 1 - (p ^ k - 1) = 2 := by have := hbase k; omega
    rwa [heq] at h
  refine ⟨Nat.pow_sub_one_gcd_pow_sub_one p k l, ?_, ?_, ?_⟩
  · intro hb hp2
    rcases (Nat.dvd_prime Nat.prime_two).mp (htwo hb) with hg | hg
    · exact hg
    · have hodd : Odd (p ^ k + 1) := by
        rw [hp2]
        exact ((show Even (2 : ℕ) from ⟨1, rfl⟩).pow_of_ne_zero hk.ne').add_odd odd_one
      rw [hg] at hplus
      have hcop := (Nat.coprime_two_left.mpr hodd).gcd_eq_one
      rw [Nat.gcd_eq_left hplus] at hcop
      omega
  · intro hb hpodd
    apply Nat.dvd_antisymm (htwo hb)
    apply Nat.dvd_gcd
    · exact even_iff_two_dvd.mp (hpodd.pow.add_odd odd_one)
    · exact even_iff_two_dvd.mp ((Nat.even_sub (hbase l)).mpr (by simp [hpodd.pow]))
  · intro hb
    have hb₂ : 2 ∣ b := even_iff_two_dvd.mp hb
    have ha : Odd a := Nat.coprime_two_right.mp (hab.coprime_dvd_right hb₂)
    have hgcd : Nat.gcd 2 b = 2 := Nat.gcd_eq_left hb₂
    have hexp₂ : Nat.gcd (2 * k) l = 2 * d := by simpa only [hgcd] using hexp
    have hl₂ : 2 * d ∣ l := hexp₂ ▸ Nat.gcd_dvd_right (2 * k) l
    rw [hgcd] at hbound
    have hka' : d * a = k := by simpa only [mul_comm] using hka
    have hlarge : p ^ d + 1 ∣ g := by
      apply Nat.dvd_gcd
      · rw [← hka']
        exact pow_add_one_dvd_of_odd ha
      · refine dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one p hl₂)
        rw [mul_comm 2 d, pow_mul, square_sub_one]
        exact dvd_mul_right _ _
    apply Nat.dvd_antisymm _ hlarge
    -- Modulo g, the square of p^d is 1, so every odd power of p^d equals p^d.
    rw [mul_comm 2 d, pow_mul] at hbound
    obtain ⟨t, ht⟩ := ha
    have hmod : 1 ≡ (p ^ d) ^ 2 [MOD g] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 _ (hbase d))).mpr hbound
    have hmod' := ((hmod.pow t).mul_left (p ^ d)).add_right 1
    have hmod'' : p ^ d + 1 ≡ p ^ k + 1 [MOD g] := by
      rw [← hka', pow_mul, ht, pow_add, pow_mul]
      simpa [mul_comm] using hmod'
    exact (hmod''.dvd_iff dvd_rfl).mpr hplus
