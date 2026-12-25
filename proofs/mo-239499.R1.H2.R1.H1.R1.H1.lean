import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1

namespace OMA.P_mo_239499_R1_H2_R1_H1_R1_H1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux f a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private def powMod (a e m : ℕ) : ℕ := powModAux 40 a e m

private lemma powModAux_eq : ∀ f a e m : ℕ, e < 2 ^ f → powModAux f a e m = a ^ e % m
  | 0, a, e, m, he => by
    have : e = 0 := by omega
    subst this; simp [powModAux]
  | f + 1, a, e, m, he => by
    unfold powModAux
    split_ifs with hz hpar
    · subst hz; simp
    · have hdiv : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [powModAux_eq f a (e / 2) m hdiv]
      dsimp only
      rw [← Nat.mul_mod, ← pow_add, ← two_mul, show 2 * (e / 2) = e by omega]
    · have hdiv : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [powModAux_eq f a (e / 2) m hdiv]
      dsimp only
      have hsq : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      rw [hsq, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ,
        show 2 * (e / 2) + 1 = e by omega]

private lemma powMod_eq (a e m : ℕ) (he : e < 2 ^ 40) : powMod a e m = a ^ e % m :=
  powModAux_eq 40 a e m he

private lemma zmod_pow_eq_one_of_powMod {n a e : ℕ} (he : e < 2 ^ 40) (h : powMod a e n = 1) :
    (a : ZMod n) ^ e = 1 := by
  have heq : a ^ e % n = 1 := by rwa [← powMod_eq a e n he]
  have hcast : ((a ^ e % n : ℕ) : ZMod n) = (1 : ℕ) := congrArg Nat.cast heq
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] at hcast
  exact hcast

private lemma zmod_pow_ne_one_of_powMod {n a e : ℕ} (hn : 1 < n) (he : e < 2 ^ 40)
    (h1 : powMod a e n ≠ 1) :
    (a : ZMod n) ^ e ≠ 1 := by
  intro heq
  have hcast : ((a ^ e % n : ℕ) : ZMod n) = ((1 % n : ℕ) : ZMod n) := by
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, heq]
  have hmod : a ^ e % n = 1 % n := by
    have := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at this
    exact this
  rw [Nat.mod_eq_of_lt hn, ← powMod_eq a e n he] at hmod
  exact h1 hmod

private lemma lucas_check {n a : ℕ} (hn : 1 < n) (hb : n - 1 < 2 ^ 40)
    (h1 : powMod a (n - 1) n = 1)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n - 1 → powMod a ((n - 1) / q) n ≠ 1) :
    n.Prime := by
  refine lucas_primality n (a : ZMod n) (zmod_pow_eq_one_of_powMod hb h1) ?_
  intro q hq hd
  exact zmod_pow_ne_one_of_powMod hn (lt_of_le_of_lt (Nat.div_le_self _ _) hb) (hfac q hq hd)

private lemma prime_38737 : Nat.Prime 38737 := by
  refine lucas_check (a := 5) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 4 * 3 ^ 2 * 269 := by simpa using hd
  have h2 : q ∣ 2 ∨ q ∣ 3 ∨ q ∣ 269 := by
    rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact Or.inl (hq.dvd_of_dvd_pow h)
      · exact Or.inr (Or.inl (hq.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inr h)
  rcases h2 with hq2 | hq3 | hq269
  · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2; subst this; decide
  · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3; subst this; decide
  · have : q = 269 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq269; subst this; decide

private lemma prime_61681 : Nat.Prime 61681 := by
  refine lucas_check (a := 29) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 4 * 3 * 5 * 257 := by simpa using hd
  have h2 : q ∣ 2 ∨ q ∣ 3 ∨ q ∣ 5 ∨ q ∣ 257 := by
    rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · exact Or.inl (hq.dvd_of_dvd_pow h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases h2 with hq2 | hq3 | hq5 | hq257
  · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2; subst this; decide
  · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3; subst this; decide
  · have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq5; subst this; decide
  · have : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq257; subst this; decide

private lemma prime_65537 : Nat.Prime 65537 := by
  refine lucas_check (a := 3) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 16 := by simpa using hd
  have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
  subst this; decide

private lemma prime_17449 : Nat.Prime 17449 := by
  refine lucas_check (a := 14) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 3 * 3 * 727 := by simpa using hd
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
      subst this; decide
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
  · have : q = 727 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide

private lemma prime_6700417 : Nat.Prime 6700417 := by
  refine lucas_check (a := 5) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 7 * 3 * 17449 := by simpa using hd
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
      subst this; decide
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
  · have : q = 17449 := (Nat.prime_dvd_prime_iff_eq hq prime_17449).mp h; subst this; decide

private lemma prime_115903 : Nat.Prime 115903 := by
  refine lucas_check (a := 3) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 * 3 ^ 2 * 47 * 137 := by simpa using hd
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
      · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
        subst this; decide
    · have : q = 47 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
  · have : q = 137 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide

private lemma prime_22253377 : Nat.Prime 22253377 := by
  refine lucas_check (a := 5) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 6 * 3 * 115903 := by simpa using hd
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
      subst this; decide
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
  · have : q = 115903 := (Nat.prime_dvd_prime_iff_eq hq prime_115903).mp h; subst this; decide

private lemma prime_2931542417 : Nat.Prime 2931542417 := by
  refine lucas_check (a := 3) (by decide) (by norm_num) (by rfl) ?_
  intro q hq hd
  have h : q ∣ 2 ^ 4 * 11 * 1913 * 8707 := by simpa using hd
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
        subst this; decide
      · have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
    · have : q = 1913 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide
  · have : q = 8707 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h; subst this; decide

private lemma dvd_of_zmod_pow {q e : ℕ} (_hq : q.Prime) (hq8 : q % 8 = 1 ∨ q % 8 = 5)
    (hs : (2 : ZMod q) ^ e = if q % 8 = 1 then -1 else 1) :
    (q % 8 = 1 ∧ q ∣ 2 ^ e + 1) ∨ (q % 8 = 5 ∧ q ∣ 2 ^ e - 1) := by
  rcases hq8 with h1 | h5
  · left
    refine ⟨h1, ?_⟩
    simp only [h1, ite_true] at hs
    have hz : ((2 ^ e + 1 : ℕ) : ZMod q) = 0 := by
      push_cast; rw [hs]; norm_num
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  · right
    refine ⟨h5, ?_⟩
    have hne : q % 8 ≠ 1 := by omega
    simp only [hne, ite_false] at hs
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    have hz : ((2 ^ e - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hpos]; push_cast; rw [hs]; norm_num
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private lemma not_sq_add_four (n target a : ℕ) (h1 : a ^ 2 < target - 4)
    (h2 : target - 4 < (a + 1) ^ 2) (ht : 4 ≤ target) :
    4 + n ^ 2 ≠ target := by
  intro he
  have hnsq : n ^ 2 = target - 4 := by omega
  rcases le_or_gt n a with hle | hgt
  · have : n ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have : (a + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hgt 2
    omega

private theorem h1_proof : OMA.R_mo_239499_R1_H2_R1_H1_R1.H1 := by
  intro n p q _hn hp_cond hq hp4 hq4 hp100 heq hsign
  have hq8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  have hdvd := dvd_of_zmod_pow hq hq8 hsign
  have hp_cases : p = 5 ∨ p = 13 ∨ p = 17 ∨ p = 29 ∨ p = 37 ∨ p = 41 ∨ p = 53 ∨
      p = 61 ∨ p = 65 ∨ p = 73 ∨ p = 89 ∨ p = 97 := by
    rcases hp_cond with ⟨hpr, _⟩ | ⟨rfl, _⟩
    · interval_cases p <;> first | (simp; done) | (exfalso; omega) | (exfalso; norm_num at hpr)
    · simp
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 5 := by
        have hv : 2 ^ 2 + 1 = 5 := by norm_num
        rwa [← hv]
      have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hfac
      subst hqe
      omega
    · have hfac : q ∣ 3 := by
        have hv : 2 ^ 2 - 1 = 3 := by norm_num
        rwa [← hv]
      have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hfac
      subst hqe
      omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 5 * 13 := by
        have hv : 2 ^ 6 + 1 = 5 * 13 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL1 | hR1
      ·
        have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL1
        subst hqe
        omega
      ·
        have hqe : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR1
        subst hqe
        omega
    · have hfac : q ∣ 3 ^ 2 * 7 := by
        have hv : 2 ^ 6 - 1 = 3 ^ 2 * 7 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL2 | hR2
      ·
        have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hL2)
        subst hqe
        omega
      ·
        have hqe : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR2
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 257 := by
        have hv : 2 ^ 8 + 1 = 257 := by norm_num
        rwa [← hv]
      have hqe : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hfac
      subst hqe
      exact not_sq_add_four n (17 * 257) 66 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 * 5 * 17 := by
        have hv : 2 ^ 8 - 1 = 3 * 5 * 17 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL3 | hR3
      ·
        rcases hq.dvd_mul.mp hL3 with hL4 | hR4
        ·
          have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL4
          subst hqe
          omega
        ·
          have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR4
          subst hqe
          rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
      ·
        have hqe : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR3
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 5 * 29 * 113 := by
        have hv : 2 ^ 14 + 1 = 5 * 29 * 113 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL5 | hR5
      ·
        rcases hq.dvd_mul.mp hL5 with hL6 | hR6
        ·
          have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL6
          subst hqe
          omega
        ·
          have hqe : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR6
          subst hqe
          omega
      ·
        have hqe : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR5
        subst hqe
        exact not_sq_add_four n (29 * 113) 57 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 * 43 * 127 := by
        have hv : 2 ^ 14 - 1 = 3 * 43 * 127 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL7 | hR7
      ·
        rcases hq.dvd_mul.mp hL7 with hL8 | hR8
        ·
          have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL8
          subst hqe
          omega
        ·
          have hqe : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR8
          subst hqe
          omega
      ·
        have hqe : q = 127 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR7
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 5 * 13 * 37 * 109 := by
        have hv : 2 ^ 18 + 1 = 5 * 13 * 37 * 109 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL9 | hR9
      ·
        rcases hq.dvd_mul.mp hL9 with hL10 | hR10
        ·
          rcases hq.dvd_mul.mp hL10 with hL11 | hR11
          ·
            have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL11
            subst hqe
            omega
          ·
            have hqe : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR11
            subst hqe
            omega
        ·
          have hqe : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR10
          subst hqe
          omega
      ·
        have hqe : q = 109 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR9
        subst hqe
        omega
    · have hfac : q ∣ 3 ^ 3 * 7 * 19 * 73 := by
        have hv : 2 ^ 18 - 1 = 3 ^ 3 * 7 * 19 * 73 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL12 | hR12
      ·
        rcases hq.dvd_mul.mp hL12 with hL13 | hR13
        ·
          rcases hq.dvd_mul.mp hL13 with hL14 | hR14
          ·
            have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hL14)
            subst hqe
            omega
          ·
            have hqe : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR14
            subst hqe
            omega
        ·
          have hqe : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR13
          subst hqe
          omega
      ·
        have hqe : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR12
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 17 * 61681 := by
        have hv : 2 ^ 20 + 1 = 17 * 61681 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL15 | hR15
      ·
        have hqe : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL15
        subst hqe
        rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
      ·
        have hqe : q = 61681 := (Nat.prime_dvd_prime_iff_eq hq prime_61681).mp hR15
        subst hqe
        exact not_sq_add_four n (41 * 61681) 1590 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 * 5 ^ 2 * 11 * 31 * 41 := by
        have hv : 2 ^ 20 - 1 = 3 * 5 ^ 2 * 11 * 31 * 41 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL16 | hR16
      ·
        rcases hq.dvd_mul.mp hL16 with hL17 | hR17
        ·
          rcases hq.dvd_mul.mp hL17 with hL18 | hR18
          ·
            rcases hq.dvd_mul.mp hL18 with hL19 | hR19
            ·
              have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL19
              subst hqe
              omega
            ·
              have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hR19)
              subst hqe
              rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
          ·
            have hqe : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR18
            subst hqe
            omega
        ·
          have hqe : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR17
          subst hqe
          omega
      ·
        have hqe : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR16
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 5 * 53 * 157 * 1613 := by
        have hv : 2 ^ 26 + 1 = 5 * 53 * 157 * 1613 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL20 | hR20
      ·
        rcases hq.dvd_mul.mp hL20 with hL21 | hR21
        ·
          rcases hq.dvd_mul.mp hL21 with hL22 | hR22
          ·
            have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL22
            subst hqe
            omega
          ·
            have hqe : q = 53 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR22
            subst hqe
            omega
        ·
          have hqe : q = 157 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR21
          subst hqe
          omega
      ·
        have hqe : q = 1613 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR20
        subst hqe
        omega
    · have hfac : q ∣ 3 * 2731 * 8191 := by
        have hv : 2 ^ 26 - 1 = 3 * 2731 * 8191 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL23 | hR23
      ·
        rcases hq.dvd_mul.mp hL23 with hL24 | hR24
        ·
          have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL24
          subst hqe
          omega
        ·
          have hqe : q = 2731 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR24
          subst hqe
          omega
      ·
        have hqe : q = 8191 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR23
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 5 ^ 2 * 13 * 41 * 61 * 1321 := by
        have hv : 2 ^ 30 + 1 = 5 ^ 2 * 13 * 41 * 61 * 1321 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL25 | hR25
      ·
        rcases hq.dvd_mul.mp hL25 with hL26 | hR26
        ·
          rcases hq.dvd_mul.mp hL26 with hL27 | hR27
          ·
            rcases hq.dvd_mul.mp hL27 with hL28 | hR28
            ·
              have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hL28)
              subst hqe
              omega
            ·
              have hqe : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR28
              subst hqe
              omega
          ·
            have hqe : q = 41 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR27
            subst hqe
            rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
        ·
          have hqe : q = 61 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR26
          subst hqe
          omega
      ·
        have hqe : q = 1321 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR25
        subst hqe
        exact not_sq_add_four n (61 * 1321) 283 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 ^ 2 * 7 * 11 * 31 * 151 * 331 := by
        have hv : 2 ^ 30 - 1 = 3 ^ 2 * 7 * 11 * 31 * 151 * 331 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL29 | hR29
      ·
        rcases hq.dvd_mul.mp hL29 with hL30 | hR30
        ·
          rcases hq.dvd_mul.mp hL30 with hL31 | hR31
          ·
            rcases hq.dvd_mul.mp hL31 with hL32 | hR32
            ·
              rcases hq.dvd_mul.mp hL32 with hL33 | hR33
              ·
                have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hL33)
                subst hqe
                omega
              ·
                have hqe : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR33
                subst hqe
                omega
            ·
              have hqe : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR32
              subst hqe
              omega
          ·
            have hqe : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR31
            subst hqe
            omega
        ·
          have hqe : q = 151 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR30
          subst hqe
          omega
      ·
        have hqe : q = 331 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR29
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 641 * 6700417 := by
        have hv : 2 ^ 32 + 1 = 641 * 6700417 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL34 | hR34
      ·
        have hqe : q = 641 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL34
        subst hqe
        exact not_sq_add_four n (65 * 641) 204 (by norm_num) (by norm_num) (by norm_num) heq
      ·
        have hqe : q = 6700417 := (Nat.prime_dvd_prime_iff_eq hq prime_6700417).mp hR34
        subst hqe
        exact not_sq_add_four n (65 * 6700417) 20869 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 * 5 * 17 * 257 * 65537 := by
        have hv : 2 ^ 32 - 1 = 3 * 5 * 17 * 257 * 65537 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL35 | hR35
      ·
        rcases hq.dvd_mul.mp hL35 with hL36 | hR36
        ·
          rcases hq.dvd_mul.mp hL36 with hL37 | hR37
          ·
            rcases hq.dvd_mul.mp hL37 with hL38 | hR38
            ·
              have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL38
              subst hqe
              omega
            ·
              have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR38
              subst hqe
              rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
          ·
            have hqe : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR37
            subst hqe
            omega
        ·
          have hqe : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR36
          subst hqe
          omega
      ·
        have hqe : q = 65537 := (Nat.prime_dvd_prime_iff_eq hq prime_65537).mp hR35
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 17 * 241 * 433 * 38737 := by
        have hv : 2 ^ 36 + 1 = 17 * 241 * 433 * 38737 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL39 | hR39
      ·
        rcases hq.dvd_mul.mp hL39 with hL40 | hR40
        ·
          rcases hq.dvd_mul.mp hL40 with hL41 | hR41
          ·
            have hqe : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL41
            subst hqe
            rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
          ·
            have hqe : q = 241 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR41
            subst hqe
            exact not_sq_add_four n (73 * 241) 132 (by norm_num) (by norm_num) (by norm_num) heq
        ·
          have hqe : q = 433 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR40
          subst hqe
          exact not_sq_add_four n (73 * 433) 177 (by norm_num) (by norm_num) (by norm_num) heq
      ·
        have hqe : q = 38737 := (Nat.prime_dvd_prime_iff_eq hq prime_38737).mp hR39
        subst hqe
        exact not_sq_add_four n (73 * 38737) 1681 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 ^ 3 * 5 * 7 * 13 * 19 * 37 * 73 * 109 := by
        have hv : 2 ^ 36 - 1 = 3 ^ 3 * 5 * 7 * 13 * 19 * 37 * 73 * 109 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL42 | hR42
      ·
        rcases hq.dvd_mul.mp hL42 with hL43 | hR43
        ·
          rcases hq.dvd_mul.mp hL43 with hL44 | hR44
          ·
            rcases hq.dvd_mul.mp hL44 with hL45 | hR45
            ·
              rcases hq.dvd_mul.mp hL45 with hL46 | hR46
              ·
                rcases hq.dvd_mul.mp hL46 with hL47 | hR47
                ·
                  rcases hq.dvd_mul.mp hL47 with hL48 | hR48
                  ·
                    have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hL48)
                    subst hqe
                    omega
                  ·
                    have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR48
                    subst hqe
                    rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
                ·
                  have hqe : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR47
                  subst hqe
                  omega
              ·
                have hqe : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR46
                subst hqe
                rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
            ·
              have hqe : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR45
              subst hqe
              omega
          ·
            have hqe : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR44
            subst hqe
            rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
        ·
          have hqe : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR43
          subst hqe
          omega
      ·
        have hqe : q = 109 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR42
        subst hqe
        exact not_sq_add_four n (73 * 109) 89 (by norm_num) (by norm_num) (by norm_num) heq
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 17 * 353 * 2931542417 := by
        have hv : 2 ^ 44 + 1 = 17 * 353 * 2931542417 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL49 | hR49
      ·
        rcases hq.dvd_mul.mp hL49 with hL50 | hR50
        ·
          have hqe : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL50
          subst hqe
          rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
        ·
          have hqe : q = 353 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR50
          subst hqe
          exact not_sq_add_four n (89 * 353) 177 (by norm_num) (by norm_num) (by norm_num) heq
      ·
        have hqe : q = 2931542417 := (Nat.prime_dvd_prime_iff_eq hq prime_2931542417).mp hR49
        subst hqe
        exact not_sq_add_four n (89 * 2931542417) 510790 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 * 5 * 23 * 89 * 397 * 683 * 2113 := by
        have hv : 2 ^ 44 - 1 = 3 * 5 * 23 * 89 * 397 * 683 * 2113 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL51 | hR51
      ·
        rcases hq.dvd_mul.mp hL51 with hL52 | hR52
        ·
          rcases hq.dvd_mul.mp hL52 with hL53 | hR53
          ·
            rcases hq.dvd_mul.mp hL53 with hL54 | hR54
            ·
              rcases hq.dvd_mul.mp hL54 with hL55 | hR55
              ·
                rcases hq.dvd_mul.mp hL55 with hL56 | hR56
                ·
                  have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL56
                  subst hqe
                  omega
                ·
                  have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR56
                  subst hqe
                  rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
              ·
                have hqe : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR55
                subst hqe
                omega
            ·
              have hqe : q = 89 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR54
              subst hqe
              omega
          ·
            have hqe : q = 397 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR53
            subst hqe
            exact not_sq_add_four n (89 * 397) 187 (by norm_num) (by norm_num) (by norm_num) heq
        ·
          have hqe : q = 683 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR52
          subst hqe
          omega
      ·
        have hqe : q = 2113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR51
        subst hqe
        omega
  · rcases hdvd with ⟨h8, hd⟩ | ⟨h8, hd⟩
    · have hfac : q ∣ 193 * 65537 * 22253377 := by
        have hv : 2 ^ 48 + 1 = 193 * 65537 * 22253377 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL57 | hR57
      ·
        rcases hq.dvd_mul.mp hL57 with hL58 | hR58
        ·
          have hqe : q = 193 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hL58
          subst hqe
          exact not_sq_add_four n (97 * 193) 136 (by norm_num) (by norm_num) (by norm_num) heq
        ·
          have hqe : q = 65537 := (Nat.prime_dvd_prime_iff_eq hq prime_65537).mp hR58
          subst hqe
          exact not_sq_add_four n (97 * 65537) 2521 (by norm_num) (by norm_num) (by norm_num) heq
      ·
        have hqe : q = 22253377 := (Nat.prime_dvd_prime_iff_eq hq prime_22253377).mp hR57
        subst hqe
        exact not_sq_add_four n (97 * 22253377) 46460 (by norm_num) (by norm_num) (by norm_num) heq
    · have hfac : q ∣ 3 ^ 2 * 5 * 7 * 13 * 17 * 97 * 241 * 257 * 673 := by
        have hv : 2 ^ 48 - 1 = 3 ^ 2 * 5 * 7 * 13 * 17 * 97 * 241 * 257 * 673 := by norm_num
        rwa [← hv]
      rcases hq.dvd_mul.mp hfac with hL59 | hR59
      ·
        rcases hq.dvd_mul.mp hL59 with hL60 | hR60
        ·
          rcases hq.dvd_mul.mp hL60 with hL61 | hR61
          ·
            rcases hq.dvd_mul.mp hL61 with hL62 | hR62
            ·
              rcases hq.dvd_mul.mp hL62 with hL63 | hR63
              ·
                rcases hq.dvd_mul.mp hL63 with hL64 | hR64
                ·
                  rcases hq.dvd_mul.mp hL64 with hL65 | hR65
                  ·
                    rcases hq.dvd_mul.mp hL65 with hL66 | hR66
                    ·
                      have hqe : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hL66)
                      subst hqe
                      omega
                    ·
                      have hqe : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR66
                      subst hqe
                      rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
                  ·
                    have hqe : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR65
                    subst hqe
                    omega
                ·
                  have hqe : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR64
                  subst hqe
                  rcases hp_cond with ⟨_, hlt⟩ | ⟨_, hne⟩ <;> omega
              ·
                have hqe : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR63
                subst hqe
                omega
            ·
              have hqe : q = 97 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR62
              subst hqe
              omega
          ·
            have hqe : q = 241 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR61
            subst hqe
            omega
        ·
          have hqe : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR60
          subst hqe
          omega
      ·
        have hqe : q = 673 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hR59
        subst hqe
        omega

end OMA.P_mo_239499_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_239499_R1_H2_R1_H1_R1_H1.h1_proof
