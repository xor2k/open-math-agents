import OMAReductions.R_mo_183108_R1_H2_R1

/-!
Proof of `mo-183108.R1.H2.R1.H1`:
for every `n` with `3 ≤ n ≤ 303` and `n % 5 = 3`, if `p = 2 * n * (n - 1) + 1`
is prime, then `Nat.choose (2 * n) n` is not congruent to `2` modulo `p`.

There are 61 such values `n = 5 * k + 3` (`0 ≤ k ≤ 60`):
- 32 give composite `p`, ruled out by an explicit nontrivial factorization `p = d * q`;
- 29 give prime `p` (at most `177013`), ruled out by multiplying the congruence by
  `n.factorial` and tracking `(Nat.choose (2 * k) k * k.factorial) % p` and
  `k.factorial % p` in chunks of at most 12 steps modulo `p` (no modular inverses).
-/

namespace OMA.R_mo_183108_R1_H2_R1.Proof

private def caseOK (n : ℕ) : Prop :=
  (2 * n * (n - 1) + 1).Prime →
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

private theorem composite_case {n d q : ℕ} (hp : (2 * n * (n - 1) + 1).Prime)
    (heq : 2 * n * (n - 1) + 1 = d * q) (h1 : 1 < d) (h2 : d < 2 * n * (n - 1) + 1) :
    False := by
  rcases hp.eq_one_or_self_of_dvd d ⟨q, heq⟩ with e | e <;> omega

private theorem choose_mul_fac_step (k : ℕ) :
    Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial =
    Nat.choose (2 * k) k * k.factorial * (2 * (2 * k + 1)) := by
  have hpos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have e1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
  have e2 : 2 * k - k = k := by omega
  rw [e1] at h1
  rw [e2] at h2
  have hfac : (2 * (k + 1)).factorial = 2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e, Nat.factorial_succ, Nat.factorial_succ]
    ring
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1, hfac, ← h2, Nat.factorial_succ k]
  ring

private def numGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m + 1, k, acc => numGo p m (k + 1) ((acc * (2 * (2 * k + 1))) % p)

private def denGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m + 1, k, acc => denGo p m (k + 1) ((acc * (k + 1)) % p)

private theorem numGo_spec (p m k acc : ℕ)
    (hacc : (Nat.choose (2 * k) k * k.factorial) % p = acc % p) :
    (Nat.choose (2 * (k + m)) (k + m) * (k + m).factorial) % p = numGo p m k acc % p := by
  induction m generalizing k acc with
  | zero => exact hacc
  | succ m ih =>
    have hk : k + (m + 1) = (k + 1) + m := by omega
    rw [hk]
    apply ih (k + 1) ((acc * (2 * (2 * k + 1))) % p)
    calc (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial) % p
        = (Nat.choose (2 * k) k * k.factorial * (2 * (2 * k + 1))) % p := by
            rw [choose_mul_fac_step]
      _ = ((Nat.choose (2 * k) k * k.factorial) % p * ((2 * (2 * k + 1)) % p)) % p :=
            Nat.mul_mod _ _ _
      _ = (acc % p * ((2 * (2 * k + 1)) % p)) % p := by rw [hacc]
      _ = (acc * (2 * (2 * k + 1))) % p := (Nat.mul_mod _ _ _).symm
      _ = ((acc * (2 * (2 * k + 1))) % p) % p := (Nat.mod_mod _ _).symm

private theorem denGo_spec (p m k acc : ℕ) (hacc : k.factorial % p = acc % p) :
    (k + m).factorial % p = denGo p m k acc % p := by
  induction m generalizing k acc with
  | zero => exact hacc
  | succ m ih =>
    have hk : k + (m + 1) = (k + 1) + m := by omega
    rw [hk]
    apply ih (k + 1) ((acc * (k + 1)) % p)
    calc (k + 1).factorial % p
        = (k.factorial * (k + 1)) % p := by rw [Nat.factorial_succ, mul_comm]
      _ = (k.factorial % p * ((k + 1) % p)) % p := Nat.mul_mod _ _ _
      _ = (acc % p * ((k + 1) % p)) % p := by rw [hacc]
      _ = (acc * (k + 1)) % p := (Nat.mul_mod _ _ _).symm
      _ = ((acc * (k + 1)) % p) % p := (Nat.mod_mod _ _).symm

private theorem pair_init (p : ℕ) :
    (Nat.choose (2 * 0) 0 * (0 : ℕ).factorial) % p = 1 % p ∧
    (0 : ℕ).factorial % p = 1 % p := by
  simp [Nat.choose]

private theorem pair_fwd {p k k' m a b a' b' : ℕ}
    (h : (Nat.choose (2 * k) k * k.factorial) % p = a % p ∧ k.factorial % p = b % p)
    (hk : k + m = k')
    (ha : numGo p m k a = a')
    (hb : denGo p m k b = b') :
    (Nat.choose (2 * k') k' * k'.factorial) % p = a' % p ∧ k'.factorial % p = b' % p := by
  subst hk
  exact ⟨by rw [numGo_spec p m k a h.1, ha], by rw [denGo_spec p m k b h.2, hb]⟩

private theorem not_choose_mod_eq_of_pair {n p a b : ℕ}
    (h : (Nat.choose (2 * n) n * n.factorial) % p = a % p ∧ n.factorial % p = b % p)
    (hne : a % p ≠ (2 * b) % p) :
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD p]) := by
  intro hm
  have heq : a % p = (2 * b) % p :=
    calc a % p
        = (Nat.choose (2 * n) n * n.factorial) % p := h.1.symm
      _ = (Nat.choose (2 * n) n % p * (n.factorial % p)) % p := Nat.mul_mod _ _ _
      _ = (2 % p * (n.factorial % p)) % p := by rw [show Nat.choose (2 * n) n % p = 2 % p from hm]
      _ = (2 % p * (b % p)) % p := by rw [h.2]
      _ = (2 * b) % p := (Nat.mul_mod _ _ _).symm
  exact hne heq

private theorem caseOK_of_pair_lt {n p a b : ℕ}
    (h : (Nat.choose (2 * n) n * n.factorial) % p = a % p ∧ n.factorial % p = b % p)
    (hp : 2 * n * (n - 1) + 1 = p)
    (ha : a < p) (hb : 2 * b < p) (hne : a ≠ 2 * b) :
    caseOK n := by
  intro _
  rw [hp]
  exact not_choose_mod_eq_of_pair h (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hne)

private theorem caseOK_of_pair_ge {n p a b r : ℕ}
    (h : (Nat.choose (2 * n) n * n.factorial) % p = a % p ∧ n.factorial % p = b % p)
    (hp : 2 * n * (n - 1) + 1 = p)
    (ha : a < p) (hr : r < p) (he : 2 * b = p + r) (hne : a ≠ r) :
    caseOK n := by
  intro _
  rw [hp]
  exact not_choose_mod_eq_of_pair h
    (by rw [Nat.mod_eq_of_lt ha, he, Nat.add_mod_left, Nat.mod_eq_of_lt hr]; exact hne)

private theorem p_3 : caseOK 3 := by
  have h := pair_init 13
  have h := pair_fwd (k' := 3) (m := 3) (a := 1) (b := 1) (a' := 3) (b' := 6) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_8 : caseOK 8 := by
  have h := pair_init 113
  have h := pair_fwd (k' := 8) (m := 8) (a := 1) (b := 1) (a' := 26) (b' := 92) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 71) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_13 : caseOK 13 := by
  have h := pair_init 313
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 275) (b' := 172) h rfl rfl rfl
  have h := pair_fwd (k' := 13) (m := 1) (a := 275) (b := 172) (a' := 291) (b' := 45) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_18 : caseOK 18 := by
  have h := pair_init 613
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 247) (b' := 335) h rfl rfl rfl
  have h := pair_fwd (k' := 18) (m := 6) (a := 247) (b := 335) (a' := 264) (b' := 368) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 123) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_23 : caseOK 23 := by
  have h := pair_init 1013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 657) (b' := 498) h rfl rfl rfl
  have h := pair_fwd (k' := 23) (m := 11) (a := 657) (b := 498) (a' := 679) (b' := 717) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 421) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_28 : caseOK 28 :=
  fun hp => (composite_case hp (d := 17) (q := 89) rfl (by omega) (by omega)).elim

private theorem p_33 : caseOK 33 := by
  have h := pair_init 2113
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 850) (b' := 1404) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 850) (b := 1404) (a' := 1534) (b' := 1668) h rfl rfl rfl
  have h := pair_fwd (k' := 33) (m := 9) (a := 1534) (b := 1668) (a' := 1015) (b' := 1622) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 1131) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_38 : caseOK 38 :=
  fun hp => (composite_case hp (d := 29) (q := 97) rfl (by omega) (by omega)).elim

private theorem p_43 : caseOK 43 := by
  have h := pair_init 3613
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 290) (b' := 899) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 290) (b := 899) (a' := 1733) (b' := 574) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 1733) (b := 574) (a' := 2102) (b' := 1845) h rfl rfl rfl
  have h := pair_fwd (k' := 43) (m := 7) (a := 2102) (b := 1845) (a' := 2376) (b' := 1762) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_48 : caseOK 48 := by
  have h := pair_init 4513
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 899) (b' := 806) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 899) (b := 806) (a' := 1792) (b' := 2514) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 1792) (b := 2514) (a' := 425) (b' := 2121) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 425) (b := 2121) (a' := 735) (b' := 1114) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_53 : caseOK 53 :=
  fun hp => (composite_case hp (d := 37) (q := 149) rfl (by omega) (by omega)).elim

private theorem c_58 : caseOK 58 :=
  fun hp => (composite_case hp (d := 17) (q := 389) rfl (by omega) (by omega)).elim

private theorem c_63 : caseOK 63 :=
  fun hp => (composite_case hp (d := 13) (q := 601) rfl (by omega) (by omega)).elim

private theorem c_68 : caseOK 68 :=
  fun hp => (composite_case hp (d := 13) (q := 701) rfl (by omega) (by omega)).elim

private theorem p_73 : caseOK 73 := by
  have h := pair_init 10513
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 3872) (b' := 8294) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 3872) (b := 8294) (a' := 4516) (b' := 7666) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 4516) (b := 7666) (a' := 9987) (b' := 2522) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 9987) (b := 2522) (a' := 10182) (b' := 347) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 10182) (b := 347) (a' := 6852) (b' := 8922) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 6852) (b := 8922) (a' := 760) (b' := 8579) h rfl rfl rfl
  have h := pair_fwd (k' := 73) (m := 1) (a := 760) (b := 8579) (a' := 10140) (b' := 6000) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 1487) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_78 : caseOK 78 :=
  fun hp => (composite_case hp (d := 41) (q := 293) rfl (by omega) (by omega)).elim

private theorem p_83 : caseOK 83 := by
  have h := pair_init 13613
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 1633) (b' := 969) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 1633) (b := 969) (a' := 9587) (b' := 3269) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 9587) (b := 3269) (a' := 6102) (b' := 8149) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 6102) (b := 8149) (a' := 9906) (b' := 2777) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 9906) (b := 2777) (a' := 164) (b' := 11280) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 164) (b := 11280) (a' := 3664) (b' := 10522) h rfl rfl rfl
  have h := pair_fwd (k' := 83) (m := 11) (a := 3664) (b := 10522) (a' := 6443) (b' := 7750) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 1887) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_88 : caseOK 88 := by
  have h := pair_init 15313
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 3910) (b' := 10960) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 3910) (b := 10960) (a' := 12278) (b' := 7826) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 12278) (b := 7826) (a' := 10055) (b' := 9543) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 10055) (b := 9543) (a' := 538) (b' := 13866) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 538) (b := 13866) (a' := 4352) (b' := 10065) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 4352) (b := 10065) (a' := 6651) (b' := 3607) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 6651) (b := 3607) (a' := 6496) (b' := 8366) h rfl rfl rfl
  have h := pair_fwd (k' := 88) (m := 4) (a := 6496) (b := 8366) (a' := 4541) (b' := 2331) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_93 : caseOK 93 :=
  fun hp => (composite_case hp (d := 109) (q := 157) rfl (by omega) (by omega)).elim

private theorem p_98 : caseOK 98 := by
  have h := pair_init 19013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 8319) (b' := 7091) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 8319) (b := 7091) (a' := 6732) (b' := 11703) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 6732) (b := 11703) (a' := 13813) (b' := 1347) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 13813) (b := 1347) (a' := 15743) (b' := 13737) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 15743) (b := 13737) (a' := 13077) (b' := 16753) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 13077) (b := 16753) (a' := 3620) (b' := 11397) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 3620) (b := 11397) (a' := 4606) (b' := 3566) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 4606) (b := 3566) (a' := 12198) (b' := 7729) h rfl rfl rfl
  have h := pair_fwd (k' := 98) (m := 2) (a := 12198) (b := 7729) (a' := 11380) (b' := 5642) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_103 : caseOK 103 := by
  have h := pair_init 21013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 9353) (b' := 10265) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 9353) (b := 10265) (a' := 11777) (b' := 148) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 11777) (b := 148) (a' := 1720) (b' := 3710) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 1720) (b := 3710) (a' := 9302) (b' := 19930) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 9302) (b := 19930) (a' := 1880) (b' := 1683) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 1880) (b := 1683) (a' := 17073) (b' := 14261) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 17073) (b := 14261) (a' := 2486) (b' := 10865) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 2486) (b := 10865) (a' := 8348) (b' := 12174) h rfl rfl rfl
  have h := pair_fwd (k' := 103) (m := 7) (a := 8348) (b := 12174) (a' := 5947) (b' := 2875) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_108 : caseOK 108 :=
  fun hp => (composite_case hp (d := 29) (q := 797) rfl (by omega) (by omega)).elim

private theorem c_113 : caseOK 113 :=
  fun hp => (composite_case hp (d := 17) (q := 1489) rfl (by omega) (by omega)).elim

private theorem c_118 : caseOK 118 :=
  fun hp => (composite_case hp (d := 53) (q := 521) rfl (by omega) (by omega)).elim

private theorem p_123 : caseOK 123 := by
  have h := pair_init 30013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 29938) (b' := 24133) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 29938) (b := 24133) (a' := 28069) (b' := 20818) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 28069) (b := 20818) (a' := 11074) (b' := 12673) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 11074) (b := 12673) (a' := 21573) (b' := 17345) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 21573) (b := 17345) (a' := 29780) (b' := 25132) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 29780) (b := 25132) (a' := 16587) (b' := 14) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 16587) (b := 14) (a' := 22854) (b' := 19475) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 22854) (b := 19475) (a' := 20417) (b' := 11614) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 20417) (b := 11614) (a' := 10961) (b' := 1653) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 10961) (b := 1653) (a' := 6151) (b' := 26792) h rfl rfl rfl
  have h := pair_fwd (k' := 123) (m := 3) (a := 6151) (b := 26792) (a' := 20295) (b' := 29799) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 29585) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_128 : caseOK 128 :=
  fun hp => (composite_case hp (d := 13) (q := 2501) rfl (by omega) (by omega)).elim

private theorem c_133 : caseOK 133 :=
  fun hp => (composite_case hp (d := 13) (q := 2701) rfl (by omega) (by omega)).elim

private theorem p_138 : caseOK 138 := by
  have h := pair_init 37813
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 9518) (b' := 24329) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 9518) (b := 24329) (a' := 34231) (b' := 34423) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 34231) (b := 34423) (a' := 28810) (b' := 33109) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 28810) (b := 33109) (a' := 36045) (b' := 5007) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 36045) (b := 5007) (a' := 13202) (b' := 30540) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 13202) (b := 30540) (a' := 19565) (b' := 37365) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 19565) (b := 37365) (a' := 8078) (b' := 5547) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 8078) (b := 5547) (a' := 23338) (b' := 33679) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 23338) (b := 33679) (a' := 18798) (b' := 37084) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 18798) (b := 37084) (a' := 28568) (b' := 26874) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 28568) (b := 26874) (a' := 5512) (b' := 23897) h rfl rfl rfl
  have h := pair_fwd (k' := 138) (m := 6) (a := 5512) (b := 23897) (a' := 15217) (b' := 33161) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 28509) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_143 : caseOK 143 :=
  fun hp => (composite_case hp (d := 17) (q := 2389) rfl (by omega) (by omega)).elim

private theorem c_148 : caseOK 148 :=
  fun hp => (composite_case hp (d := 53) (q := 821) rfl (by omega) (by omega)).elim

private theorem c_153 : caseOK 153 :=
  fun hp => (composite_case hp (d := 193) (q := 241) rfl (by omega) (by omega)).elim

private theorem p_158 : caseOK 158 := by
  have h := pair_init 49613
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 3011) (b' := 37698) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 3011) (b := 37698) (a' := 7039) (b' := 43747) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 7039) (b := 43747) (a' := 3232) (b' := 1026) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 3232) (b := 1026) (a' := 20887) (b' := 36855) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 20887) (b := 36855) (a' := 17310) (b' := 18942) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 17310) (b := 18942) (a' := 33647) (b' := 41574) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 33647) (b := 41574) (a' := 8676) (b' := 8920) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 8676) (b := 8920) (a' := 18107) (b' := 44690) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 18107) (b := 44690) (a' := 24384) (b' := 45844) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 24384) (b := 45844) (a' := 39321) (b' := 43316) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 39321) (b := 43316) (a' := 30652) (b' := 7453) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 30652) (b := 7453) (a' := 44397) (b' := 1843) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 44397) (b := 1843) (a' := 25581) (b' := 6858) h rfl rfl rfl
  have h := pair_fwd (k' := 158) (m := 2) (a := 25581) (b := 6858) (a' := 29682) (b' := 46184) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 42755) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_163 : caseOK 163 := by
  have h := pair_init 52813
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 31979) (b' := 40503) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 31979) (b := 40503) (a' := 14018) (b' := 6612) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 14018) (b := 6612) (a' := 21646) (b' := 30608) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 21646) (b := 30608) (a' := 6097) (b' := 201) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 6097) (b := 201) (a' := 44521) (b' := 19779) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 44521) (b := 19779) (a' := 5767) (b' := 1683) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 5767) (b := 1683) (a' := 48071) (b' := 26482) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 48071) (b := 26482) (a' := 24387) (b' := 10798) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 24387) (b := 10798) (a' := 2206) (b' := 31327) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 2206) (b := 31327) (a' := 31677) (b' := 29710) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 31677) (b := 29710) (a' := 27310) (b' := 14388) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 27310) (b := 14388) (a' := 33689) (b' := 41082) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 33689) (b := 41082) (a' := 4816) (b' := 20943) h rfl rfl rfl
  have h := pair_fwd (k' := 163) (m := 7) (a := 4816) (b := 20943) (a' := 26161) (b' := 49651) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 46489) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_168 : caseOK 168 := by
  have h := pair_init 56113
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 28938) (b' := 21032) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 28938) (b := 21032) (a' := 22615) (b' := 22418) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 22615) (b := 22418) (a' := 48366) (b' := 23873) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 48366) (b := 23873) (a' := 13526) (b' := 2115) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 13526) (b := 2115) (a' := 2826) (b' := 49067) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 2826) (b := 49067) (a' := 50950) (b' := 4317) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 50950) (b := 4317) (a' := 52780) (b' := 36604) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 52780) (b := 36604) (a' := 6984) (b' := 45973) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 6984) (b := 45973) (a' := 19303) (b' := 11780) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 19303) (b := 11780) (a' := 20834) (b' := 8119) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 20834) (b := 8119) (a' := 46147) (b' := 11936) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 46147) (b := 11936) (a' := 54218) (b' := 44303) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 54218) (b := 44303) (a' := 41728) (b' := 43657) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 41728) (b := 43657) (a' := 16160) (b' := 44643) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 33173) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_173 : caseOK 173 := by
  have h := pair_init 59513
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 26946) (b' := 40976) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 26946) (b := 40976) (a' := 42374) (b' := 54120) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 42374) (b := 54120) (a' := 54055) (b' := 41325) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 54055) (b := 41325) (a' := 16499) (b' := 6938) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 16499) (b := 6938) (a' := 16825) (b' := 1658) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 16825) (b := 1658) (a' := 17092) (b' := 2420) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 17092) (b := 2420) (a' := 2936) (b' := 37743) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 2936) (b := 37743) (a' := 23718) (b' := 26563) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 23718) (b := 26563) (a' := 8366) (b' := 26630) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 8366) (b := 26630) (a' := 22319) (b' := 43766) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 22319) (b := 43766) (a' := 52335) (b' := 25758) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 52335) (b := 25758) (a' := 35996) (b' := 1105) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 35996) (b := 1105) (a' := 44392) (b' := 21063) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 44392) (b := 21063) (a' := 48703) (b' := 242) h rfl rfl rfl
  have h := pair_fwd (k' := 173) (m := 5) (a := 48703) (b := 242) (a' := 42056) (b' := 22927) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_178 : caseOK 178 :=
  fun hp => (composite_case hp (d := 61) (q := 1033) rfl (by omega) (by omega)).elim

private theorem c_183 : caseOK 183 :=
  fun hp => (composite_case hp (d := 29) (q := 2297) rfl (by omega) (by omega)).elim

private theorem p_188 : caseOK 188 := by
  have h := pair_init 70313
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 64011) (b' := 29444) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 64011) (b := 29444) (a' := 39349) (b' := 70232) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 39349) (b := 70232) (a' := 4849) (b' := 4608) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 4849) (b := 4608) (a' := 3928) (b' := 47129) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 3928) (b := 47129) (a' := 10641) (b' := 24476) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 10641) (b := 24476) (a' := 68167) (b' := 54971) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 68167) (b := 54971) (a' := 6173) (b' := 59086) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 6173) (b := 59086) (a' := 63359) (b' := 58896) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 63359) (b := 58896) (a' := 59115) (b' := 62574) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 59115) (b := 62574) (a' := 8256) (b' := 9764) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 8256) (b := 9764) (a' := 59193) (b' := 68506) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 59193) (b := 68506) (a' := 62186) (b' := 17448) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 62186) (b := 17448) (a' := 44865) (b' := 52643) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 44865) (b := 52643) (a' := 68740) (b' := 24347) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 68740) (b := 24347) (a' := 64360) (b' := 29327) h rfl rfl rfl
  have h := pair_fwd (k' := 188) (m := 8) (a := 64360) (b := 29327) (a' := 33526) (b' := 64732) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 59151) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_193 : caseOK 193 :=
  fun hp => (composite_case hp (d := 13) (q := 5701) rfl (by omega) (by omega)).elim

private theorem c_198 : caseOK 198 :=
  fun hp => (composite_case hp (d := 13) (q := 6001) rfl (by omega) (by omega)).elim

private theorem p_203 : caseOK 203 := by
  have h := pair_init 82013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 79831) (b' := 45680) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 79831) (b := 45680) (a' := 69977) (b' := 54048) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 69977) (b := 54048) (a' := 37837) (b' := 11667) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 37837) (b := 11667) (a' := 59093) (b' := 5388) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 59093) (b := 5388) (a' := 40971) (b' := 12932) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 40971) (b := 12932) (a' := 50313) (b' := 50313) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 50313) (b := 50313) (a' := 53200) (b' := 35408) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 53200) (b := 35408) (a' := 13627) (b' := 18618) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 13627) (b := 18618) (a' := 76376) (b' := 26111) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 76376) (b := 26111) (a' := 67421) (b' := 32992) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 67421) (b := 32992) (a' := 64604) (b' := 30121) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 64604) (b := 30121) (a' := 74817) (b' := 66724) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 74817) (b := 66724) (a' := 66982) (b' := 38468) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 66982) (b := 38468) (a' := 36532) (b' := 31016) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 36532) (b := 31016) (a' := 53774) (b' := 36285) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 53774) (b := 36285) (a' := 29478) (b' := 41277) h rfl rfl rfl
  have h := pair_fwd (k' := 203) (m := 11) (a := 29478) (b := 41277) (a' := 77283) (b' := 62274) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 42535) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_208 : caseOK 208 := by
  have h := pair_init 86113
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 65814) (b' := 41094) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 65814) (b := 41094) (a' := 72408) (b' := 9525) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 72408) (b := 9525) (a' := 67293) (b' := 6511) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 67293) (b := 6511) (a' := 24251) (b' := 7183) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 24251) (b := 7183) (a' := 28178) (b' := 58785) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 28178) (b := 58785) (a' := 9600) (b' := 1779) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 9600) (b := 1779) (a' := 71565) (b' := 70637) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 71565) (b := 70637) (a' := 35185) (b' := 74447) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 35185) (b := 74447) (a' := 38210) (b' := 16140) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 38210) (b := 16140) (a' := 41324) (b' := 60175) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 41324) (b := 60175) (a' := 67386) (b' := 83010) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 67386) (b := 83010) (a' := 74212) (b' := 28026) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 74212) (b := 28026) (a' := 72265) (b' := 47686) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 72265) (b := 47686) (a' := 11851) (b' := 45466) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 11851) (b := 45466) (a' := 71483) (b' := 720) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 71483) (b := 720) (a' := 82934) (b' := 32461) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 82934) (b := 32461) (a' := 53146) (b' := 50217) h rfl rfl rfl
  have h := pair_fwd (k' := 208) (m := 4) (a := 53146) (b := 50217) (a' := 6288) (b' := 63527) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 40941) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_213 : caseOK 213 := by
  have h := pair_init 90313
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 14693) (b' := 71761) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 14693) (b := 71761) (a' := 45523) (b' := 70411) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 45523) (b := 70411) (a' := 76376) (b' := 14062) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 76376) (b := 14062) (a' := 37168) (b' := 21270) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 37168) (b := 21270) (a' := 52971) (b' := 87542) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 52971) (b := 87542) (a' := 57877) (b' := 87429) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 57877) (b := 87429) (a' := 70987) (b' := 81677) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 70987) (b := 81677) (a' := 23033) (b' := 53671) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 23033) (b := 53671) (a' := 88566) (b' := 9153) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 88566) (b := 9153) (a' := 88649) (b' := 66297) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 88649) (b := 66297) (a' := 47440) (b' := 58117) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 47440) (b := 58117) (a' := 41932) (b' := 71469) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 41932) (b := 71469) (a' := 26049) (b' := 27223) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 26049) (b := 27223) (a' := 30848) (b' := 912) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 30848) (b := 912) (a' := 39664) (b' := 53696) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 39664) (b := 53696) (a' := 42561) (b' := 90112) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 42561) (b := 90112) (a' := 70599) (b' := 28892) h rfl rfl rfl
  have h := pair_fwd (k' := 213) (m := 9) (a := 70599) (b := 28892) (a' := 13584) (b' := 44792) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_218 : caseOK 218 := by
  have h := pair_init 94613
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 39245) (b' := 70594) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 39245) (b := 70594) (a' := 56609) (b' := 3664) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 56609) (b := 3664) (a' := 57639) (b' := 75000) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 57639) (b := 75000) (a' := 13992) (b' := 23680) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 13992) (b := 23680) (a' := 91539) (b' := 79595) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 91539) (b := 79595) (a' := 74202) (b' := 57030) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 74202) (b := 57030) (a' := 67094) (b' := 6073) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 67094) (b := 6073) (a' := 11568) (b' := 90447) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 11568) (b := 90447) (a' := 54294) (b' := 45117) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 54294) (b := 45117) (a' := 21259) (b' := 88801) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 21259) (b := 88801) (a' := 20921) (b' := 36712) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 20921) (b := 36712) (a' := 51821) (b' := 79022) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 51821) (b := 79022) (a' := 3454) (b' := 26564) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 3454) (b := 26564) (a' := 58122) (b' := 58284) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 58122) (b := 58284) (a' := 6201) (b' := 90648) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 6201) (b := 90648) (a' := 68309) (b' := 60342) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 68309) (b := 60342) (a' := 93819) (b' := 33451) h rfl rfl rfl
  have h := pair_fwd (k' := 216) (m := 12) (a := 93819) (b := 33451) (a' := 2446) (b' := 51828) h rfl rfl rfl
  have h := pair_fwd (k' := 218) (m := 2) (a := 2446) (b := 51828) (a' := 87919) (b' := 68699) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 42785) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_223 : caseOK 223 := by
  have h := pair_init 99013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 74554) (b' := 75719) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 74554) (b := 75719) (a' := 71152) (b' := 27144) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 71152) (b := 27144) (a' := 7033) (b' := 82884) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 7033) (b := 82884) (a' := 95721) (b' := 2310) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 95721) (b := 2310) (a' := 39120) (b' := 34080) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 39120) (b := 34080) (a' := 30410) (b' := 33641) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 30410) (b := 33641) (a' := 32174) (b' := 30569) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 32174) (b := 30569) (a' := 32832) (b' := 19481) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 32832) (b := 19481) (a' := 74745) (b' := 46322) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 74745) (b := 46322) (a' := 16502) (b' := 98568) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 16502) (b := 98568) (a' := 2412) (b' := 72758) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 2412) (b := 72758) (a' := 73701) (b' := 20494) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 73701) (b := 20494) (a' := 58147) (b' := 28673) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 58147) (b := 28673) (a' := 15742) (b' := 30877) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 15742) (b := 30877) (a' := 58910) (b' := 25723) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 58910) (b := 25723) (a' := 83301) (b' := 75225) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 83301) (b := 75225) (a' := 98514) (b' := 8709) h rfl rfl rfl
  have h := pair_fwd (k' := 216) (m := 12) (a := 98514) (b := 8709) (a' := 74314) (b' := 51306) h rfl rfl rfl
  have h := pair_fwd (k' := 223) (m := 7) (a := 74314) (b := 51306) (a' := 3459) (b' := 93198) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 87383) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_228 : caseOK 228 :=
  fun hp => (composite_case hp (d := 17) (q := 6089) rfl (by omega) (by omega)).elim

private theorem c_233 : caseOK 233 :=
  fun hp => (composite_case hp (d := 73) (q := 1481) rfl (by omega) (by omega)).elim

private theorem c_238 : caseOK 238 :=
  fun hp => (composite_case hp (d := 37) (q := 3049) rfl (by omega) (by omega)).elim

private theorem c_243 : caseOK 243 :=
  fun hp => (composite_case hp (d := 337) (q := 349) rfl (by omega) (by omega)).elim

private theorem c_248 : caseOK 248 :=
  fun hp => (composite_case hp (d := 101) (q := 1213) rfl (by omega) (by omega)).elim

private theorem c_253 : caseOK 253 :=
  fun hp => (composite_case hp (d := 29) (q := 4397) rfl (by omega) (by omega)).elim

private theorem c_258 : caseOK 258 :=
  fun hp => (composite_case hp (d := 13) (q := 10201) rfl (by omega) (by omega)).elim

private theorem c_263 : caseOK 263 :=
  fun hp => (composite_case hp (d := 13) (q := 10601) rfl (by omega) (by omega)).elim

private theorem p_268 : caseOK 268 := by
  have h := pair_init 143113
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 107864) (b' := 2389) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 107864) (b := 2389) (a' := 23230) (b' := 83696) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 23230) (b := 83696) (a' := 133631) (b' := 111047) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 133631) (b := 111047) (a' := 50105) (b' := 67975) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 50105) (b := 67975) (a' := 81356) (b' := 16055) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 81356) (b := 16055) (a' := 6727) (b' := 77800) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 6727) (b := 77800) (a' := 94873) (b' := 38743) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 94873) (b := 38743) (a' := 19230) (b' := 84201) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 19230) (b := 84201) (a' := 49559) (b' := 95917) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 49559) (b := 95917) (a' := 110216) (b' := 121342) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 110216) (b := 121342) (a' := 83001) (b' := 72879) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 83001) (b := 72879) (a' := 2792) (b' := 139472) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 2792) (b := 139472) (a' := 62325) (b' := 14683) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 62325) (b := 14683) (a' := 77096) (b' := 93460) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 77096) (b := 93460) (a' := 98363) (b' := 69433) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 98363) (b := 69433) (a' := 69778) (b' := 4748) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 69778) (b := 4748) (a' := 34525) (b' := 1669) h rfl rfl rfl
  have h := pair_fwd (k' := 216) (m := 12) (a := 34525) (b := 1669) (a' := 51339) (b' := 52308) h rfl rfl rfl
  have h := pair_fwd (k' := 228) (m := 12) (a := 51339) (b := 52308) (a' := 40401) (b' := 114932) h rfl rfl rfl
  have h := pair_fwd (k' := 240) (m := 12) (a := 40401) (b := 114932) (a' := 131699) (b' := 63135) h rfl rfl rfl
  have h := pair_fwd (k' := 252) (m := 12) (a := 131699) (b := 63135) (a' := 84198) (b' := 116804) h rfl rfl rfl
  have h := pair_fwd (k' := 264) (m := 12) (a := 84198) (b := 116804) (a' := 93485) (b' := 72708) h rfl rfl rfl
  have h := pair_fwd (k' := 268) (m := 4) (a := 93485) (b := 72708) (a' := 106244) (b' := 131031) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 118949) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem p_273 : caseOK 273 := by
  have h := pair_init 148513
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 50664) (b' := 47175) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 50664) (b := 47175) (a' := 112311) (b' := 54491) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 112311) (b := 54491) (a' := 132866) (b' := 14240) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 132866) (b := 14240) (a' := 133227) (b' := 14997) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 133227) (b := 14997) (a' := 42179) (b' := 10044) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 42179) (b := 10044) (a' := 40431) (b' := 104733) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 40431) (b := 104733) (a' := 41832) (b' := 60188) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 41832) (b := 60188) (a' := 107775) (b' := 59930) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 107775) (b := 59930) (a' := 118666) (b' := 112099) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 118666) (b := 112099) (a' := 25165) (b' := 86800) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 25165) (b := 86800) (a' := 56132) (b' := 68414) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 56132) (b := 68414) (a' := 69445) (b' := 57267) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 69445) (b := 57267) (a' := 83691) (b' := 27652) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 83691) (b := 27652) (a' := 43162) (b' := 43527) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 43162) (b := 43527) (a' := 13257) (b' := 148351) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 13257) (b := 148351) (a' := 6013) (b' := 125380) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 6013) (b := 125380) (a' := 98026) (b' := 87022) h rfl rfl rfl
  have h := pair_fwd (k' := 216) (m := 12) (a := 98026) (b := 87022) (a' := 45533) (b' := 30524) h rfl rfl rfl
  have h := pair_fwd (k' := 228) (m := 12) (a := 45533) (b := 30524) (a' := 129379) (b' := 83098) h rfl rfl rfl
  have h := pair_fwd (k' := 240) (m := 12) (a := 129379) (b := 83098) (a' := 128861) (b' := 141309) h rfl rfl rfl
  have h := pair_fwd (k' := 252) (m := 12) (a := 128861) (b := 141309) (a' := 147109) (b' := 22933) h rfl rfl rfl
  have h := pair_fwd (k' := 264) (m := 12) (a := 147109) (b := 22933) (a' := 96998) (b' := 114007) h rfl rfl rfl
  have h := pair_fwd (k' := 273) (m := 9) (a := 96998) (b := 114007) (a' := 64258) (b' := 22085) h rfl rfl rfl
  exact caseOK_of_pair_lt h (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_278 : caseOK 278 :=
  fun hp => (composite_case hp (d := 233) (q := 661) rfl (by omega) (by omega)).elim

private theorem c_283 : caseOK 283 :=
  fun hp => (composite_case hp (d := 17) (q := 9389) rfl (by omega) (by omega)).elim

private theorem p_288 : caseOK 288 := by
  have h := pair_init 165313
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 141413) (b' := 89839) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 141413) (b := 89839) (a' := 28575) (b' := 98457) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 28575) (b := 98457) (a' := 54688) (b' := 155673) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 54688) (b := 155673) (a' := 81527) (b' := 112141) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 81527) (b := 112141) (a' := 79182) (b' := 130522) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 79182) (b := 130522) (a' := 112293) (b' := 156150) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 112293) (b := 156150) (a' := 109178) (b' := 15090) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 109178) (b := 15090) (a' := 9107) (b' := 49155) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 9107) (b := 49155) (a' := 20112) (b' := 65520) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 20112) (b := 65520) (a' := 86538) (b' := 120183) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 86538) (b := 120183) (a' := 107707) (b' := 137632) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 107707) (b := 137632) (a' := 127073) (b' := 132666) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 127073) (b := 132666) (a' := 103586) (b' := 153199) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 103586) (b := 153199) (a' := 31643) (b' := 151975) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 31643) (b := 151975) (a' := 42331) (b' := 95615) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 42331) (b := 95615) (a' := 158555) (b' := 152294) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 158555) (b := 152294) (a' := 54105) (b' := 99584) h rfl rfl rfl
  have h := pair_fwd (k' := 216) (m := 12) (a := 54105) (b := 99584) (a' := 150785) (b' := 28317) h rfl rfl rfl
  have h := pair_fwd (k' := 228) (m := 12) (a := 150785) (b := 28317) (a' := 68700) (b' := 155268) h rfl rfl rfl
  have h := pair_fwd (k' := 240) (m := 12) (a := 68700) (b := 155268) (a' := 15748) (b' := 59685) h rfl rfl rfl
  have h := pair_fwd (k' := 252) (m := 12) (a := 15748) (b := 59685) (a' := 49648) (b' := 67800) h rfl rfl rfl
  have h := pair_fwd (k' := 264) (m := 12) (a := 49648) (b := 67800) (a' := 113392) (b' := 147801) h rfl rfl rfl
  have h := pair_fwd (k' := 276) (m := 12) (a := 113392) (b := 147801) (a' := 115964) (b' := 141409) h rfl rfl rfl
  have h := pair_fwd (k' := 288) (m := 12) (a := 115964) (b := 141409) (a' := 44114) (b' := 142817) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 120321) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_293 : caseOK 293 :=
  fun hp => (composite_case hp (d := 137) (q := 1249) rfl (by omega) (by omega)).elim

private theorem p_298 : caseOK 298 := by
  have h := pair_init 177013
  have h := pair_fwd (k' := 12) (m := 12) (a := 1) (b := 1) (a' := 18643) (b' := 4422) h rfl rfl rfl
  have h := pair_fwd (k' := 24) (m := 12) (a := 18643) (b := 4422) (a' := 31000) (b' := 128301) h rfl rfl rfl
  have h := pair_fwd (k' := 36) (m := 12) (a := 31000) (b := 128301) (a' := 68499) (b' := 72322) h rfl rfl rfl
  have h := pair_fwd (k' := 48) (m := 12) (a := 68499) (b := 72322) (a' := 77) (b' := 25903) h rfl rfl rfl
  have h := pair_fwd (k' := 60) (m := 12) (a := 77) (b := 25903) (a' := 161860) (b' := 9712) h rfl rfl rfl
  have h := pair_fwd (k' := 72) (m := 12) (a := 161860) (b := 9712) (a' := 132416) (b' := 98860) h rfl rfl rfl
  have h := pair_fwd (k' := 84) (m := 12) (a := 132416) (b := 98860) (a' := 89327) (b' := 174864) h rfl rfl rfl
  have h := pair_fwd (k' := 96) (m := 12) (a := 89327) (b := 174864) (a' := 141971) (b' := 47388) h rfl rfl rfl
  have h := pair_fwd (k' := 108) (m := 12) (a := 141971) (b := 47388) (a' := 2414) (b' := 30836) h rfl rfl rfl
  have h := pair_fwd (k' := 120) (m := 12) (a := 2414) (b := 30836) (a' := 168270) (b' := 108880) h rfl rfl rfl
  have h := pair_fwd (k' := 132) (m := 12) (a := 168270) (b := 108880) (a' := 154463) (b' := 68330) h rfl rfl rfl
  have h := pair_fwd (k' := 144) (m := 12) (a := 154463) (b := 68330) (a' := 153335) (b' := 3371) h rfl rfl rfl
  have h := pair_fwd (k' := 156) (m := 12) (a := 153335) (b := 3371) (a' := 140761) (b' := 132342) h rfl rfl rfl
  have h := pair_fwd (k' := 168) (m := 12) (a := 140761) (b := 132342) (a' := 101184) (b' := 95382) h rfl rfl rfl
  have h := pair_fwd (k' := 180) (m := 12) (a := 101184) (b := 95382) (a' := 174760) (b' := 41714) h rfl rfl rfl
  have h := pair_fwd (k' := 192) (m := 12) (a := 174760) (b := 41714) (a' := 34135) (b' := 165670) h rfl rfl rfl
  have h := pair_fwd (k' := 204) (m := 12) (a := 34135) (b := 165670) (a' := 279) (b' := 161991) h rfl rfl rfl
  have h := pair_fwd (k' := 216) (m := 12) (a := 279) (b := 161991) (a' := 98089) (b' := 92644) h rfl rfl rfl
  have h := pair_fwd (k' := 228) (m := 12) (a := 98089) (b := 92644) (a' := 76947) (b' := 172426) h rfl rfl rfl
  have h := pair_fwd (k' := 240) (m := 12) (a := 76947) (b := 172426) (a' := 114847) (b' := 38074) h rfl rfl rfl
  have h := pair_fwd (k' := 252) (m := 12) (a := 114847) (b := 38074) (a' := 114002) (b' := 43867) h rfl rfl rfl
  have h := pair_fwd (k' := 264) (m := 12) (a := 114002) (b := 43867) (a' := 90634) (b' := 56665) h rfl rfl rfl
  have h := pair_fwd (k' := 276) (m := 12) (a := 90634) (b := 56665) (a' := 58920) (b' := 33825) h rfl rfl rfl
  have h := pair_fwd (k' := 288) (m := 12) (a := 58920) (b := 33825) (a' := 79456) (b' := 14325) h rfl rfl rfl
  have h := pair_fwd (k' := 298) (m := 10) (a := 79456) (b := 14325) (a' := 124410) (b' := 132096) h rfl rfl rfl
  exact caseOK_of_pair_ge (r := 87179) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem c_303 : caseOK 303 :=
  fun hp => (composite_case hp (d := 197) (q := 929) rfl (by omega) (by omega)).elim

private theorem range0 (k : ℕ) (hhi : k ≤ 9) : caseOK (5 * k + 3) := by
  match k, hhi with
  | 0, _ => exact p_3
  | 1, _ => exact p_8
  | 2, _ => exact p_13
  | 3, _ => exact p_18
  | 4, _ => exact p_23
  | 5, _ => exact c_28
  | 6, _ => exact p_33
  | 7, _ => exact c_38
  | 8, _ => exact p_43
  | 9, _ => exact p_48
  | _ + 10, h => omega

private theorem range1 (k : ℕ) (hlo : 10 ≤ k) (hhi : k ≤ 19) : caseOK (5 * k + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
  match j, hhi with
  | 0, _ => exact c_53
  | 1, _ => exact c_58
  | 2, _ => exact c_63
  | 3, _ => exact c_68
  | 4, _ => exact p_73
  | 5, _ => exact c_78
  | 6, _ => exact p_83
  | 7, _ => exact p_88
  | 8, _ => exact c_93
  | 9, _ => exact p_98
  | _ + 10, h => omega

private theorem range2 (k : ℕ) (hlo : 20 ≤ k) (hhi : k ≤ 29) : caseOK (5 * k + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 20 := ⟨k - 20, by omega⟩
  match j, hhi with
  | 0, _ => exact p_103
  | 1, _ => exact c_108
  | 2, _ => exact c_113
  | 3, _ => exact c_118
  | 4, _ => exact p_123
  | 5, _ => exact c_128
  | 6, _ => exact c_133
  | 7, _ => exact p_138
  | 8, _ => exact c_143
  | 9, _ => exact c_148
  | _ + 10, h => omega

private theorem range3 (k : ℕ) (hlo : 30 ≤ k) (hhi : k ≤ 39) : caseOK (5 * k + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 30 := ⟨k - 30, by omega⟩
  match j, hhi with
  | 0, _ => exact c_153
  | 1, _ => exact p_158
  | 2, _ => exact p_163
  | 3, _ => exact p_168
  | 4, _ => exact p_173
  | 5, _ => exact c_178
  | 6, _ => exact c_183
  | 7, _ => exact p_188
  | 8, _ => exact c_193
  | 9, _ => exact c_198
  | _ + 10, h => omega

private theorem range4 (k : ℕ) (hlo : 40 ≤ k) (hhi : k ≤ 49) : caseOK (5 * k + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 40 := ⟨k - 40, by omega⟩
  match j, hhi with
  | 0, _ => exact p_203
  | 1, _ => exact p_208
  | 2, _ => exact p_213
  | 3, _ => exact p_218
  | 4, _ => exact p_223
  | 5, _ => exact c_228
  | 6, _ => exact c_233
  | 7, _ => exact c_238
  | 8, _ => exact c_243
  | 9, _ => exact c_248
  | _ + 10, h => omega

private theorem range5 (k : ℕ) (hlo : 50 ≤ k) (hhi : k ≤ 59) : caseOK (5 * k + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 50 := ⟨k - 50, by omega⟩
  match j, hhi with
  | 0, _ => exact c_253
  | 1, _ => exact c_258
  | 2, _ => exact c_263
  | 3, _ => exact p_268
  | 4, _ => exact p_273
  | 5, _ => exact c_278
  | 6, _ => exact c_283
  | 7, _ => exact p_288
  | 8, _ => exact c_293
  | 9, _ => exact p_298
  | _ + 10, h => omega

end OMA.R_mo_183108_R1_H2_R1.Proof

theorem OMA.solution : OMA.R_mo_183108_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  change OMA.R_mo_183108_R1_H2_R1.Proof.caseOK n
  obtain ⟨k, rfl⟩ : ∃ k, n = 5 * k + 3 := ⟨n / 5, by omega⟩
  have hk : k ≤ 60 := by omega
  by_cases h0 : k ≤ 9
  · exact OMA.R_mo_183108_R1_H2_R1.Proof.range0 k h0
  by_cases h1 : k ≤ 19
  · exact OMA.R_mo_183108_R1_H2_R1.Proof.range1 k (by omega) h1
  by_cases h2 : k ≤ 29
  · exact OMA.R_mo_183108_R1_H2_R1.Proof.range2 k (by omega) h2
  by_cases h3 : k ≤ 39
  · exact OMA.R_mo_183108_R1_H2_R1.Proof.range3 k (by omega) h3
  by_cases h4 : k ≤ 49
  · exact OMA.R_mo_183108_R1_H2_R1.Proof.range4 k (by omega) h4
  by_cases h5 : k ≤ 59
  · exact OMA.R_mo_183108_R1_H2_R1.Proof.range5 k (by omega) h5
  have h60 : k = 60 := by omega
  subst h60
  exact OMA.R_mo_183108_R1_H2_R1.Proof.c_303
