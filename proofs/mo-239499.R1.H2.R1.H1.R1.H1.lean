import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1

/-!
# Proof of `mo-239499.R1.H2.R1.H1.R1.H1`

We exclude all small semiprimes `p * q = 4 + n ^ 2` (with `n` odd, `p ≤ 100`, `p ≡ q ≡ 1 (mod 4)`,
`p` prime with `p < q` or `p = 65` with `q ≠ 5`) satisfying the local sign condition
`(2 : ZMod q) ^ ((p - 1) / 2) = if q % 8 = 1 then -1 else 1`.

## Proof Strategy
1. Since `n` is odd, `4 + n ^ 2 ≡ 5 (mod 8)`, forcing `p % 8 = 5 → q % 8 = 1` and
   `p % 8 = 1 → q % 8 = 5`.
2. Hence `q` divides `2 ^ ((p - 1) / 2) + 1` when `p % 8 = 5`, and `2 ^ ((p - 1) / 2) - 1` when
   `p % 8 = 1`.
3. Only twelve values of `p ≤ 100` occur (`5, 13, 17, 29, 37, 41, 53, 61, 65, 73, 89, 97`), and all
   prime divisors of the corresponding twelve numbers are `≤ 65537`, certified by a depth-9 binary
   trial-division tree `noDivTree`.
4. Only four pairs `(p, q)` survive the modular and order constraints: `(29, 113)`, `(61, 1321)`,
   `(73, 109)`, and `(89, 397)`. Each is ruled out by an explicit square-root bracket
   `s ^ 2 + 4 < p * q < (s + 1) ^ 2 + 4`.
-/

namespace MO239499R1H2R1H1R1H1Proof

private def noDivTree (x : Nat) : Nat → Nat → Bool
  | 0, d => decide (d < 2) || decide (x < d * d) || decide (x % d ≠ 0)
  | k + 1, lo => noDivTree x k lo && noDivTree x k (lo + 2 ^ k)

private lemma noDivTree_sound (x k lo : Nat) (h : noDivTree x k lo = true) :
    ∀ d, lo ≤ d → d < lo + 2 ^ k → 2 ≤ d → d * d ≤ x → x % d ≠ 0 := by
  induction k generalizing lo with
  | zero =>
    intro d hlo hhi hd2 hdd
    have hdeq : d = lo := by simp at hhi; omega
    subst hdeq
    simp only [noDivTree, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h1 | h2) | h3
    · omega
    · omega
    · exact h3
  | succ k ih =>
    simp only [noDivTree, Bool.and_eq_true] at h
    intro d hlo hhi hd2 hdd
    by_cases hlt : d < lo + 2 ^ k
    · exact ih lo h.1 d hlo hlt hd2 hdd
    · exact ih (lo + 2 ^ k) h.2 d (by omega) (by rw [pow_succ] at hhi; omega) hd2 hdd

private lemma prime_of_noDivTree (x : Nat) (hx1 : 1 < x) (hxhi : x < 512 * 512)
    (h : noDivTree x 9 0 = true) : x.Prime := by
  by_contra hnp
  let r := x.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr2 : 2 ≤ r := hr.two_le
  have hrr : r * r ≤ x := by
    have hs := Nat.minFac_sq_le_self (by omega) hnp
    simpa [pow_two] using hs
  have hrlt : r < 512 := by nlinarith
  exact noDivTree_sound x 9 0 h r (Nat.zero_le r) (by simpa using hrlt) hr2 hrr
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

private lemma prime_dvd_list_prod {p : ℕ} {L : List ℕ}
    (hp : p.Prime) (hL : ∀ q ∈ L, q.Prime) (hd : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at hd
    exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  | cons a rest ih =>
    simp only [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | hrest
    · have ha_pr : a.Prime := hL a (by simp)
      have heq : p = a := (Nat.prime_dvd_prime_iff_eq hp ha_pr).mp ha
      exact heq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih (fun q hq => hL q (List.mem_cons_of_mem a hq)) hrest)

private lemma dvd_two_pow_add_one {q e : ℕ} (hpow : (2 : ZMod q) ^ e = -1) :
    q ∣ 2 ^ e + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hpow, neg_add_cancel]

private lemma dvd_two_pow_sub_one {q e : ℕ} (hpow : (2 : ZMod q) ^ e = 1) :
    q ∣ 2 ^ e - 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have heq : (2 ^ e - 1) + 1 = 2 ^ e := Nat.sub_add_cancel h1
  have hcast := congrArg (fun z : ℕ => (z : ZMod q)) heq
  push_cast at hcast
  rw [hpow] at hcast
  linear_combination hcast

private lemma ne_four_add_sq (a s n : ℕ)
    (hlo : s * s + 4 < a) (hhi : a < (s + 1) * (s + 1) + 4) : a ≠ 4 + n ^ 2 := by
  intro heq
  by_cases hle : n ≤ s
  · have : n * n ≤ s * s := Nat.mul_le_mul hle hle
    nlinarith
  · have : (s + 1) * (s + 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

private theorem p_109 : Nat.Prime 109 := prime_of_noDivTree 109 (by decide) (by decide) (by decide)
private theorem p_113 : Nat.Prime 113 := prime_of_noDivTree 113 (by decide) (by decide) (by decide)
private theorem p_157 : Nat.Prime 157 := prime_of_noDivTree 157 (by decide) (by decide) (by decide)
private theorem p_241 : Nat.Prime 241 := prime_of_noDivTree 241 (by decide) (by decide) (by decide)
private theorem p_257 : Nat.Prime 257 := prime_of_noDivTree 257 (by decide) (by decide) (by decide)
private theorem p_397 : Nat.Prime 397 := prime_of_noDivTree 397 (by decide) (by decide) (by decide)
private theorem p_673 : Nat.Prime 673 := prime_of_noDivTree 673 (by decide) (by decide) (by decide)
private theorem p_683 : Nat.Prime 683 := prime_of_noDivTree 683 (by decide) (by decide) (by decide)
private theorem p_1321 : Nat.Prime 1321 := prime_of_noDivTree 1321 (by decide) (by decide) (by decide)
private theorem p_1613 : Nat.Prime 1613 := prime_of_noDivTree 1613 (by decide) (by decide) (by decide)
private theorem p_2113 : Nat.Prime 2113 := prime_of_noDivTree 2113 (by decide) (by decide) (by decide)
private theorem p_65537 : Nat.Prime 65537 := prime_of_noDivTree 65537 (by decide) (by decide) (by decide)

private lemma p_mem_candidates {p : ℕ} (hp : p.Prime ∨ p = 65) (hp4 : p % 4 = 1) (hp100 : p ≤ 100) :
    p ∈ ([5, 13, 17, 29, 37, 41, 53, 61, 65, 73, 89, 97] : List ℕ) := by
  have hk : p / 4 < 25 := by omega
  have hpeq : p = 4 * (p / 4) + 1 := by omega
  set k := p / 4
  interval_cases k <;> rw [hpeq] at hp ⊢ <;> first | decide | (exfalso; norm_num at hp)

end MO239499R1H2R1H1R1H1Proof

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1.H1 := by
  intro n p q hn hpc hq hp4 hq4 hp100 hprod hpow
  have h5 : (p * q) % 8 = 5 := by
    rw [← hprod, Nat.add_mod, Nat.pow_mod]
    have hmod8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases hmod8 with h | h | h | h <;> rw [h]
  have hp_cand : p ∈ ([5, 13, 17, 29, 37, 41, 53, 61, 65, 73, 89, 97] : List ℕ) :=
    MO239499R1H2R1H1R1H1Proof.p_mem_candidates
      (hpc.imp (fun h => h.1) (fun h => h.1)) hp4 hp100
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_cand
  rcases hp_cand with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- p = 5
    have hq8 : q % 8 = 1 := by rw [Nat.mul_mod] at h5; omega
    rw [if_pos hq8] at hpow
    have hd : q ∣ ([5] : List ℕ).prod :=
      (by decide : 2 ^ ((5 - 1) / 2) + 1 = ([5] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_add_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by simp only [List.mem_singleton] at h; subst h; decide) hd
    simp only [List.mem_singleton] at hmem; omega
  · -- p = 13
    have hq8 : q % 8 = 1 := by rw [Nat.mul_mod] at h5; omega
    rw [if_pos hq8] at hpow
    have hd : q ∣ ([5, 13] : List ℕ).prod :=
      (by decide : 2 ^ ((13 - 1) / 2) + 1 = ([5, 13] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_add_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> decide) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> omega
  · -- p = 17
    have hq8 : q % 8 = 5 := by rw [Nat.mul_mod] at h5; omega
    rw [if_neg (by omega)] at hpow
    have hd : q ∣ ([3, 5, 17] : List ℕ).prod :=
      (by decide : 2 ^ ((17 - 1) / 2) - 1 = ([3, 5, 17] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_sub_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> decide) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
  · -- p = 29
    have hq8 : q % 8 = 1 := by rw [Nat.mul_mod] at h5; omega
    rw [if_pos hq8] at hpow
    have hd : q ∣ ([5, 29, 113] : List ℕ).prod :=
      (by decide : 2 ^ ((29 - 1) / 2) + 1 = ([5, 29, 113] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_add_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_113) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · omega
    · omega
    · exact MO239499R1H2R1H1R1H1Proof.ne_four_add_sq (29 * 113) 57 n (by decide) (by decide) hprod.symm
  · -- p = 37
    have hq8 : q % 8 = 1 := by rw [Nat.mul_mod] at h5; omega
    rw [if_pos hq8] at hpow
    have hd : q ∣ ([5, 13, 37, 109] : List ℕ).prod :=
      (by decide : 2 ^ ((37 - 1) / 2) + 1 = ([5, 13, 37, 109] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_add_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_109) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> omega
  · -- p = 41
    have hq8 : q % 8 = 5 := by rw [Nat.mul_mod] at h5; omega
    rw [if_neg (by omega)] at hpow
    have hd : q ∣ ([3, 5, 5, 11, 31, 41] : List ℕ).prod :=
      (by decide : 2 ^ ((41 - 1) / 2) - 1 = ([3, 5, 5, 11, 31, 41] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_sub_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
  · -- p = 53
    have hq8 : q % 8 = 1 := by rw [Nat.mul_mod] at h5; omega
    rw [if_pos hq8] at hpow
    have hd : q ∣ ([5, 53, 157, 1613] : List ℕ).prod :=
      (by decide : 2 ^ ((53 - 1) / 2) + 1 = ([5, 53, 157, 1613] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_add_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_157
        · exact MO239499R1H2R1H1R1H1Proof.p_1613) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> omega
  · -- p = 61
    have hq8 : q % 8 = 1 := by rw [Nat.mul_mod] at h5; omega
    rw [if_pos hq8] at hpow
    have hd : q ∣ ([5, 5, 13, 41, 61, 1321] : List ℕ).prod :=
      (by decide : 2 ^ ((61 - 1) / 2) + 1 = ([5, 5, 13, 41, 61, 1321] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_add_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_1321) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
    · omega
    · exact MO239499R1H2R1H1R1H1Proof.ne_four_add_sq (61 * 1321) 283 n (by decide) (by decide) hprod.symm
  · -- p = 65
    have hq8 : q % 8 = 5 := by rw [Nat.mul_mod] at h5; omega
    rw [if_neg (by omega)] at hpow
    have hd : q ∣ ([3, 5, 17, 257, 65537] : List ℕ).prod :=
      (by decide : 2 ^ ((65 - 1) / 2) - 1 = ([3, 5, 17, 257, 65537] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_sub_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_257
        · exact MO239499R1H2R1H1R1H1Proof.p_65537) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · omega
    · rcases hpc with ⟨hp65, _⟩ | ⟨_, hq5⟩
      · exact absurd hp65 (by decide)
      · exact hq5 rfl
    · omega
    · omega
    · omega
  · -- p = 73
    have hq8 : q % 8 = 5 := by rw [Nat.mul_mod] at h5; omega
    rw [if_neg (by omega)] at hpow
    have hd : q ∣ ([3, 3, 3, 5, 7, 13, 19, 37, 73, 109] : List ℕ).prod :=
      (by decide : 2 ^ ((73 - 1) / 2) - 1 = ([3, 3, 3, 5, 7, 13, 19, 37, 73, 109] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_sub_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_109) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
    · omega
    · rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
    · omega
    · rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
    · omega
    · exact MO239499R1H2R1H1R1H1Proof.ne_four_add_sq (73 * 109) 89 n (by decide) (by decide) hprod.symm
  · -- p = 89
    have hq8 : q % 8 = 5 := by rw [Nat.mul_mod] at h5; omega
    rw [if_neg (by omega)] at hpow
    have hd : q ∣ ([3, 5, 23, 89, 397, 683, 2113] : List ℕ).prod :=
      (by decide : 2 ^ ((89 - 1) / 2) - 1 = ([3, 5, 23, 89, 397, 683, 2113] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_sub_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_397
        · exact MO239499R1H2R1H1R1H1Proof.p_683
        · exact MO239499R1H2R1H1R1H1Proof.p_2113) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
    · omega
    · omega
    · exact MO239499R1H2R1H1R1H1Proof.ne_four_add_sq (89 * 397) 187 n (by decide) (by decide) hprod.symm
    · omega
    · omega
  · -- p = 97
    have hq8 : q % 8 = 5 := by rw [Nat.mul_mod] at h5; omega
    rw [if_neg (by omega)] at hpow
    have hd : q ∣ ([3, 3, 5, 7, 13, 17, 97, 241, 257, 673] : List ℕ).prod :=
      (by decide : 2 ^ ((97 - 1) / 2) - 1 = ([3, 3, 5, 7, 13, 17, 97, 241, 257, 673] : List ℕ).prod) ▸
        MO239499R1H2R1H1R1H1Proof.dvd_two_pow_sub_one hpow
    have hmem := MO239499R1H2R1H1R1H1Proof.prime_dvd_list_prod hq
      (fun _ h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact MO239499R1H2R1H1R1H1Proof.p_241
        · exact MO239499R1H2R1H1R1H1Proof.p_257
        · exact MO239499R1H2R1H1R1H1Proof.p_673) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hpc with ⟨_, hpq⟩ | ⟨h65, _⟩ <;> omega
