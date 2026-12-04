import OMAStatements.S_oeis_a062647
open OMA.S_oeis_a062647

lemma a062647_pow_le (k : ℕ) : 80 ^ k ≤ 81 ^ k := by
  exact pow_le_pow_left' (by norm_num) k

lemma a062647_gap_step (k : ℕ) : gap (k + 1) = 81 * gap k + 80 ^ k := by
  have h := Nat.sub_add_cancel (a062647_pow_le k)
  have h' := Nat.sub_add_cancel (a062647_pow_le (k + 1))
  change gap k + 80 ^ k = 81 ^ k at h
  change gap (k + 1) + 80 ^ (k + 1) = 81 ^ (k + 1) at h'
  rw [pow_succ, pow_succ] at h'
  omega

lemma a062647_gap_strict : StrictMono gap := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [a062647_gap_step]
  have h : 0 < (80 : ℕ) ^ k := pow_pos (by decide) _
  omega

lemma a062647_cast_gap (m k : ℕ) :
    (gap k : ZMod m) = (81 : ZMod m) ^ k - (80 : ZMod m) ^ k := by
  simp [gap, Nat.cast_sub (a062647_pow_le k)]

lemma a062647_odd (k : ℕ) (hk : 2 ≤ k) (hp : (gap k).Prime) : ¬ 2 ∣ k := by
  rintro ⟨j, rfl⟩
  have hz : (gap (2 * j) : ZMod 7) = 0 := by
    rw [a062647_cast_gap, pow_mul, pow_mul]
    have h : (81 : ZMod 7) ^ 2 = (80 : ZMod 7) ^ 2 := by decide
    rw [h, sub_self]
  have hd : 7 ∣ gap (2 * j) := by
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have h := (Nat.dvd_prime hp).mp hd
  have hg := a062647_gap_strict.monotone hk
  have h2 : gap 2 = 161 := by decide
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k p hk hp hd
  have hpg : p = gap k := by
    rcases (Nat.dvd_prime hk).mp hd with h | h
    · exact (hp.ne_one h).elim
    · exact h
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num [gap] at hk
  have hg := a062647_gap_strict.monotone hk2
  have h2 : gap 2 = 161 := by decide
  have hp2 : 2 < p := by omega
  let : Fact p.Prime := ⟨hp⟩
  have h80 : (80 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((80 : ℕ) : ZMod p) = 0 := by exact hz
    have hd' := (ZMod.natCast_eq_zero_iff _ _).mp hz'
    have hle := Nat.le_of_dvd (by decide : 0 < 80) hd'
    omega
  let x : ZMod p := 81 / 80
  have hxk : x ^ k = 1 := by
    have hz : (gap k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [a062647_cast_gap, sub_eq_zero] at hz
    change (81 / 80 : ZMod p) ^ k = 1
    rw [div_pow, hz, div_self (pow_ne_zero _ h80)]
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : k ≠ 0)] at hxk
    exact zero_ne_one hxk
  have hxd : x ^ orderOf x = 1 := pow_orderOf_eq_one x
  have hdvd : orderOf x ∣ k := orderOf_dvd_of_pow_eq_one hxk
  have hdp : p ∣ gap (orderOf x) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [a062647_cast_gap, sub_eq_zero]
    change (81 / 80 : ZMod p) ^ orderOf x = 1 at hxd
    rw [div_pow, div_eq_iff (pow_ne_zero _ h80), one_mul] at hxd
    exact hxd
  have hdk : orderOf x = k := by
    apply le_antisymm (Nat.le_of_dvd (by omega) hdvd)
    by_contra! h
    have hlt := a062647_gap_strict h
    have hpos : 0 < gap (orderOf x) := by
      have hxpos : 0 < orderOf x := Nat.pos_of_ne_zero (fun hh => by
        rw [hh] at hdvd
        simp at hdvd
        omega)
      simpa only [show gap 0 = 0 by decide] using a062647_gap_strict hxpos
    have := Nat.le_of_dvd hpos hdp
    omega
  have hkdiv : k ∣ p - 1 := by
    rw [← hdk]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  obtain ⟨m, hm⟩ := hkdiv
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h2dvd : 2 ∣ k * m := by omega
  have hmdvd : 2 ∣ m :=
    ((by decide : Nat.Prime 2).dvd_mul.mp h2dvd).resolve_left (a062647_odd k hk2 hk)
  obtain ⟨n, hn⟩ := hmdvd
  refine ⟨n, ?_, ?_⟩
  · by_contra! h
    have hn0 : n = 0 := by omega
    simp [hn, hn0] at hm
    omega
  · rw [hn] at hm
    have heq : k * (2 * n) = 2 * n * k := by ac_rfl
    omega
