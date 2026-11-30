import OMAStatements.S_mo_408153
import Mathlib

namespace OMA.P408153

lemma euler_dvd (p r : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (p : ℤ) ^ (r + 1) ∣ a ^ ((p - 1) * p ^ r) - 1 := by
  have hcop : IsCoprime (p : ℤ) a :=
    (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 ha
  have hcop2 : IsCoprime a ((p : ℤ) ^ (r + 1)) := (hcop.pow_left).symm
  obtain ⟨u, v, huv⟩ := hcop2
  have hu : IsUnit ((a : ZMod (p ^ (r + 1)))) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ (r + 1))) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_pow, Int.cast_natCast] at this
    have h0 : ((p : ZMod (p ^ (r + 1))) ^ (r + 1)) = 0 := by
      rw [← Nat.cast_pow]; exact ZMod.natCast_self _
    rw [h0, mul_zero, add_zero] at this
    exact IsUnit.of_mul_eq_one (u : ZMod (p ^ (r + 1))) (by rw [mul_comm]; exact this)
  haveI : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := ZMod.pow_totient hu.unit
  have h2 : ((a : ZMod (p ^ (r + 1))) ^ ((p - 1) * p ^ r)) = 1 := by
    have h3 : Nat.totient (p ^ (r + 1)) = (p - 1) * p ^ r := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos r)]; simp [mul_comm]
    rw [h3] at h1
    have := congrArg (fun x : (ZMod (p ^ (r + 1)))ˣ => (x : ZMod (p ^ (r + 1)))) h1
    simpa using this
  have h4 : (((a ^ ((p - 1) * p ^ r) - 1 : ℤ)) : ZMod (p ^ (r + 1))) = 0 := by
    push_cast; rw [h2]; simp
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4
  simpa using this

lemma two_pow_dvd (a : ℤ) (ha : ¬ (2 : ℤ) ∣ a) : ∀ r : ℕ, 0 < r → (2 : ℤ) ^ (r + 2) ∣ a ^ (2 ^ r) - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨m, hm⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    subst hm
    have : (2 * m + 1) ^ (2 ^ 1) - 1 = 4 * (m * (m + 1)) := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self m
    rw [hk]
    exact ⟨k, by ring⟩
  | succ r hr ih =>
    have hodd : ¬ (2 : ℤ) ∣ a ^ (2 ^ r) := fun h => ha (Prime.dvd_of_dvd_pow Int.prime_two h)
    obtain ⟨m, hm⟩ : ∃ m, a ^ (2 ^ r) = 2 * m + 1 := ⟨a ^ (2 ^ r) / 2, by omega⟩
    have e : a ^ (2 ^ (r + 1)) - 1 = (a ^ (2 ^ r) - 1) * (2 * (m + 1)) := by
      rw [pow_succ, pow_mul, hm]; ring
    rw [e]
    have : (2 : ℤ) ^ (r + 1 + 2) = 2 ^ (r + 2) * 2 := by ring
    rw [this]
    exact mul_dvd_mul ih ⟨m + 1, rfl⟩

lemma val_eq (p r : ℕ) (hp : p.Prime) (e : ℕ)
    (he : e = (if p = 2 ∧ 0 < r then r + 2 else r + 1)) :
    padicValNat p ((p + 1) ^ ((p - 1) * p ^ r) - 1) = e := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hN : (p - 1) * p ^ r ≠ 0 := mul_ne_zero (by have := hp.two_le; omega) (pow_ne_zero _ hp.ne_zero)
  by_cases h2 : p = 2
  · subst h2
    by_cases hr : 0 < r
    · rw [if_pos ⟨rfl, hr⟩] at he
      subst he
      have hev : Even ((2 - 1) * 2 ^ r) := by
        simp only [Nat.add_one_sub_one, one_mul]
        exact (Nat.even_pow.2 ⟨even_two, hr.ne'⟩)
      have := padicValNat.pow_two_sub_one (x := 2 + 1) (n := (2 - 1) * 2 ^ r) (by norm_num) (by norm_num) hN hev
      have e1 : padicValNat 2 (2 + 1 + 1) = 2 := by
        have : (2 + 1 + 1 : ℕ) = 2 ^ 2 := by norm_num
        rw [this, padicValNat.prime_pow]
      have e2 : padicValNat 2 (2 + 1 - 1) = 1 := by simp
      have e3 : padicValNat 2 ((2 - 1) * 2 ^ r) = r := by simp
      omega
    · have hr0 : r = 0 := by omega
      subst hr0
      rw [if_neg (by omega)] at he
      subst he
      norm_num
  · rw [if_neg (by omega)] at he
    subst he
    have hodd : Odd p := hp.odd_of_ne_two h2
    have := padicValNat.pow_sub_pow (p := p) (x := p + 1) (y := 1) hodd (by omega) (by simp)
      (by
        intro h
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h
        exact hp.one_lt.ne' (Nat.dvd_one.1 this)) hN
    simp only [one_pow, Nat.add_sub_cancel] at this
    rw [this]
    have h5 : padicValNat p ((p - 1) * p ^ r) = r := by
      rw [padicValNat.mul (by have := hp.two_le; omega) (pow_ne_zero _ hp.ne_zero)]
      rw [padicValNat.prime_pow]
      have : padicValNat p (p - 1) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro h
        have := Nat.le_of_dvd (by have := hp.two_le; omega) h
        omega
      omega
    rw [h5, padicValNat_self]; omega

end OMA.P408153

open OMA.P408153 in
theorem OMA.solution : type_of% @OMA.S_mo_408153.main := by
  intro p r hp e he
  have hp1 : 2 ≤ p := hp.two_le
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro a ha
    by_cases h2 : p = 2 ∧ 0 < r
    · rw [if_pos h2] at he
      subst he
      obtain ⟨rfl, hr⟩ := h2
      have := two_pow_dvd a (by exact_mod_cast ha) r hr
      simpa using this
    · rw [if_neg h2] at he
      subst he
      exact euler_dvd p r hp a ha
  · intro d hd
    have hv := val_eq p r hp e he
    set N := (p - 1) * p ^ r with hNdef
    have hNpos : N ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)
    set M := (p + 1) ^ N - 1 with hM
    have hM1 : 1 ≤ (p + 1) ^ N := Nat.one_le_pow _ _ (by omega)
    have hMpos : M ≠ 0 := by
      have : 1 < (p + 1) ^ N := Nat.one_lt_pow hNpos (by omega)
      omega
    have hdM : d ∣ (M : ℤ) := by
      have := hd ((p : ℤ) + 1) (by
        intro h
        have : (p : ℤ) ∣ 1 := (dvd_add_right (dvd_refl (p : ℤ))).1 h
        have := Int.eq_one_of_dvd_one (by positivity) this
        omega)
      rw [hM, Nat.cast_sub hM1]
      push_cast
      exact this
    have hdn : d.natAbs ∣ M := by
      have := Int.natAbs_dvd_natAbs.2 hdM
      simpa using this
    -- decompose M
    have hdecomp : p ^ e * (M / p ^ e) = M := Nat.mul_div_cancel' (by rw [← hv]; exact pow_padicValNat_dvd)
    have hnd : ¬ p ∣ M / p ^ e := by
      intro h
      have : p ^ (e + 1) ∣ M := by
        rw [pow_succ]
        obtain ⟨c, hc⟩ := h
        rw [← hdecomp, hc]
        exact ⟨c, by ring⟩
      have := (padicValNat_dvd_iff_le (p := p) hMpos).1 (hv ▸ this)
      omega
    have hcop : Nat.Coprime d.natAbs (M / p ^ e) := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqm
      have hqp : q ≠ p := by
        rintro rfl
        exact hnd hqm
      have hq1 : ¬ (p : ℤ) ∣ (q : ℤ) := by
        intro h
        have := Nat.prime_dvd_prime_iff_eq hp hq |>.1 (by exact_mod_cast h)
        exact hqp this.symm
      have h1 := hd (q : ℤ) hq1
      have h2 : (q : ℤ) ∣ d := Int.natCast_dvd.2 hqd
      have h3 : (q : ℤ) ∣ (q : ℤ) ^ N - 1 := h2.trans h1
      have h4 : (q : ℤ) ∣ (q : ℤ) ^ N := dvd_pow_self _ hNpos
      have h5 : (q : ℤ) ∣ 1 := by
        have := dvd_sub h4 h3
        simpa using this
      have := Int.eq_one_of_dvd_one (by positivity) h5
      exact hq.one_lt.ne' (by exact_mod_cast this)
    have : d.natAbs ∣ p ^ e := by
      apply hcop.dvd_of_dvd_mul_right
      rw [hdecomp]
      exact hdn
    have h6 : d ∣ (p : ℤ) ^ e := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa using this
    exact h6
