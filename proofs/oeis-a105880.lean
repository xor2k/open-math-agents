import OMAStatements.S_oeis_a105880
import Mathlib

namespace OMA.A105880Aux

lemma neg_two_ne {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) : (-2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) = 0 := by simpa using h
    exact_mod_cast this
  have h3 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have := Nat.le_of_dvd (by norm_num) h3
  omega

lemma neg_eight_eq {p : ℕ} : (-8 : ZMod p) = (-2) ^ 3 := by ring

end OMA.A105880Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main := by
  intro p hp
  unfold OMA.S_oeis_a105880.primitive
  rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hp) (by decide)
    · exact Or.inr (Or.inr h)) with h | h | h5
  · subst h
    simp [orderOf_eq_one_iff]
    decide
  · subst h
    have e1 : (-8 : ZMod 3) = 1 := by decide
    have e2 : (-2 : ZMod 3) = 1 := by decide
    simp [e1, e2]
  have := Fact.mk hp
  have hne := OMA.A105880Aux.neg_two_ne h5
  rw [OMA.A105880Aux.neg_eight_eq, orderOf_pow' _ (by norm_num : (3:ℕ) ≠ 0)]
  set o := orderOf (-2 : ZMod p) with ho
  have hdvd : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hopos : 0 < o := Nat.pos_of_ne_zero (by rintro h0; rw [h0, zero_dvd_iff] at hdvd; omega)
  have hg : o.gcd 3 = 1 ∨ o.gcd 3 = 3 := by
    have : o.gcd 3 ∣ 3 := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp this with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hp1 : 0 < p - 1 := by omega
  have hole : o ≤ p - 1 := Nat.le_of_dvd hp1 hdvd
  have key : o / o.gcd 3 = p - 1 ↔ o = p - 1 ∧ p % 3 ≠ 1 := by
    constructor
    · intro h
      rcases hg with hg | hg
      · rw [hg, Nat.div_one] at h
        refine ⟨h, ?_⟩
        intro h3
        have : 3 ∣ o := by rw [h]; omega
        have := Nat.gcd_eq_right this
        omega
      · rw [hg] at h
        have := Nat.div_le_self o 3
        have : o / 3 < o := Nat.div_lt_self hopos (by norm_num)
        omega
    · rintro ⟨h, h3⟩
      rcases hg with hg | hg
      · rw [hg, Nat.div_one, h]
      · exfalso
        have : 3 ∣ o := hg ▸ Nat.gcd_dvd_left o 3
        rw [h] at this
        have : p % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases (Nat.dvd_prime hp).mp this with h' | h' <;> omega
        omega
  refine ⟨key, ?_⟩
  intro h
  obtain ⟨h1, h3⟩ := key.mp h
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; exact hne hy
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h' | h' <;> omega
    have : (-2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hy, ← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega,
        ZMod.pow_card_sub_one_eq_one hy0]
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one this)
    omega
  rw [ZMod.exists_sq_eq_neg_two_iff (by omega)] at hnsq
  have : p % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp this with h' | h' <;> omega
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h' | h' <;> omega
  clear key h hole hdvd hg h1 hopos ho
  have e8 : p % 8 = p % 24 % 8 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have e3 : p % 3 = p % 24 % 3 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have e2 : p % 2 = p % 24 % 2 := (Nat.mod_mod_of_dvd p (by norm_num)).symm
  have hlt : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  generalize p % 24 = r at *
  interval_cases r <;> simp_all
