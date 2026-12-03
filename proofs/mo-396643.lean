import OMAStatements.S_mo_396643
import Mathlib

namespace OMA.S_mo_396643

lemma gcd_facts (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ g a' b' : ℕ, 0 < g ∧ 0 < a' ∧ 0 < b' ∧ g = Nat.gcd a b ∧ a = g * a' ∧ b = g * b' := by
  obtain ⟨a', h1⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', h2⟩ := Nat.gcd_dvd_right a b
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  refine ⟨_, a', b', hg, ?_, ?_, rfl, h1, h2⟩
  · rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h] at h1; omega
    · exact h
  · rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h] at h2; omega
    · exact h

lemma k1_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : k1 a b ≤ 1 := by
  have h1 : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have h2 : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  unfold k1
  have : (0:ℝ) < (a:ℝ) + b := by positivity
  rw [div_le_one this]
  exact_mod_cast (by omega : 2 * Nat.gcd a b ≤ a + b)

lemma k1_aa (a : ℕ) (ha : 0 < a) : k1 a a = 1 := by
  unfold k1
  rw [Nat.gcd_self]
  have : (0:ℝ) < a := by exact_mod_cast ha
  field_simp
  ring

lemma k2_aa (a : ℕ) (ha : 0 < a) : k2 a a = 1 := by
  unfold k2
  rw [Nat.gcd_self]
  have : (0:ℝ) < a := by exact_mod_cast ha
  field_simp

lemma k2_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : k2 a b ≤ 1 := by
  obtain ⟨g, a', b', hg, ha', hb', hgd, h1, h2⟩ := gcd_facts a b ha hb
  unfold k2
  rw [← hgd]
  have : (0:ℝ) < (a:ℝ) * b := by positivity
  rw [div_le_one this]
  have : (a:ℝ) = g * a' := by exact_mod_cast h1
  have : (b:ℝ) = g * b' := by exact_mod_cast h2
  have ha1 : (1:ℝ) ≤ a' := by exact_mod_cast ha'
  have hb1 : (1:ℝ) ≤ b' := by exact_mod_cast hb'
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg
  have hab : (1:ℝ) ≤ a' * b' := by nlinarith
  have : (g:ℝ) * g ≤ g * g * (a' * b') := by nlinarith [mul_pos hg0 hg0]
  nlinarith

lemma k1_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : k1 a b = k1 a a ↔ a = b := by
  rw [k1_aa a ha]
  constructor
  · intro h
    unfold k1 at h
    have : (0:ℝ) < (a:ℝ) + b := by positivity
    rw [div_eq_one_iff_eq this.ne'] at h
    have h' : 2 * Nat.gcd a b = a + b := by exact_mod_cast h
    have h1 : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
    have h2 : Nat.gcd a b ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    omega
  · rintro rfl; exact k1_aa a ha

lemma k2_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : k2 a b = k2 a a ↔ a = b := by
  rw [k2_aa a ha]
  constructor
  · intro h
    obtain ⟨g, a', b', hg, ha', hb', hgd, h1, h2⟩ := gcd_facts a b ha hb
    unfold k2 at h
    have : (0:ℝ) < (a:ℝ) * b := by positivity
    rw [div_eq_one_iff_eq this.ne'] at h
    have h' : Nat.gcd a b ^ 2 = a * b := by exact_mod_cast h
    rw [← hgd] at h'
    rw [h1, h2] at h'
    have : a' * b' = 1 := by
      have : g * g * (a' * b') = g * g * 1 := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    have ha1 : a' = 1 := Nat.eq_one_of_mul_eq_one_right this
    have hb1 : b' = 1 := Nat.eq_one_of_mul_eq_one_left this
    rw [h1, h2, ha1, hb1]
  · rintro rfl; exact k2_aa a ha

end OMA.S_mo_396643

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := by
  open OMA.S_mo_396643 in
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b ha hb; unfold k1; positivity
  · intro a b ha hb; unfold k1; rw [Nat.gcd_comm, add_comm]
  · intro a b ha hb; rw [k1_aa a ha]; exact k1_le a b ha hb
  · exact k1_eq
  · exact k1_aa
  · intro a b c ha hb hc
    unfold k1
    rw [Nat.gcd_mul_right]
    have : (0:ℝ) < c := by exact_mod_cast hc
    have : (0:ℝ) < (a:ℝ) + b := by positivity
    push_cast
    field_simp
  · intro a b ha hb; unfold k2; positivity
  · intro a b ha hb; unfold k2; rw [Nat.gcd_comm, mul_comm]
  · intro a b ha hb; rw [k2_aa a ha]; exact k2_le a b ha hb
  · exact k2_eq
  · exact k2_aa
  · intro a b c ha hb hc
    unfold k2
    rw [Nat.gcd_mul_right]
    have : (0:ℝ) < c := by exact_mod_cast hc
    have : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
    have : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
    push_cast
    field_simp
