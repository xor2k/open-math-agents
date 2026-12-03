import OMAStatements.S_mo_403921
import Mathlib

namespace OMA.S_mo_403921

lemma unit_iff (p : ℕ) [Fact p.Prime] (m : ℤ) : IsUnit (m : ℤ_[p]) ↔ ¬ (p : ℤ) ∣ m := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_int_lt_one_iff_dvd]
  have := PadicInt.norm_le_one (m : ℤ_[p])
  constructor
  · intro h; rw [h]; simp
  · intro h; exact le_antisymm this (not_lt.mp h)

lemma small (p : ℕ) (hp : p.Prime) (hp7 : p < 7) (u : ℤ) (h1 : ¬ (p : ℤ) ∣ u)
    (h2 : ¬ (p : ℤ) ∣ u ^ 4 - 1) : False := by
  have h1' := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).not.mpr h1
  have h2' := (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 4 - 1) p).not.mpr h2
  push_cast at h2'
  revert h1' h2'
  generalize (u : ZMod p) = x
  clear h1 h2
  revert x
  interval_cases p <;> try (exfalso; norm_num at hp; done)
  all_goals decide

end OMA.S_mo_403921

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  intro p _
  constructor
  · rintro ⟨u, h1, h2⟩
    by_contra hlt
    have h2' : IsUnit (((u ^ 4 - 1 : ℤ)) : ℤ_[p]) := by push_cast; exact h2
    rw [OMA.S_mo_403921.unit_iff] at h1 h2'
    exact OMA.S_mo_403921.small p Fact.out (by omega) u h1 h2'
  · intro hp
    refine ⟨2, ?_, ?_⟩
    · rw [OMA.S_mo_403921.unit_iff]
      intro h
      have : p ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · have : IsUnit (((2 ^ 4 - 1 : ℤ)) : ℤ_[p]) := by
        rw [OMA.S_mo_403921.unit_iff]
        intro h
        have h15 : (p : ℤ) ∣ 15 := by norm_num at h; exact h
        have h' : p ∣ 15 := by exact_mod_cast h15
        have hp' : p.Prime := Fact.out
        have : p ∣ 3 * 5 := by simpa using h'
        rcases (Nat.Prime.dvd_mul hp').mp this with h3 | h5
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h5; omega
      have e : (((2 ^ 4 - 1 : ℤ)) : ℤ_[p]) = (2 : ℤ_[p]) ^ 4 - 1 := by push_cast; ring
      rw [e] at this
      simpa using this
