import OMAStatements.S_mo_402282
import Mathlib

namespace OMA.S_mo_402282_pf

lemma pow_eq_one_aux (n : ℕ) (hn : 0 < n) (he : Even n) (y : ℚ) (h : y ^ n = 1) : y = 1 ∨ y = -1 := by
  have h1 : |y| ^ n = 1 := by rw [← he.pow_abs, ] at h; exact h
  have : |y| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg y) hn.ne').1 h1
  exact abs_eq (by norm_num) |>.1 this

lemma zero_of (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) (x y : ℚ) (h : x ^ n + y ^ n = 1) :
    x = 0 ∨ y = 0 := by
  obtain ⟨k, rfl⟩ := h4
  by_contra hne
  push Not at hne
  obtain ⟨hx, hy⟩ := hne
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hxn : x.num ≠ 0 := Rat.num_ne_zero.2 hx
  have hyn : y.num ≠ 0 := Rat.num_ne_zero.2 hy
  have hx' : x = (x.num : ℚ) / x.den := (Rat.num_div_den x).symm
  have hy' : y = (y.num : ℚ) / y.den := (Rat.num_div_den y).symm
  have key : ((x.num * y.den : ℤ) ^ (4 * k) + (y.num * x.den : ℤ) ^ (4 * k) : ℤ) = ((x.den * y.den : ℤ) ^ (4 * k)) := by
    have : ((x.num * y.den : ℤ) ^ (4 * k) + (y.num * x.den : ℤ) ^ (4 * k) : ℚ) = ((x.den * y.den : ℤ) ^ (4 * k)) := by
      rw [hx', hy', div_pow, div_pow] at h
      push_cast
      rw [mul_pow, mul_pow, mul_pow]
      field_simp at h
      linear_combination h
    exact_mod_cast this
  have h2 : ((x.num * y.den : ℤ) ^ k) ^ 4 + ((y.num * x.den : ℤ) ^ k) ^ 4 = ((x.den * y.den : ℤ) ^ k) ^ 4 := by
    simpa [← pow_mul, mul_comm k 4] using key
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  have ha : (x.num * y.den : ℤ) ^ k ≠ 0 := pow_ne_zero _ (mul_ne_zero hxn (by exact_mod_cast y.den_nz))
  have hb : (y.num * x.den : ℤ) ^ k ≠ 0 := pow_ne_zero _ (mul_ne_zero hyn (by exact_mod_cast x.den_nz))
  have hc : (x.den * y.den : ℤ) ^ k ≠ 0 := pow_ne_zero _ (mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz))
  have F : FermatLastTheoremWith ℤ 4 := ((fermatLastTheoremWith_nat_int_rat_tfae 4).out 0 1).1 fermatLastTheoremFour
  exact F _ _ _ ha hb hc h2

end OMA.S_mo_402282_pf

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  intro n hn h4 x y
  have he : Even n := by obtain ⟨k, rfl⟩ := h4; exact ⟨2 * k, by ring⟩
  constructor
  · intro h
    rcases OMA.S_mo_402282_pf.zero_of n hn h4 x y h with rfl | rfl
    · simp [hn.ne'] at h
      rcases OMA.S_mo_402282_pf.pow_eq_one_aux n hn he y h with rfl | rfl <;> simp
    · simp [hn.ne'] at h
      rcases OMA.S_mo_402282_pf.pow_eq_one_aux n hn he x h with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> simp [hn.ne', he.neg_pow]
