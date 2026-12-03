import OMAStatements.S_mo_91850
import Mathlib

open OMA.S_mo_91850

def mo91850_IsGen (a : ℕ) : Prop :=
  ∀ b : Fin 7, 0 < b.val → ∃ k : Fin 6, a ^ k.val % 7 = b.val

lemma mo91850_pow_mod_ne (m : ℕ) {a k r : ℕ} (hk : a ^ k % 7 = 3) (hkr : k = r)
    (hm : m = a ^ r % 7) (hne : m ≠ 3) : False :=
  hne (Eq.trans hm (Eq.trans (Eq.symm (congrArg (fun n : ℕ => a ^ n % 7) hkr)) hk))

lemma mo91850_isGen_three : mo91850_IsGen 3 := by
  intro b hb
  have hb7 : b.val < 7 := b.isLt
  have hcases : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact ⟨⟨0, by omega⟩, Eq.trans (rfl : (3 : ℕ) ^ 0 % 7 = 1) h.symm⟩
  · exact ⟨⟨2, by omega⟩, Eq.trans (rfl : (3 : ℕ) ^ 2 % 7 = 2) h.symm⟩
  · exact ⟨⟨1, by omega⟩, Eq.trans (rfl : (3 : ℕ) ^ 1 % 7 = 3) h.symm⟩
  · exact ⟨⟨4, by omega⟩, Eq.trans (rfl : (3 : ℕ) ^ 4 % 7 = 4) h.symm⟩
  · exact ⟨⟨5, by omega⟩, Eq.trans (rfl : (3 : ℕ) ^ 5 % 7 = 5) h.symm⟩
  · exact ⟨⟨3, by omega⟩, Eq.trans (rfl : (3 : ℕ) ^ 3 % 7 = 6) h.symm⟩

lemma mo91850_isGen_five : mo91850_IsGen 5 := by
  intro b hb
  have hb7 : b.val < 7 := b.isLt
  have hcases : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact ⟨⟨0, by omega⟩, Eq.trans (rfl : (5 : ℕ) ^ 0 % 7 = 1) h.symm⟩
  · exact ⟨⟨4, by omega⟩, Eq.trans (rfl : (5 : ℕ) ^ 4 % 7 = 2) h.symm⟩
  · exact ⟨⟨5, by omega⟩, Eq.trans (rfl : (5 : ℕ) ^ 5 % 7 = 3) h.symm⟩
  · exact ⟨⟨2, by omega⟩, Eq.trans (rfl : (5 : ℕ) ^ 2 % 7 = 4) h.symm⟩
  · exact ⟨⟨1, by omega⟩, Eq.trans (rfl : (5 : ℕ) ^ 1 % 7 = 5) h.symm⟩
  · exact ⟨⟨3, by omega⟩, Eq.trans (rfl : (5 : ℕ) ^ 3 % 7 = 6) h.symm⟩

lemma mo91850_not_isGen_one : ¬ mo91850_IsGen 1 := by
  intro h
  rcases h ⟨3, by omega⟩ (show (0 : ℕ) < 3 by omega) with ⟨k, hk⟩
  have hk' : 1 ^ k.val % 7 = 3 := hk
  have hk6 : k.val < 6 := k.isLt
  have hkcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
  rcases hkcases with h0 | h1 | h2 | h3 | h4 | h5
  · exact mo91850_pow_mod_ne 1 hk' h0 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h1 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h2 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h3 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h4 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h5 rfl (by omega)

lemma mo91850_not_isGen_two : ¬ mo91850_IsGen 2 := by
  intro h
  rcases h ⟨3, by omega⟩ (show (0 : ℕ) < 3 by omega) with ⟨k, hk⟩
  have hk' : 2 ^ k.val % 7 = 3 := hk
  have hk6 : k.val < 6 := k.isLt
  have hkcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
  rcases hkcases with h0 | h1 | h2 | h3 | h4 | h5
  · exact mo91850_pow_mod_ne 1 hk' h0 rfl (by omega)
  · exact mo91850_pow_mod_ne 2 hk' h1 rfl (by omega)
  · exact mo91850_pow_mod_ne 4 hk' h2 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h3 rfl (by omega)
  · exact mo91850_pow_mod_ne 2 hk' h4 rfl (by omega)
  · exact mo91850_pow_mod_ne 4 hk' h5 rfl (by omega)

lemma mo91850_not_isGen_four : ¬ mo91850_IsGen 4 := by
  intro h
  rcases h ⟨3, by omega⟩ (show (0 : ℕ) < 3 by omega) with ⟨k, hk⟩
  have hk' : 4 ^ k.val % 7 = 3 := hk
  have hk6 : k.val < 6 := k.isLt
  have hkcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
  rcases hkcases with h0 | h1 | h2 | h3 | h4 | h5
  · exact mo91850_pow_mod_ne 1 hk' h0 rfl (by omega)
  · exact mo91850_pow_mod_ne 4 hk' h1 rfl (by omega)
  · exact mo91850_pow_mod_ne 2 hk' h2 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h3 rfl (by omega)
  · exact mo91850_pow_mod_ne 4 hk' h4 rfl (by omega)
  · exact mo91850_pow_mod_ne 2 hk' h5 rfl (by omega)

lemma mo91850_not_isGen_six : ¬ mo91850_IsGen 6 := by
  intro h
  rcases h ⟨3, by omega⟩ (show (0 : ℕ) < 3 by omega) with ⟨k, hk⟩
  have hk' : 6 ^ k.val % 7 = 3 := hk
  have hk6 : k.val < 6 := k.isLt
  have hkcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
  rcases hkcases with h0 | h1 | h2 | h3 | h4 | h5
  · exact mo91850_pow_mod_ne 1 hk' h0 rfl (by omega)
  · exact mo91850_pow_mod_ne 6 hk' h1 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h2 rfl (by omega)
  · exact mo91850_pow_mod_ne 6 hk' h3 rfl (by omega)
  · exact mo91850_pow_mod_ne 1 hk' h4 rfl (by omega)
  · exact mo91850_pow_mod_ne 6 hk' h5 rfl (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_91850.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    change (1 ≤ a ∧ a ≤ 6) ∧ mo91850_IsGen a ↔ a = 3 ∨ a = 5
    constructor
    · rintro ⟨⟨ha1, ha6⟩, hgen⟩
      have hacases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
      rcases hacases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (mo91850_not_isGen_one hgen)
      · exact False.elim (mo91850_not_isGen_two hgen)
      · exact Or.inl rfl
      · exact False.elim (mo91850_not_isGen_four hgen)
      · exact Or.inr rfl
      · exact False.elim (mo91850_not_isGen_six hgen)
    · rintro (rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, mo91850_isGen_three⟩
      · exact ⟨⟨by omega, by omega⟩, mo91850_isGen_five⟩
  · rw [Finset.card_eq_one]
    refine ⟨3, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    change (1 ≤ a ∧ a ≤ 3) ∧ mo91850_IsGen a ↔ a = 3
    constructor
    · rintro ⟨⟨ha1, ha3⟩, hgen⟩
      have hacases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases hacases with rfl | rfl | rfl
      · exact False.elim (mo91850_not_isGen_one hgen)
      · exact False.elim (mo91850_not_isGen_two hgen)
      · rfl
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, mo91850_isGen_three⟩
  · rw [Finset.card_eq_one]
    refine ⟨5, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    change (4 ≤ a ∧ a ≤ 6) ∧ mo91850_IsGen a ↔ a = 5
    constructor
    · rintro ⟨⟨ha4, ha6⟩, hgen⟩
      have hacases : a = 4 ∨ a = 5 ∨ a = 6 := by omega
      rcases hacases with rfl | rfl | rfl
      · exact False.elim (mo91850_not_isGen_four hgen)
      · rfl
      · exact False.elim (mo91850_not_isGen_six hgen)
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, mo91850_isGen_five⟩
