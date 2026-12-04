import OMAStatements.S_mo_106359

open OMA.S_mo_106359

abbrev mo106359Reduced (p : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ 4 * t.1 ∣ t.2.1 ^ 2 + p ∧ t.2.1 ≤ t.1 ∧
    t.1 ≤ (t.2.1 ^ 2 + p) / (4 * t.1) ∧
    (t.2.2 = 0 ∨ (0 < t.2.1 ∧ t.2.1 ≠ t.1 ∧
      t.1 ≠ (t.2.1 ^ 2 + p) / (4 * t.1)))

def mo106359SmallClassNumber (p : ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6 ×ˢ Finset.range 2).filter (mo106359Reduced p)).card

lemma mo106359_classNumber_eq (p : ℕ) (hp₁ : 5 ≤ p) (hp₂ : p < 100) :
    h p = mo106359SmallClassNumber p := by
  unfold h mo106359SmallClassNumber
  congr 1
  ext ⟨a, b, s⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨ha, hb, hs⟩, ht⟩
    have ha' : 1 ≤ a := ht.1
    have hb' : b ≤ a := ht.2.2.1
    have hc : a ≤ (b ^ 2 + p) / (4 * a) := ht.2.2.2.1
    have hpos : 0 < 4 * a := by omega
    have hmul := (Nat.le_div_iff_mul_le hpos).mp hc
    have hsq := Nat.mul_le_mul hb' hb'
    have hbound : a < 6 := by
      by_contra! hbad
      have hsq' := Nat.mul_le_mul hbad hbad
      nlinarith
    exact ⟨⟨hbound, lt_of_le_of_lt hb' hbound, hs⟩, ht⟩
  · rintro ⟨⟨ha, hb, hs⟩, ht⟩
    exact ⟨⟨by omega, by omega, hs⟩, ht⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_106359.main := by
  refine ⟨fun r => if r = 3 then -3 else -1,
    fun r => if r = 19 then -1 else 1,
    fun r => if r = 7 then 1 else if r = 19 then 3 else 0,
    fun r => if r = 7 then -1 else if r = 11 then 2 else if r = 19 then 1 else 0, ?_⟩
  intro p hp hmod hne hlt
  rw [mo106359_classNumber_eq p (by omega) hlt]
  have hpvals :
      p = 7 ∨ p = 11 ∨ p = 15 ∨ p = 19 ∨ p = 23 ∨ p = 27 ∨
      p = 31 ∨ p = 35 ∨ p = 39 ∨ p = 43 ∨ p = 47 ∨ p = 51 ∨
      p = 55 ∨ p = 59 ∨ p = 63 ∨ p = 67 ∨ p = 71 ∨ p = 75 ∨
      p = 79 ∨ p = 83 ∨ p = 87 ∨ p = 91 ∨ p = 95 ∨ p = 99 := by omega
  rcases hpvals with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (exfalso; exact (by decide : ¬ Nat.Prime _) hp) | decide
