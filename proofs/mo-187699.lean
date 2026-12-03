import OMAStatements.S_mo_187699

/-!
For a prime `p`, its only positive divisors are `1` and `p`, and the only pairs `(a, b)` of
natural numbers satisfying `a + p * b = p` are `(p, 0)` and `(0, 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd ↦ hp.eq_one_or_self_of_dvd d hd, fun a b ↦ ?_⟩
  constructor
  · intro h
    have hprod : p * b ≤ p := calc
      p * b ≤ a + p * b := Nat.le_add_left _ _
      _ = p := h
    have hb : b ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_one] using hprod) hp.pos
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · exact Or.inl ⟨by simpa only [Nat.mul_zero, Nat.add_zero] using h, rfl⟩
    · exact Or.inr ⟨Nat.add_eq_right.mp (by simpa only [Nat.mul_one] using h), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
