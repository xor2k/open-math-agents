import OMAStatements.S_mo_385437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385437.main := by
  intro X I K _ s a h k hk ha hne hinj x y
  constructor
  · rintro ⟨c, hc, -, H⟩
    by_cases hx : s x = 0
    · right
      refine ⟨hx, ?_⟩
      obtain ⟨i, hi⟩ := hne y
      have h1 := H i
      rw [hx, zero_pow hk.ne', zero_mul] at h1
      by_contra hy
      exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero k hy) hi) h1.symm
    · left
      have hxk : s x ^ k ≠ 0 := pow_ne_zero k hx
      have hy : s y ≠ 0 := by
        intro hy
        obtain ⟨i, hi⟩ := hne x
        have h1 := H i
        rw [hy, zero_pow hk.ne', zero_mul, mul_zero] at h1
        exact mul_ne_zero hxk hi h1
      refine hinj x y (c * s y ^ k / s x ^ k)
        (div_ne_zero (mul_ne_zero hc (pow_ne_zero k hy)) hxk) ?_
      intro i
      have h1 := H i
      field_simp
      linear_combination h1
  · rintro (rfl | ⟨hx, hy⟩)
    · exact ⟨1, one_ne_zero, by simp, by simp⟩
    · refine ⟨a x / a y, div_ne_zero (ha x hx) (ha y hy), ?_, ?_⟩
      · rw [div_mul_cancel₀ _ (ha y hy)]
      · intro i
        simp [hx, hy, hk.ne']
