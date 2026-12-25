import OMAStatements.S_mo_483046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483046.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨⟨x, y, z⟩, h⟩
    change x * y = 1 + t * z at h
    change y ≠ 0 ∨ x ≠ 0 ∨ -t ≠ 0
    by_cases hy : y = 0
    · by_cases ht : t = 0
      · subst hy ht
        simp at h
      · exact Or.inr (Or.inr (neg_ne_zero.mpr ht))
    · exact Or.inl hy
  · intro t ht
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y, z⟩, h⟩ ⟨⟨x', y', z'⟩, h'⟩ e
      change x * y = 1 + t * z at h
      change x' * y' = 1 + t * z' at h'
      have e1 : x = x' := congrArg Prod.fst e
      have e2 : y = y' := congrArg Prod.snd e
      subst e1 e2
      have hz : z = z' := mul_left_cancel₀ ht (add_left_cancel (h.symm.trans h'))
      subst hz
      rfl
    · rintro ⟨x, y⟩
      refine ⟨⟨(x, y, (x * y - 1) / t), ?_⟩, rfl⟩
      change x * y = 1 + t * ((x * y - 1) / t)
      rw [mul_div_cancel₀ _ ht]
      ring
  · have key : ∀ p : OMA.S_mo_483046.Fiber K 0, p.val.1 * p.val.2.1 = 1 := by
      rintro ⟨⟨x, y, z⟩, h⟩
      change x * y = 1 + 0 * z at h
      simpa using h
    refine ⟨⟨fun p => (⟨p.val.1, left_ne_zero_of_mul_eq_one (key p)⟩, p.val.2.2),
      fun q => ⟨(q.1.val, q.1.val⁻¹, q.2), ?_⟩, ?_, ?_⟩⟩
    · change q.1.val * q.1.val⁻¹ = 1 + 0 * q.2
      rw [mul_inv_cancel₀ q.1.property]
      ring
    · intro p
      exact Subtype.ext (Prod.ext rfl (Prod.ext (eq_inv_of_mul_eq_one_right (key p)).symm rfl))
    · intro q
      rfl
