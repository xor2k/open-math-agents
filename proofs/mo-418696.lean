import OMAStatements.S_mo_418696

theorem OMA.solution : type_of% @OMA.S_mo_418696.main := by
  intro R _ _ _ s t hs ht hst
  have hts : star t * s = 0 := by
    have := congrArg star hst
    simpa [star_mul] using this
  have a1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have a2 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have a3 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have a4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  refine ⟨⟨s*t*(star s*star t) + t*s*(star t*star s) + (1 - s*t*(star t*star s) - t*s*(star s*star t)), ?_, ?_, ?_⟩, ?_⟩
  · simp only [star_add, star_sub, star_mul, star_star, star_one, mul_assoc]
    abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, a1, a2, a3, a4,
      mul_one, one_mul, mul_zero]
    abel
  · simp only [add_mul, sub_mul, mul_assoc, a2, a3, hs, one_mul, mul_zero, mul_one]
    abel
  · rintro ⟨q, hq, h⟩
    have h2 := congrArg (fun y => star t * (star s * y)) h
    have hz : star s * (q * (t * s)) = 0 := by
      rw [← mul_assoc, ← hq, mul_assoc, a3, mul_zero]
    simp only [mul_sub, a1, ht, hz, mul_zero, sub_zero] at h2
    exact one_ne_zero h2
