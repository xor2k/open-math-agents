import OMAStatements.S_mo_127912

open OMA.S_mo_127912

theorem OMA.solution : type_of% @OMA.S_mo_127912.main := by
  constructor
  · intro τ a b hτ hquad N hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro z ⟨u, v, rfl⟩
      refine ⟨u, v * (N : ℤ), ?_⟩
      push_cast
      ring
    · rintro z ⟨u, v, rfl⟩
      refine ⟨v, u, 0, ?_⟩
      norm_num <;> ring
    · intro k
      constructor
      · rintro ⟨u, v, huv⟩
        have him := congrArg Complex.im huv
        simp [Complex.mul_im] at him
        have hk : (k : ℝ) = (v : ℝ) * (N : ℝ) :=
          him.resolve_right (ne_of_gt hτ)
        refine ⟨v, ?_⟩
        rw [mul_comm]
        exact_mod_cast hk
      · rintro ⟨v, rfl⟩
        refine ⟨0, v, ?_⟩
        push_cast
        ring
    · intro c
      constructor
      · intro hc
        have hone : lat τ N 1 := ⟨1, 0, by simp⟩
        simpa using hc 1 hone
      · rintro ⟨u, v, rfl⟩ z ⟨x, y, rfl⟩
        refine ⟨u * x + v * y * (N : ℤ)^2 * a,
          v * x + u * y + v * y * (N : ℤ) * b, ?_⟩
        push_cast
        linear_combination ((v : ℂ) * (y : ℂ) * (N : ℂ)^2) * hquad
  · intro R _ ω a b p N hp hpN hω hroot
    rintro ⟨I, ⟨e⟩⟩
    let f : R →+* ZMod p :=
      (ZMod.castHom hpN (ZMod p)).comp (e.toRingHom.comp (Ideal.Quotient.mk I))
    apply hroot (f ω)
    simpa using congrArg f hω
