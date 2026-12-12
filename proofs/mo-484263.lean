import OMAStatements.S_mo_484263

theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine QuotientGroup.induction_on y fun g => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  · intro H _ φ h
    have hker : (powMonoidHom n : G →* G).range ≤ φ.ker := by
      rintro _ ⟨g, rfl⟩
      change φ (g ^ n) = 1
      rw [map_pow, h]
    refine ⟨QuotientGroup.lift _ φ hker, fun _ => rfl, ?_⟩
    intro ψ hψ
    exact MonoidHom.ext fun y => QuotientGroup.induction_on y fun g => hψ g
  · intro K _ N
    let π := QuotientGroup.mk' (powMonoidHom n : K →* K).range
    have hker : (powMonoidHom n : G →* G).range ≤ (π.comp N).ker := by
      rintro _ ⟨g, rfl⟩
      change (N (g ^ n) : K ⧸ (powMonoidHom n : K →* K).range) = 1
      rw [map_pow, QuotientGroup.eq_one_iff]
      exact ⟨N g, rfl⟩
    exact ⟨QuotientGroup.lift _ (π.comp N) hker, fun _ => rfl⟩
