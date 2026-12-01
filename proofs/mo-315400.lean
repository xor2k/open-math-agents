import OMAStatements.S_mo_315400

theorem OMA.solution : type_of% @OMA.S_mo_315400.main := by
  intro L T _ _ v s hvs z
  refine ⟨z.comp v, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [MonoidHom.comp_apply, ht, map_one]
  · intro x
    rw [MonoidHom.comp_apply, hvs x]
  · rintro μ ⟨hker, hsection⟩
    apply MonoidHom.ext
    intro t
    have ht : v (t * (s (v t))⁻¹) = 1 := by
      simp [hvs]
    change μ t = z (v t)
    calc
      μ t = μ ((t * (s (v t))⁻¹) * s (v t)) := by simp [mul_assoc]
      _ = μ (t * (s (v t))⁻¹) * μ (s (v t)) := map_mul μ _ _
      _ = z (v t) := by rw [hker _ ht, hsection, one_mul]
