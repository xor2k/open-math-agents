import OMAStatements.S_mo_47417

open OMA.S_mo_47417

theorem OMA.solution : type_of% @OMA.S_mo_47417.main := by
  refine ⟨fun t z => (z.1 + t * z.2, z.2), fun _ z => z,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · rintro ⟨x, s⟩
    simp
  · rintro t u ⟨x, s⟩
    apply Prod.ext
    · change x + (t + u) * s = x + u * s + t * s
      ring
    · rfl
  · intro z
    rfl
  · intro t u z
    rfl
  · intro t x s
    exact ⟨rfl, rfl⟩
  · refine ⟨fun _ => 0, contDiff_const, ?_⟩
    intro t x
    simp
  · intro δ hδ
    have hs : 0 < δ / 2 := by linarith
    refine ⟨δ / 2, ?_, ne_of_gt hs, ?_⟩
    · rw [abs_of_pos hs]
      linarith
    · rintro ⟨Ψ, hΨ⟩
      have h := congrArg Prod.fst (hΨ 1 0)
      change (0 : ℝ) + 1 * (δ / 2) = 0 at h
      linarith
