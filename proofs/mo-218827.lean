import OMAStatements.S_mo_218827

private lemma sum_mod_two (steps : List (ℤ × ℤ))
    (h : ∀ v ∈ steps, v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)) :
    (steps.map (fun v => v.1 + v.2)).sum % 2 = (steps.length : ℤ) % 2 := by
  induction steps with
  | nil => simp
  | cons v vs ih =>
    have hv : v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1) := h v (by simp)
    have hvs : ∀ w ∈ vs, w = (1, 0) ∨ w = (-1, 0) ∨ w = (0, 1) ∨ w = (0, -1) :=
      fun w hw => h w (by simp [hw])
    have ih' := ih hvs
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hv with rfl | rfl | rfl | rfl <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hsteps hsum
  have hmod := sum_mod_two steps hsteps
  rw [hsum] at hmod
  omega
