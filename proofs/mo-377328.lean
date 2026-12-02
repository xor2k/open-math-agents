import OMAStatements.S_mo_377328

open OMA.S_mo_377328

/-- The principal circle bundle over the empty space has zero singular chain groups. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377328.main) := by
  intro h
  let : AddAction CircleGroup PEmpty :=
    { vadd := fun _ x => x
      zero_vadd := fun _ => rfl
      add_vadd := fun _ _ _ => rfl }
  let π := ContinuousMap.id PEmpty
  have hπ : IsPrincipalCircleBundle π :=
    ⟨continuous_snd, fun _ _ => rfl, fun x => x.elim⟩
  obtain ⟨e, c, _, heval⟩ := h PEmpty PEmpty π hπ
  have hc : c = 0 := by
    apply Finsupp.ext
    intro σ
    exact (σ (stdSimplex.vertex 0)).elim
  rw [hc, map_zero] at heval
  exact zero_ne_one heval
