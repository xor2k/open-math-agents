import OMAStatements.S_mo_504626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  obtain ⟨η, hη, hiff⟩ :=
    h 1 le_rfl (fun v => v 0) {0} 0 (continuous_apply 0)
      isClosed_singleton (Set.mem_singleton 0) rfl 1 zero_lt_one
  let r : ℝ := min η 1 / 2
  have hm : 0 < min η (1 : ℝ) := lt_min hη zero_lt_one
  have hr : 0 < r := div_pos hm zero_lt_two
  have hlt : r < min η 1 := half_lt_self hm
  let ε : ℂ := (r : ℂ)
  have hn : ‖ε‖ = r := by
    exact (Complex.norm_real r).trans (Real.norm_of_nonneg hr.le)
  have hp : 0 < ‖ε‖ := hn.symm ▸ hr
  have hb : ‖ε‖ < 1 := hn.symm ▸ hlt.trans_le (min_le_right η 1)
  have he : ‖ε‖ < η := hn.symm ▸ hlt.trans_le (min_le_left η 1)
  have hw : (Metric.ball (0 : Fin 1 → ℂ) 1 ∩
      (fun v : Fin 1 → ℂ => v 0) ⁻¹' {ε}).Nonempty := by
    refine ⟨fun _ => ε, ?_, Set.mem_singleton ε⟩
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (pi_norm_const_le ε) hb
  obtain ⟨v, hv, hf⟩ := (hiff ε hp he).mp hw
  have hv0 : v = 0 := Set.mem_singleton_iff.mp hv.2
  have hvε : v 0 = ε := Set.mem_singleton_iff.mp hf
  have hz : ε = 0 := hvε.symm.trans (congrFun hv0 0)
  simp [hz] at hp
