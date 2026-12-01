import OMAStatements.S_mo_146421

open OMA.S_mo_146421 MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ _ Ω _ P _ C Z hC _ hstart hstep hlimit g hg hbound
  have hIter (n : ℕ) (f : S → ENNReal) :
      (∫⁻ ω, f (C n ω) ∂P) = ((step μ)^[n] f) (1, 1) := by
    induction n generalizing f with
    | zero =>
      simpa only [Function.iterate_zero, id_eq, lintegral_const, measure_univ, mul_one] using
        (lintegral_congr_ae (hstart.mono fun ω hω => congrArg f hω))
    | succ n ih =>
      rw [hstep, ih, Function.iterate_succ_apply]
  simp_rw [← hIter]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
  · intro n
    exact (measurable_of_countable (g ∘ frac)).comp (hC n)
  · intro n
    exact Eventually.of_forall fun ω => hbound (frac (C n ω))
  · simp
  · exact hlimit.mono fun ω hω => (hg.tendsto (Z ω)).comp hω
