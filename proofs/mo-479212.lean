import OMAStatements.S_mo_479212

open OMA.S_mo_479212

theorem OMA.solution : type_of% @OMA.S_mo_479212.main := by
  intro d f _ _
  constructor
  · rintro ⟨v, K, F, hLip, hzero, hone, hDeriv⟩
    refine ⟨F, K, hzero, hone, ?_, fun x => (hDeriv 0 x).differentiableAt, ?_⟩
    · intro s t x
      -- The two trajectories solve the same ODE with initial value `F t x`.
      have hEq : (fun r => F (r + t) x) = (fun r => F r (F t x)) := by
        refine ODE_solution_unique_univ
          (v := fun _ => v) (s := fun _ => Set.univ) (t₀ := 0)
          (fun _ => hLip.lipschitzOnWith) ?_ ?_ ?_
        · intro r
          exact ⟨(hDeriv (r + t) x).comp_add_const r t, Set.mem_univ _⟩
        · intro r
          exact ⟨hDeriv r (F t x), Set.mem_univ _⟩
        · simp [hzero]
      exact congrFun hEq s
    · have hGenerator : (fun x => deriv (fun t => F t x) 0) = v := by
        funext x
        simpa only [hzero, id_eq] using (hDeriv 0 x).deriv
      simpa only [hGenerator] using hLip
  · rintro ⟨F, K, hzero, hone, hAdd, hDiff, hLip⟩
    refine ⟨fun x => deriv (fun s => F s x) 0, K, F, hLip, hzero, hone, ?_⟩
    intro t x
    -- The group law expresses the trajectory near `t` by one based at zero.
    have hAt : HasDerivAt (fun s => F s (F t x)) (deriv (fun s => F s (F t x)) 0)
        (t - t) := by
      simpa only [sub_self] using (hDiff (F t x)).hasDerivAt
    have hShift : (fun s => F (s - t) (F t x)) = (fun s => F s x) := by
      funext s
      rw [← hAdd, sub_add_cancel]
    simpa only [hShift] using hAt.comp_sub_const t t
