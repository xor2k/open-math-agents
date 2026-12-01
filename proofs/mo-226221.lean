import OMAStatements.S_mo_226221

theorem OMA.solution : type_of% @OMA.S_mo_226221.main := by
  intro R _ _ _ torsion σ I hI hstable
  let g := Submodule.IsPrincipal.generator I
  have hg : Ideal.span ({g} : Set R) = I := Ideal.span_singleton_generator I
  have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
  have hg_ne : g ≠ 0 := fun h => hI (hg.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hassoc : Associated g (σ g) := Ideal.span_singleton_eq_span_singleton.mp <| calc
    Ideal.span ({g} : Set R) = I := hg
    _ = I.map σ.toRingHom := hstable.symm
    _ = Ideal.span ({σ g} : Set R) := by
      rw [← hg, Ideal.map_span, Set.image_singleton]
      rfl
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨n, hn, hun⟩ := torsion u
  have hun' : (u : R) ^ n = 1 := by
    simpa using congrArg (fun v : Rˣ => (v : R)) hun
  refine ⟨g ^ n, I.pow_mem_of_mem hg_mem n hn, pow_ne_zero n hg_ne, ?_⟩
  rw [map_pow, ← hu, mul_pow, hun', mul_one]
