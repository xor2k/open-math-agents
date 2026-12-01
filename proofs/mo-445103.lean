import OMAStatements.S_mo_445103

open Filter Topology

-- adapted from `nonorm` in mo-105906.lean
theorem OMA.solution : type_of% @OMA.S_mo_445103.main := by
  intro X _ P _ _ r g hg e
  have hlim : Tendsto g cofinite (𝓝 e) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro s
    change Tendsto (fun x => (g x).val s) cofinite (𝓝 (1 : P s))
    exact tendsto_const_nhds.congr' (s.eventually_cofinite_notMem.mono fun x hx =>
      (hg x s hx).symm)
  refine ⟨hlim, ?_⟩
  intro H _ _ _ h hh
  rintro ⟨φ, hφ, hφe, hφg⟩
  have hone : Tendsto (φ ∘ g) cofinite (𝓝 (1 : H)) :=
    hφe ▸ (hφ.tendsto e).comp hlim
  have hhlim : Tendsto (φ ∘ g) cofinite (𝓝 h) :=
    tendsto_const_nhds.congr fun x => (hφg x).symm
  exact hh (tendsto_nhds_unique hhlim hone)
