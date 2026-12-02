import OMAStatements.S_mo_92751

/-- Equal-dimensional subspaces lie in the same orbit under ambient linear automorphisms,
adapted from `exists_map_of_ne_zero` in mo-275874.lean. -/
private theorem exists_map_eq_of_finrank_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {P Q : Submodule K V}
    (h : Module.finrank K P = Module.finrank K Q) :
    ∃ g : V ≃ₗ[K] V, P.map g.toLinearMap = Q := by
  let e := LinearEquiv.ofFinrankEq P Q h
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [LinearEquiv.coe_coe, ← hg ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, x.property, (hg x).symm.trans (congrArg Subtype.val hx)⟩

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  intro K _ _ n k P hP
  let G := (Fin n → K) ≃ₗ[K] (Fin n → K)
  have hOrbit (Q : Submodule K (Fin n → K)) :
      Module.finrank K Q = k ↔ Q ∈ MulAction.orbit G P := by
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro hQ
      exact exists_map_eq_of_finrank_eq (hP.trans hQ.symm)
    · rintro ⟨g, rfl⟩
      exact (LinearEquiv.finrank_map_eq g P).trans hP
  exact ⟨(Equiv.subtypeEquivRight hOrbit).trans (MulAction.orbitEquivQuotientStabilizer G P)⟩
