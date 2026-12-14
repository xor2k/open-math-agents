import OMAStatements.S_mo_424658

theorem OMA.solution : type_of% @OMA.S_mo_424658.main := by
  intro G inst
  have hk : (MulAut.conj (G := G)).ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have hx : g * x * g⁻¹ = x := congrArg (fun f : MulAut G => f x) h
      exact (mul_inv_eq_iff_eq_mul.mp hx).symm
    · intro h
      ext x
      exact mul_inv_eq_iff_eq_mul.mpr (h x).symm
  refine ⟨hk, ?_, ?_⟩
  · suffices ∀ (N : Subgroup G) [N.Normal], (MulAut.conj (G := G)).ker = N →
        ∃ Φ : (G ⧸ N) →* MulAut G, Function.Injective Φ ∧
          Φ.range = (MulAut.conj (G := G)).range from this _ hk
    intro N hN h
    subst N
    refine ⟨QuotientGroup.kerLift MulAut.conj, QuotientGroup.kerLift_injective _, ?_⟩
    ext f
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
  · constructor
    rintro _ ⟨g, rfl⟩ φ
    refine ⟨φ g, ?_⟩
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply]
