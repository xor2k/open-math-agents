import OMAStatements.S_mo_98323

open OMA.S_mo_98323
open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_98323.main := by
  intro n hn M _ _ Z hZ
  constructor
  · intro hc
    by_contra h
    rw [not_isEmpty_iff] at h
    have h1 : IsClopen (Set.range Z) :=
      ⟨(isCompact_range hZ.continuous).isClosed, hZ.isOpenMap.isOpen_range⟩
    have h2 := h1.eq_univ (Set.range_nonempty Z)
    have h3 : IsCompact (Set.univ : Set (Fin n → ℂ)) := h2 ▸ isCompact_range hZ.continuous
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact NoncompactSpace.noncompact_univ (X := Fin n → ℂ) h3
  · intro d X _ _ _ _ _ f hf hd x y
    have hconst : ∀ a b : X, Z (f a) = Z (f b) := fun a b => hd.apply_eq_of_compactSpace a b
    have hcl : IsClopen {a : X | f a = f x} := by
      refine ⟨isClosed_eq hf continuous_const, ?_⟩
      rw [isOpen_iff_mem_nhds]
      intro a ha
      obtain ⟨e, he, hZe⟩ := hZ (f a)
      have hmem : f ⁻¹' e.source ∈ nhds a := (e.open_source.preimage hf).mem_nhds he
      refine Filter.mem_of_superset hmem (fun b hb => ?_)
      have : e (f b) = e (f a) := by
        rw [← hZe]; exact hconst b a
      exact (e.injOn hb he this).trans ha
    have := hcl.eq_univ ⟨x, rfl⟩
    have hy : y ∈ {a : X | f a = f x} := this ▸ Set.mem_univ y
    exact hy.symm
