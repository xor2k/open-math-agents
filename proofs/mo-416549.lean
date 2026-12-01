import OMAStatements.S_mo_416549

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_416549.main := by
  intro X _ _ _ _ _
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm OnePoint.infty, ?_⟩
    have hisolated (y : OnePoint ℕ) : IsOpen ({y} : Set (OnePoint ℕ)) ↔ y ≠ OnePoint.infty := by
      induction y using OnePoint.rec with
      | infty =>
        refine ⟨fun h => ?_, fun h => (h rfl).elim⟩
        have hc := ((OnePoint.isOpen_iff_of_mem (mem_singleton _)).mp h).2
        rw [OnePoint.coe_preimage_infty, compl_empty] at hc
        exact (infinite_univ (α := ℕ) hc.finite_of_discrete).elim
      | coe n =>
        refine ⟨fun _ => OnePoint.coe_ne_infty n, fun _ => ?_⟩
        exact (OnePoint.isOpen_iff_of_notMem (OnePoint.infty_ne_coe n)).2 (isOpen_discrete _)
    intro x
    rw [← e.isOpen_image, image_singleton, hisolated]
    exact not_congr e.toEquiv.eq_symm_apply.symm
  · rintro ⟨p, hp⟩
    have : Infinite ↥(({p} : Set X)ᶜ) := (finite_singleton p).infinite_compl.to_subtype
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(({p} : Set X)ᶜ)) := inferInstance
    let f : ℕ → X := Subtype.val ∘ e
    have hrange : range f = ({p} : Set X)ᶜ := by
      rw [show f = Subtype.val ∘ e from rfl, EquivLike.range_comp, Subtype.range_val]
    have hopen : IsOpenMap f := by
      intro U _
      apply isOpen_iff_forall_mem_open.mpr
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨{f n}, singleton_subset_iff.mpr ⟨n, hn, rfl⟩, (hp _).mpr (e n).property,
        mem_singleton _⟩
    have hemb : IsOpenEmbedding f :=
      .of_continuous_injective_isOpenMap continuous_of_discreteTopology
        (Subtype.val_injective.comp e.injective) hopen
    exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p f hemb.isEmbedding hrange).symm⟩
