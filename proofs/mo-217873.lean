import OMAStatements.S_mo_217873

open OMA.S_mo_217873

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  classical
  intro X _ _ _ Y _ I r hr _ hsep hfin
  let f : X → (I → Y) := fun x i => r i x
  have hf : Continuous f := continuous_pi hr
  have hinj : Function.Injective f := by
    intro x z hxz
    exact hsep x z (fun i => congrFun hxz i)
  have hsurj : Function.Surjective f := by
    intro v
    by_contra h
    let U : I → Set X := fun i => {x | r i x ≠ v i}
    have hopen (i : I) : IsOpen (U i) :=
      (isClosed_eq (hr i) continuous_const).isOpen_compl
    have hcover : (Set.univ : Set X) ⊆ ⋃ i, U i := by
      intro x _
      by_contra hx
      apply h
      refine ⟨x, ?_⟩
      funext i
      by_contra hi
      exact hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
    obtain ⟨x, hx⟩ := hfin s v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
    exact hix (hx i his)
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨{ toEquiv := e, continuous_toFun := hf, continuous_invFun := ?_ }⟩
  rw [continuous_iff_isClosed]
  intro s hs
  have heq : e.symm ⁻¹' s = f '' s := by
    ext v
    constructor
    · intro hv
      exact ⟨e.symm v, hv, e.apply_symm_apply v⟩
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ s
      simpa only [e.symm_apply_apply] using hx
  change IsClosed (e.symm ⁻¹' s)
  rw [heq]
  exact (hs.isCompact.image hf).isClosed
