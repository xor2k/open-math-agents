import OMAStatements.S_mo_234567

open CategoryTheory OMA.S_mo_234567

theorem OMA.solution : type_of% @OMA.S_mo_234567.main := by
  intro X _ k D hD _
  refine ⟨{
    sieves := fun A => {S | Covers A S}
    top_mem' := ?_
    pullback_stable' := ?_
    transitive' := ?_ }, fun A S => Iff.rfl⟩
  · intro A x hx
    exact ⟨A, 𝟙 A, rfl, hx, trivial⟩
  · intro A C S f hS x hx
    have hCA : C.stage ≤ A.stage ∧ C.carrier ⊆ A.carrier := leOfHom f
    obtain ⟨B, g, hBA, hxB, hg⟩ := hS x (hCA.2 hx)
    obtain ⟨U, hU, hB⟩ := B.relOpen
    obtain ⟨V, hV, hC⟩ := C.relOpen
    let E : Patch D :=
      ⟨C.stage, C.carrier ∩ U, ⟨V ∩ U, hV.inter hU, by rw [hC, Set.inter_assoc]⟩⟩
    have e : E ⟶ C := homOfLE ⟨le_rfl, Set.inter_subset_left⟩
    have hEB : C.stage ≤ B.stage := hBA ▸ hCA.1
    have i : E ⟶ B := homOfLE ⟨hEB, by
      intro y hy
      have hyC : y ∈ C.carrier := hy.1
      rw [hC] at hyC
      rw [hB]
      exact ⟨hD hEB hyC.1, hy.2⟩⟩
    have hxU : x ∈ U := (hB ▸ hxB).2
    refine ⟨E, e, rfl, ⟨hx, hxU⟩, ?_⟩
    change S.arrows (e ≫ f)
    rw [Subsingleton.elim (e ≫ f) (i ≫ g)]
    exact S.downward_closed hg i
  · intro A S hS R hR x hx
    obtain ⟨B, f, hBA, hxB, hf⟩ := hS x hx
    obtain ⟨C, g, hCB, hxC, hg⟩ := hR hf x hxB
    exact ⟨C, g ≫ f, hCB.trans hBA, hxC, hg⟩
