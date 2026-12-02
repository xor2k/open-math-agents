import OMAStatements.S_mo_412219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · intro _
    exact Finite.of_injective (Subtype.val : OMA.S_mo_412219.E G → (G → G)) Subtype.val_injective
  · intro hG
    obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp hG
    let c : G →* (G → G) :=
      { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    refine ⟨c '' S ∪ {fun x : G => x}, ?_, (hfin.image _).union (Set.finite_singleton _)⟩
    have hc : ∀ g : G, c g ∈ Subgroup.closure (c '' S ∪ {fun x : G => x}) := by
      intro g
      have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
      have := Subgroup.mem_map_of_mem c hg
      rw [MonoidHom.map_closure] at this
      exact Subgroup.closure_mono Set.subset_union_left this
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro y (⟨g, _, rfl⟩ | rfl)
      · exact Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
      · exact Subgroup.subset_closure (Or.inr rfl)
    · refine (Subgroup.closure_le _).mpr ?_
      rintro y (⟨g, rfl⟩ | rfl)
      · exact hc g
      · exact Subgroup.subset_closure (Set.mem_union_right _ rfl)
  · intro hG f hf
    have : ∃ x, f.1 x ≠ 1 := by
      by_contra hc
      push Not at hc
      exact hf (Subtype.ext (funext hc))
    obtain ⟨x, hx⟩ := this
    let ev : OMA.S_mo_412219.E G →* G := (Pi.evalMonoidHom (fun _ : G => G) x).comp (OMA.S_mo_412219.E G).subtype
    obtain ⟨N0, hn, hfi, hg⟩ := hG (f.1 x) hx
    let K : FiniteIndexNormalSubgroup G := ⟨N0, hn, hfi⟩
    refine ⟨(FiniteIndexNormalSubgroup.comap ev K).toSubgroup, ?_, ?_, ?_⟩
    · exact inferInstance
    · exact inferInstance
    · exact hg
