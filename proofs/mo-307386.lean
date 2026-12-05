import OMAStatements.S_mo_307386

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open OMA.S_mo_307386
open scoped SSet.modelCategoryQuillen

theorem OMA.solution : type_of% @OMA.S_mo_307386.main := by
  intro X _ R adj h
  obtain ⟨K, hK, s, r, hsr⟩ := h
  intro A B i _ hi f
  let : SSet.KanComplex K := hK
  let f' := (adj.homEquiv A K).symm (f ≫ s)
  let : HasLiftingProperty (diagonal.map i) (terminal.from K) :=
    hi (terminal.from K) (mem_fibrations _)
  have sq : CommSq f' (diagonal.map i) (terminal.from K)
      (terminal.from (diagonal.obj B)) := ⟨by simp⟩
  refine ⟨adj.homEquiv B K sq.lift ≫ r, ?_⟩
  rw [← Category.assoc, ← adj.homEquiv_naturality_left, sq.fac_left]
  simp [f', hsr]
