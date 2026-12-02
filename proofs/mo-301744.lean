import OMAStatements.S_mo_301744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hc hr ha
  have hd : DiscreteTopology codes := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hx : IsOpen (leTest ⁻¹' {true}) := (isOpen_discrete _).preimage hc
    have hxx : (x, x) ∈ leTest ⁻¹' {true} := by simp [hr x]
    obtain ⟨U, V, hU, hV, hxU, hxV, hsub⟩ := isOpen_prod_iff.mp hx x x hxx
    have : U ∩ V = {x} := by
      ext y
      constructor
      · rintro ⟨hyU, hyV⟩
        have h1 : leTest (y, x) = true := hsub (Set.mk_mem_prod hyU hxV)
        have h2 : leTest (x, y) = true := hsub (Set.mk_mem_prod hxU hyV)
        exact (ha y x h1 h2)
      · rintro rfl; exact ⟨hxU, hxV⟩
    rw [← this]; exact hU.inter hV
  haveI := hd
  exact (TopologicalSpace.separableSpace_iff_countable (α := codes)).mp inferInstance
