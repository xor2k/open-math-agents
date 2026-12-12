import OMAStatements.S_mo_334211
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334211.main) := by
  intro h
  have hp := h unitInterval ∅ {0} isClosed_empty isClosed_singleton (Set.empty_subset _)
  have hc : IsClosed ((∅ : Set unitInterval)ᶜ) := isOpen_empty.isClosed_compl
  have hr := hc.isClosedMap_subtype_val _ hp.isClosed_range
  rw [← Set.range_comp] at hr
  change IsClosed (Set.range (Subtype.val : ↥(({0} : Set unitInterval)ᶜ) → unitInterval)) at hr
  rw [Subtype.range_val] at hr
  have hs : IsClopen ({0} : Set unitInterval) :=
    ⟨isClosed_singleton, isClosed_compl_iff.mp hr⟩
  rcases isClopen_iff.mp hs with he | hu
  · exact Set.singleton_nonempty _ |>.ne_empty he
  · have hm : (1 : unitInterval) ∈ ({0} : Set unitInterval) := hu.symm ▸ Set.mem_univ _
    exact one_ne_zero hm
