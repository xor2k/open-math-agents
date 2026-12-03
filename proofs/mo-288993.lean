import OMAStatements.S_mo_288993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold OMA.S_mo_288993.enumerate
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_univ, implies_true, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs_ne, hs_cl⟩, t', ⟨ht_sub, ht_ne, ht_cl⟩, rfl, rfl⟩
    refine ⟨hs_ne, ht_ne, hs_cl, ht_cl, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv_s hv_t
      exact (ht_sub hv_t v hv_s).1 rfl
    · intro v hv_s w hv_t
      exact (ht_sub hv_t v hv_s).2
  · rintro ⟨hs_ne, ht_ne, hs_cl, ht_cl, hdisj, hno_edge⟩
    refine ⟨s, ⟨hs_ne, hs_cl⟩, t, ⟨?_, ht_ne, ht_cl⟩, rfl, rfl⟩
    intro w hw_t v hv_s
    refine ⟨?_, hno_edge v hv_s w hw_t⟩
    rintro rfl
    exact Finset.disjoint_left.mp hdisj hv_s hw_t
