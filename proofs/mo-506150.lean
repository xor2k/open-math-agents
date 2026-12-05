import OMAStatements.S_mo_506150

open OMA.S_mo_506150

theorem OMA.solution : type_of% @OMA.S_mo_506150.main := by
  intro n d v _ _
  classical
  have maximal {s : Finset (Fin n)} (hs : s ∈ facets v) :
      properFace v s ∧ ∀ t, properFace v t → s ⊆ t → s = t :=
    (Finset.mem_filter.mp (show s ∈ Finset.univ.filter
      (fun t => properFace v t ∧ ∀ u, properFace v u → t ⊆ u → t = u) from hs)).2
  have antichain : IsAntichain (· ⊆ ·) (↑(facets v) : Set (Finset (Fin n))) := by
    intro s hs t ht hne hst
    exact hne ((maximal hs).2 t (maximal ht).1 hst)
  simpa only [Fintype.card_coe, Fintype.card_fin] using antichain.sperner
