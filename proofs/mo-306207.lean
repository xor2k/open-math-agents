import OMAStatements.S_mo_306207

open OMA.S_mo_306207

/-- The statement is false: for `K_2` (which is 1-regular on 2 vertices) and `k = 4`,
there are no cycles of length 4, whereas `Tr(A^4) = 2`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have h1 := h 2 1 (⊤ : SimpleGraph (Fin 2)) ?_ 4 (by omega)
  · have hc : cycleCount (⊤ : SimpleGraph (Fin 2)) 4 = 0 := by
      unfold cycleCount
      simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
      intro v
      have hempty : {w : (⊤ : SimpleGraph (Fin 2)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hcyc hlen
        have hnodup := hcyc.support_nodup
        have hle := hnodup.length_le_card
        simp only [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
        omega
      rw [hempty, Set.ncard_empty]
    have htr : Matrix.trace ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ ^ 4) = 2 := by
      decide
    rw [hc, htr] at h1
    norm_num at h1
  · intro v
    decide +revert
