import OMAStatements.S_mo_419675

open OMA.S_mo_419675

private lemma inc_eq_sub_of_missing :
    ∀ m a b : Fin 3, a ≠ m → b ≠ m →
      inc a b = inc (m + 1) b - inc (m + 1) a := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  classical
  intro D V F _ _ _ flip rot vertex face c outer _ _ hvertex _ hcolor hOuter hInner
  by_contra h
  have hMissing : ∀ v, ∃ k : Fin 3, ∀ d, vertex d = v → c d ≠ k := by
    intro v
    have hv : ¬ ∀ k : Fin 3, ∃ d, vertex d = v ∧ c d = k :=
      fun hall => h ⟨v, hall⟩
    obtain ⟨k, hk⟩ := Classical.not_forall.mp hv
    exact ⟨k, fun d hd hc => hk ⟨d, hd, hc⟩⟩
  choose missing hmissing using hMissing
  let potential (d : D) : ℤ := inc (missing (vertex d) + 1) (c d)
  let step (d : D) : ℤ := inc (c d) (c (rot (flip d)))
  -- Reversing each dart identifies the face increments with rotation increments.
  have hStep (d : D) : step (flip.symm d) = potential (rot d) - potential d := by
    have hc : c (flip.symm d) = c d := by
      simpa only [Equiv.apply_symm_apply] using (hcolor (flip.symm d)).symm
    simp only [step, Equiv.apply_symm_apply, hc, potential, hvertex]
    exact inc_eq_sub_of_missing _ _ _
      (hmissing (vertex d) d rfl) (hmissing (vertex d) (rot d) (hvertex d))
  have hTotal : (∑ d, step d) = 0 := by
    rw [← flip.symm.sum_comp step]
    simp only [hStep, Finset.sum_sub_distrib, Equiv.sum_comp rot potential, sub_self]
  -- Each dart contributes to exactly one face sum.
  have hFaces : (∑ f : F, ∑ d, if face d = f then step d else 0) = ∑ d, step d := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hOnlyOuter :
      (∑ f : F, ∑ d, if face d = f then step d else 0) =
        ∑ d, if face d = outer then step d else 0 := by
    exact Finset.sum_eq_single outer (fun f _ hf => hInner f hf) (by simp)
  exact hOuter (hOnlyOuter.symm.trans (hFaces.trans hTotal))
