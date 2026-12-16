import OMAStatements.S_mo_428405

open OMA.S_mo_428405 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428405.main) := by
  rintro ⟨F, hinj, hcomp⟩
  have key : ∀ p, F (M13Arrow.identity p) = 1 := by
    intro p
    have h := hcomp (M13Arrow.identity p) (M13Arrow.identity p) rfl
    have e : (M13Arrow.identity p).comp (M13Arrow.identity p) rfl = M13Arrow.identity p := by
      simp [M13Arrow.comp, M13Arrow.identity]
    rw [e] at h
    have h2 : F (M13Arrow.identity p) * F (M13Arrow.identity p) = F (M13Arrow.identity p) * 1 := by
      rw [mul_one]; exact h.symm
    exact mul_left_cancel h2
  have h3 := hinj ((key 0).trans (key 1).symm)
  have h4 := congrArg M13Arrow.source h3
  simp [M13Arrow.identity] at h4
