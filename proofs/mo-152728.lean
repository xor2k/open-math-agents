import OMAStatements.S_mo_152728

open OMA.S_mo_152728

theorem OMA.solution : type_of% @OMA.S_mo_152728.main := by
  constructor
  · intro h H _ _ _ hdim
    apply h H hdim (fun x y => inner ℂ x y)
    exact ⟨H, inferInstance, inferInstance, inferInstance,
      ContinuousLinearEquiv.refl ℂ H, ContinuousLinearMap.id ℂ H,
      by simp, by simp, by simp⟩
  · intro h E _ _ hdim B hB
    obtain ⟨H, hH, hInner, hComplete, e, J, hJ, hSelf, hForm⟩ := hB
    letI := hH
    letI := hInner
    letI := hComplete
    have hdimH : ¬ FiniteDimensional ℂ H := by
      intro hfin
      letI := hfin
      exact hdim (FiniteDimensional.of_injective e.toLinearMap e.injective)
    intro T
    let S : H →L[ℂ] H :=
      e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)
    obtain ⟨M, hbot, htop, hclosed, hinv⟩ := h H hdimH S
    let N := M.comap e.toLinearMap
    refine ⟨N, ?_, ?_, hclosed.preimage e.continuous, ?_⟩
    · intro heq
      apply hbot
      apply le_antisymm ?_ bot_le
      intro y hy
      have hx : e.symm y ∈ N := by
        change e (e.symm y) ∈ M
        simpa using hy
      rw [heq] at hx
      have hz : e.symm y = 0 := by simpa using hx
      simpa using congrArg (fun x => e x) hz
    · intro heq
      apply htop
      apply top_unique
      intro y _
      have hx : e.symm y ∈ N := by
        rw [heq]
        exact Submodule.mem_top
      change e (e.symm y) ∈ M at hx
      simpa using hx
    · intro x hx
      change e x ∈ M at hx
      change e (T x) ∈ M
      simpa [S, ContinuousLinearMap.comp_apply] using hinv (e x) hx
