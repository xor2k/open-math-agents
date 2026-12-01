import OMAStatements.S_mo_265361

open NormedSpace Set

theorem OMA.solution : type_of% @OMA.S_mo_265361.main := by
  intro A _ _ _ eval z hReflexive
  let V := Submodule.span ℂ (range (eval ∘ z))
  let S := V.topologicalClosure
  have hEval (n : ℕ) : eval (z n) ∈ V := Submodule.subset_span ⟨n, rfl⟩
  apply Set.Subset.antisymm
  · intro φ hφ a ha
    let F := inclusionInDoubleDual ℂ A a
    have hV : V ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact ha n
    exact V.topologicalClosure_minimal hV F.isClosed_ker hφ
  · intro φ hφ
    by_contra hφS
    have : IsClosed (S : Set (StrongDual ℂ A)) := V.isClosed_topologicalClosure
    have hq : S.mkQL φ ≠ 0 := by
      intro h
      exact hφS ((Submodule.Quotient.mk_eq_zero S).mp h)
    have hnorm : ‖S.mkQL φ‖ ≠ 0 := (norm_ne_zero_iff (a := S.mkQL φ)).mpr hq
    obtain ⟨g, _, hg⟩ := exists_dual_vector ℂ (S.mkQL φ) hnorm
    obtain ⟨a, ha⟩ := hReflexive (g.comp S.mkQL)
    have hzero (n : ℕ) : eval (z n) a = 0 := by
      have h : S.mkQL (eval (z n)) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (V.le_topologicalClosure (hEval n))
      rw [← dual_def ℂ, ha, ContinuousLinearMap.comp_apply, h, map_zero]
    have hvanish : (g.comp S.mkQL) φ = 0 := by
      rw [← ha, dual_def]
      exact hφ a hzero
    exact hnorm (Complex.ofReal_eq_zero.mp (hg.symm.trans hvanish))
