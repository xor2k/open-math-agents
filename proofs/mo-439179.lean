import OMAStatements.S_mo_439179

open OMA.S_mo_439179

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  classical
  intro X _ _ f hf
  have hex : ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε = {x} := by
    intro x
    have hclosed : IsClosed (({x} : Set X)ᶜ) :=
      (Set.toFinite (({x} : Set X)ᶜ)).isClosed
    have hopen : IsOpen ({x} : Set X) := by
      simpa only [compl_compl] using hclosed.isOpen_compl
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen x (by simp)
    refine ⟨ε, hε, Set.Subset.antisymm hsub ?_⟩
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact Metric.mem_ball_self hε
  choose r hr using hex
  refine ⟨r, hr, Finset.sum_eq_zero ?_⟩
  intro x hx
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (ne_of_gt (hf x))]
