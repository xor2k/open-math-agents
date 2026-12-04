import OMAStatements.S_mo_426113
open OMA.S_mo_426113
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_426113.main := by
  intro M P tM cM fM tP E nE X hX
  have hc : IsSeqCompact (Set.univ : Set M) := isCompact_univ.isSeqCompact
  dsimp only
  have hg : {p : P | ∀ u : ℕ → M, Tendsto (fun n => ‖X p (u n)‖) atTop (𝓝 0) →
      ∃ x : M, X p x = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 x)} =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro p u hu
    obtain ⟨x, _, s, hs, hxs⟩ := hc (fun n => Set.mem_univ (u n))
    have h₁ : Tendsto (fun n => ‖X p (u (s n))‖) atTop (𝓝 ‖X p x‖) :=
      ((hX p).tendsto x).comp hxs
    have h₂ : Tendsto (fun n => ‖X p (u (s n))‖) atTop (𝓝 0) :=
      hu.comp hs.tendsto_atTop
    exact ⟨x, norm_eq_zero.mp (tendsto_nhds_unique h₁ h₂), s, hs, hxs⟩
  rw [hg]
  exact ⟨rfl, univ_mem⟩
