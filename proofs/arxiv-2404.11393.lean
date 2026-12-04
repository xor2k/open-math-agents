import OMAStatements.S_arxiv_2404_11393

open OMA.S_arxiv_2404_11393

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393.main := by
  intro V G Ω hconv T hnonempty hpair
  classical
  refine ⟨hnonempty, ?_⟩
  by_cases hc : G.IsClique (↑T : Set V)
  · exact Or.inr hc
  · have hp : ¬ ∀ x ∈ (↑T : Set V), ∀ z ∈ (↑T : Set V), x ≠ z → G.Adj x z := hc
    push Not at hp
    obtain ⟨x, hx, z, hz, hxz, hn⟩ := hp
    obtain ⟨hxΩ, hzΩ⟩ := (hpair hx hz hxz).resolve_left hn
    left
    intro y hy
    by_contra hyΩ
    have hxy : x ≠ y := fun he => hyΩ (he ▸ hxΩ)
    have hyz : y ≠ z := fun he => hyΩ (he.symm ▸ hzΩ)
    have haxy : G.Adj x y := (hpair hx hy hxy).resolve_right (fun h => hyΩ h.2)
    have hayz : G.Adj y z := (hpair hy hz hyz).resolve_right (fun h => hyΩ h.1)
    exact hyΩ (hconv hxΩ hzΩ hxz haxy hayz hn)
