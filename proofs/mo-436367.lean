import OMAStatements.S_mo_436367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436367.main := by
  intro V r L D num d tr good U hd hdiag hpred hext
  have hdU : d ∉ U := by
    rintro ⟨n, hn, hdn⟩
    obtain ⟨k, hk, hkd⟩ := hpred n d hn hdn
    have h1 := hkd (num k)
    have h2 := hdiag k
    by_cases h : num k ∈ D k
    · exact (h2.1 (h1.1 h)).2 h
    · exact h (h1.2 (h2.2 ⟨hk, h⟩))
  have hUL : U ⊆ L := by
    rintro x ⟨n, hn, hx⟩
    exact hn.1 hx
  refine ⟨hdU, ⟨hUL, fun h => hdU (h hd)⟩, ?_⟩
  intro n hn
  have hg : good n := by
    refine ⟨hn ▸ hUL, ?_⟩
    intro x hx y hy
    rw [← hn] at hx ⊢
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, hm, hm.2 x hxm y hy⟩
  obtain ⟨x, _, hxn, k, hk, hxk⟩ := hext n hg
  apply hxn
  rw [← hn]
  exact ⟨k, hk, hxk⟩
