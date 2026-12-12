import OMAStatements.S_mo_414581
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

open ContinuousMap OMA.S_mo_414581

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  apply subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  have sep : ∀ a b : D, a ≠ b → ∃ f : C(D, ℝ), f a ≠ f b := by
    intro a b hab
    obtain ⟨f, hf, hg, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton : IsClosed ({a} : Set D))
      (isClosed_singleton : IsClosed ({b} : Set D))
      (Set.disjoint_singleton.mpr hab)
    exact ⟨f, by rw [hf (Set.mem_singleton a), hg (Set.mem_singleton b)]; exact zero_ne_one⟩
  suffices ∃ f g : C(D, ℝ), f x.1 * g x.2 ≠ f y.1 * g y.2 by
    obtain ⟨f, g, h⟩ := this
    let F : C(D × D, ℝ) := (f.comp ContinuousMap.fst) * (g.comp ContinuousMap.snd)
    have hF : F ∈ separableSubalgebra D := Algebra.subset_adjoin ⟨f, g, rfl⟩
    exact ⟨F, ⟨F, hF, rfl⟩, h⟩
  by_cases h : x.1 = y.1
  · obtain ⟨g, hg⟩ := sep x.2 y.2 (fun e => hxy (Prod.ext h e))
    exact ⟨1, g, by simpa using hg⟩
  · obtain ⟨f, hf⟩ := sep x.1 y.1 h
    exact ⟨f, 1, by simpa using hf⟩
