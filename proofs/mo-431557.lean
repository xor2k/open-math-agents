import OMAStatements.S_mo_431557
import Mathlib

theorem OMA_Helpers.adjoin_le {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) (N : Submodule R A) (h : ∀ n : ℕ, x ^ n ∈ N) :
    Subalgebra.toSubmodule (Algebra.adjoin R {x}) ≤ N := by
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro y hy
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.1 hy
  exact h n

theorem OMA.solution : type_of% @OMA.S_mo_431557.main := by
  intro R A _ _ _ _ x D hD
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := hx.fg_adjoin_singleton
    have h1 : (t : Set A) ⊆ Submodule.span R D := by
      rw [← Submodule.span_le, ht]
      exact OMA_Helpers.adjoin_le x _ hD
    obtain ⟨s, hs, hts⟩ := Submodule.subset_span_finite_of_subset_span h1
    refine ⟨s, hs, fun n => ?_⟩
    have h2 : x ^ n ∈ Subalgebra.toSubmodule (Algebra.adjoin R {x}) :=
      pow_mem (Algebra.self_mem_adjoin_singleton R x) n
    rw [← ht] at h2
    exact Submodule.span_le.2 hts h2
  · rintro ⟨s, -, hs⟩
    have hfg : (Subalgebra.toSubmodule (Algebra.adjoin R {x})).FG :=
      Submodule.FG.of_le ⟨s, rfl⟩ (OMA_Helpers.adjoin_le x _ hs)
    exact IsIntegral.of_mem_of_fg _ hfg x (Algebra.self_mem_adjoin_singleton R x)
