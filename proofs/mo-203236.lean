import OMAStatements.S_mo_203236

open OMA.S_mo_203236
open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_203236.main := by
  classical
  refine ⟨⟨?_, contMDiff_const, contMDiff_const⟩, ?_, ?_⟩
  · exact contMDiff_subtype_val
  · intro E _ _ _ Y _ _ _ _ f hf h
    have hc : IsClosed {x : ℝ | f x = f 1} :=
      isClosed_eq hf.continuous continuous_const
    have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    have hs : ({0}ᶜ : Set ℝ) ⊆ {x : ℝ | f x = f 1} := by
      intro x hx
      exact h ⟨x, hx⟩
    have he (x : ℝ) : f x = f 1 :=
      closure_minimal hs hc (hd x)
    refine ⟨fun _ => f 1, ⟨contMDiff_const, he⟩, ?_⟩
    intro g hg
    funext p
    have hp : p = 0 := Subsingleton.elim _ _
    rw [hp]
    exact (hg.2 1).symm
  · let f : ℝ → Bool := fun x => if x = 0 then true else false
    refine ⟨f, ?_, ?_, ?_⟩
    · intro n p hp
      exact Set.mem_univ _
    · intro u
      have hu : (u : ℝ) ≠ 0 := u.property
      simp [f, hu]
    · rintro ⟨g, hg⟩
      have hh := (hg 0).trans (hg 1).symm
      simp [f] at hh
