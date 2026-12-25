import OMAStatements.S_mo_464095
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464095.main := by
  intro B E G C _ _ π s hs hinv htrans
  have hbij : Function.Bijective (fun p : B × G => p.2 • s p.1) := by
    constructor
    · rintro ⟨b, g⟩ ⟨b', g'⟩ h
      have h1 : g • s b = g' • s b' := h
      have hb : b = b' := by
        have h2 := congrArg π h1
        rwa [hinv, hinv, hs, hs] at h2
      subst hb
      have hg : g = g' :=
        (htrans (s b) (g' • s b) (hinv g' (s b)).symm).unique h1 rfl
      rw [hg]
    · intro x
      obtain ⟨g, hg, _⟩ := htrans (s (π x)) x (hs (π x))
      exact ⟨(π x, g), hg⟩
  refine ⟨Equiv.ofBijective _ hbij, fun b g => rfl, ?_, ?_⟩
  · rintro ⟨b, g⟩
    exact (hinv g (s b)).trans (hs b)
  · intro F
    refine ⟨fun x => F ((Equiv.ofBijective _ hbij).symm x).1
      ((Equiv.ofBijective _ hbij).symm x).2, ?_, ?_⟩
    · intro b g
      simp only [Equiv.symm_apply_apply]
    · intro H hH
      funext x
      obtain ⟨⟨b, g⟩, rfl⟩ := (Equiv.ofBijective _ hbij).surjective x
      rw [hH b g]
      simp only [Equiv.symm_apply_apply]
