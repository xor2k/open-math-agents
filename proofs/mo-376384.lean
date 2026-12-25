import OMAStatements.S_mo_376384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376384.main := by
  intro G R _ _ _ _ φ
  classical
  have h1 : ∃ g : G, φ (Pi.single g 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : (∑ g : G, Pi.single g (1 : ℤ)) = (1 : G → ℤ) :=
      Finset.univ_sum_single (1 : G → ℤ)
    have h3 := congrArg φ h2
    rw [map_sum, map_one, Finset.sum_eq_zero (fun g _ => hcon g)] at h3
    exact zero_ne_one h3
  obtain ⟨g, hg⟩ := h1
  refine ⟨g, ?_, ?_⟩
  · intro f
    have h4 : f * Pi.single g 1 = ((f g : ℤ) : G → ℤ) * Pi.single g 1 := by
      ext x
      by_cases hx : x = g
      · subst hx
        simp
      · simp [Pi.single_eq_of_ne hx]
    have h5 := congrArg φ h4
    rw [map_mul, map_mul, map_intCast] at h5
    exact mul_right_cancel₀ hg h5
  · intro h hh
    by_contra hne
    apply hg
    rw [hh, Pi.single_eq_of_ne hne, Int.cast_zero]
