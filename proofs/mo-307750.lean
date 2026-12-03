import OMAStatements.S_mo_307750
import Mathlib

open OMA.S_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  have hlin : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t + y - 1) 1 x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := by apply hasDerivAt_id
    have hy : HasDerivAt (fun _ : ℝ => y) 0 x := by apply hasDerivAt_const
    have hone : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := by apply hasDerivAt_const
    have h := (h1.add hy).sub hone
    simp only [add_zero, sub_zero] at h
    exact h
  refine ⟨by ring, ?_, ?_⟩
  · have hd1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) =
        fun x : ℝ => (x + y - 1) + (x + y - 1) := by
      funext x
      have hsqeq : (fun t : ℝ => (t + y - 1) ^ 2) =
          fun t : ℝ => (t + y - 1) * (t + y - 1) := by
        funext t
        ring
      rw [hsqeq]
      have hsq := (hlin x).mul (hlin x)
      refine (hsq.deriv).trans ?_
      try dsimp
      ring
    rw [hd1]
    have hd2 := (hlin (1 - y)).add (hlin (1 - y))
    refine (hd2.deriv).trans ?_
    ring
  · have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ : ℝ => (0 : ℝ) := by
      funext x
      have hz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := by apply hasDerivAt_const
      exact hz.deriv
    rw [hd0, hd0]
