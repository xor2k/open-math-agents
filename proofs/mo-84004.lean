import OMAStatements.S_mo_84004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84004.main := by
  intro h n
  have key : ∀ (n : ℕ) (p : OMA.S_mo_84004.H),
      OMA.S_mo_84004.avg h n OMA.S_mo_84004.radial p
        = OMA.S_mo_84004.radial p + 2*n*h^2 ∧
      OMA.S_mo_84004.avg h n OMA.S_mo_84004.areaSq p
        = OMA.S_mo_84004.areaSq p + n*h^2*OMA.S_mo_84004.radial p + n*((n:ℝ)-1)*h^4 := by
    intro n
    induction n with
    | zero => intro p; simp [OMA.S_mo_84004.avg]
    | succ n ih =>
      intro p
      constructor
      · simp only [OMA.S_mo_84004.avg, (ih _).1]
        simp only [OMA.S_mo_84004.radial, OMA.S_mo_84004.prod]
        push_cast
        ring
      · simp only [OMA.S_mo_84004.avg, (ih _).2]
        simp only [OMA.S_mo_84004.radial, OMA.S_mo_84004.areaSq, OMA.S_mo_84004.prod]
        push_cast
        ring
  refine ⟨key n, fun hn => ?_⟩
  have hn0 : (n:ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  have hh : h^2 = 1/(n:ℝ) := by
    field_simp
    linarith
  have h4 : h^4 = (1/(n:ℝ))^2 := by
    rw [← hh]; ring
  rw [(key n _).2, h4]
  simp only [OMA.S_mo_84004.radial, OMA.S_mo_84004.areaSq]
  field_simp
  ring
