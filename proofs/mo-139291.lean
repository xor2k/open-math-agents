import OMAStatements.S_mo_139291
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_139291

theorem run_eq (steps : List ℤ) : ∀ m : SuturedChi,
    (runHierarchy m steps).rp = m.rp + steps.sum ∧
    (runHierarchy m steps).rm = m.rm + steps.sum := by
  induction steps with
  | nil => intro m; simp [runHierarchy]
  | cons a t ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (decomposeStep m a)
    rw [List.sum_cons, ← add_assoc, ← add_assoc]
    exact ⟨h1, h2⟩

theorem run_torus (m : SuturedChi) (steps : List ℤ)
    (h : runHierarchy m steps = torusProdChi) :
    m.rp + steps.sum = 0 ∧ m.rm + steps.sum = 0 := by
  obtain ⟨h1, h2⟩ := run_eq steps m
  rw [h] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem sum_ones (steps : List ℤ) (h : ∀ s ∈ steps, s = 1) :
    steps.sum = (steps.length : ℤ) := by
  have := List.sum_eq_card_nsmul steps 1 h
  simpa using this

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_139291.main := by
  refine ⟨fun m steps => ?_, fun m steps => OMA_Helpers.run_eq steps m,
    fun m steps h => ?_, fun m steps h hs => ?_, fun m steps h0 h => ?_⟩
  · obtain ⟨h1, h2⟩ := OMA_Helpers.run_eq steps m
    omega
  · obtain ⟨h1, h2⟩ := OMA_Helpers.run_torus m steps h
    constructor <;> omega
  · obtain ⟨h1, h2⟩ := OMA_Helpers.run_torus m steps h
    have h3 := OMA_Helpers.sum_ones steps hs
    constructor <;> omega
  · obtain ⟨h1, h2⟩ := OMA_Helpers.run_torus m steps h
    refine ⟨?_, ?_, ?_⟩ <;> omega
