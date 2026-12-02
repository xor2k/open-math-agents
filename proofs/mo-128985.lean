import OMAStatements.S_mo_128985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨fun x y => by have := dist_nonneg (x := x) (y := y); linarith,
    fun x y => by rw [dist_comm], fun x y z => ?_, fun x => by simp⟩
  have := dist_triangle x y z
  linarith
