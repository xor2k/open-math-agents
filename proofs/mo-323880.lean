import OMAStatements.S_mo_323880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E h0 hp hq hf
  have e0 : (fun t => u t 0) = fun _ => 0 := funext fun t => (h0 t).1
  have e1 : (fun t => u t 1) = fun _ => 0 := funext fun t => (h0 t).2
  have hu : u 0 = p := funext hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hq, e0]; simp
  · rw [← hq, e1]; simp
  · have := hf 0; rw [e0] at this; subst hu; simp at this; linarith
  · have := hf 1; rw [e1] at this; subst hu; simp at this; linarith
