import OMAStatements.S_mo_457329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_457329.op]
    ring
  · intro hx hy
    calc
      |OMA.S_mo_457329.op t x y - OMA.S_mo_457329.op u x y|
        = |(t - u) * (x * y)| := by
          simp only [OMA.S_mo_457329.op]
          congr 1
          ring
      _ = |t - u| * (|x| * |y|) := by rw [abs_mul, abs_mul]
      _ ≤ |t - u| * (1 * 1) := by gcongr
      _ = |t - u| := by ring
