import OMAStatements.S_mo_269021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => ?_, fun k hk => ⟨?_, ?_, ?_⟩⟩
  · simp [OMA.S_mo_269021.rot]
    ring
  · ext <;> simp [OMA.S_mo_269021.rot] <;> ring
  · ring
  · intro h
    have h2 : (4 * (k : ℝ)) = 0 := congrArg Prod.snd h
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
