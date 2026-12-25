import OMAStatements.S_mo_208936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208936.main := by
  intro V _ X Y T W hXY hTX hTY f g hf hg
  have h1 : X (X f - Y g) + Y (Y f + X g) = X (X f) + Y (Y f) := by
    rw [map_sub, map_add, hXY.eq g]
    abel
  have h2 : X (Y f + X g) - Y (X f - Y g) = X (X g) + Y (Y g) := by
    rw [map_sub, map_add, hXY.eq f]
    abel
  unfold OMA.S_mo_208936.heat
  rw [h1, h2, ← hf, ← hg, map_sub, map_add, hTX.eq f, hTY.eq g, hTY.eq f, hTX.eq g]
