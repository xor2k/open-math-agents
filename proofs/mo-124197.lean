import OMAStatements.S_mo_124197
import Mathlib

open OMA.S_mo_124197

namespace OMA_Helpers

theorem rearrange (C : Calc) {i} (u v w x z : C.D i) :
    C.mul (C.mul (C.mul u v) (C.mul w x)) z =
      C.mul (C.mul (C.mul x v) z) (C.mul w u) := by
  have lc (u v w : C.D i) : C.mul u (C.mul v w) = C.mul v (C.mul u w) := by
    rw [← C.assoc, C.comm u v, C.assoc]
  simp only [C.assoc, C.comm, lc]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  intro C Q₁ Q₂ P A B
  rw [C.proj, C.base (i := y) (j := yb) (k := ya) (l := yab) rfl rfl rfl rfl,
      C.comm _ (C.down ya yab rfl _), C.proj, C.push (i := y) (k := yab) rfl,
      C.base (i := y) (j := yab) (k := yc) (l := full) rfl rfl rfl rfl,
      C.proj, C.push (i := c) (k := full) rfl]
  unfold kernel
  rw [C.proj, C.push (i := c) (k := full) rfl]
  simp only [C.tensor, C.pull (i := a) (k := full) rfl,
    C.pull (i := b) (k := full) rfl, C.pull (i := ya) (k := full) rfl,
    C.pull (i := yb) (k := full) rfl]
  exact congrArg (C.down c full rfl) (OMA_Helpers.rearrange C _ _ _ _ _)
