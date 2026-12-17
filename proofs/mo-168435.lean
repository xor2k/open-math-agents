import OMAStatements.S_mo_168435

open OMA.S_mo_168435
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_168435.main := by
  intro Ω m P _ F B _ _ _ y
  have curve (t x : ℝ) (ht : 0 ≤ t + x ^ 2) :
      (fun r : ℝ≥0 => shear y (flowTime t x r) (x + r)) =
      (fun r : ℝ≥0 => y ((t + x ^ 2).toNNReal + r) (x + r)) := by
    funext r
    unfold shear
    rw [show flowTime t x r + (x + r) ^ 2 = t + x ^ 2 + r by
          unfold flowTime
          ring,
        Real.toNNReal_add (p := (r : ℝ)) ht r.coe_nonneg, Real.toNNReal_coe]
  constructor
  · intro h t x ht
    rw [curve t x ht]
    exact h _ x
  · intro h s x
    have ht : 0 ≤ (s : ℝ) - x ^ 2 + x ^ 2 := by
      rw [sub_add_cancel]
      exact s.property
    have hs := h ((s : ℝ) - x ^ 2) x ht
    rw [curve _ _ ht, sub_add_cancel, Real.toNNReal_coe] at hs
    exact hs
