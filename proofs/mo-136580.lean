import OMAStatements.S_mo_136580
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_136580

namespace Sandpile

private lemma chips (d : ℤ →₀ ℕ) (y : ℤ) (n : ℕ) :
    totalChips (d + Finsupp.single y n) = totalChips d + n := by
  unfold totalChips
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)]

private lemma moment (d : ℤ →₀ ℕ) (y : ℤ) (n : ℕ) :
    secondMoment (d + Finsupp.single y n) = secondMoment d + (n : ℤ) * y ^ 2 := by
  unfold secondMoment
  rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp)]

end Sandpile

open Sandpile

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro c x hx
  let d := c - Finsupp.single x 2
  have hd : d + Finsupp.single x 2 = c :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx)
  have hc := chips d x 2
  have hm := moment d x 2
  rw [hd] at hc hm
  have step (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
      secondMoment (fire c x a b) = secondMoment c + 2 + 2 * (a + b) * x := by
    unfold fire
    rw [moment, moment, hm]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num <;> ring
  constructor
  · intro a b ha hb
    refine ⟨?_, step a b ha hb⟩
    unfold fire
    rw [chips, chips, hc, add_assoc]
  · rw [step (-1) (-1) (.inl rfl) (.inl rfl), step (-1) 1 (.inl rfl) (.inr rfl),
        step 1 (-1) (.inr rfl) (.inl rfl), step 1 1 (.inr rfl) (.inr rfl)]
    ring
