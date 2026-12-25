import OMAStatements.S_mo_373973
import Mathlib

open MeasureTheory

namespace OMA_Helpers

theorem focus (f : ℝ → ℝ) (L a b : ℝ) (hf : ConcaveOn ℝ (Set.Icc 0 L) f)
    (h0 : ∀ x ∈ Set.Icc 0 L, 0 ≤ f x) (ha : 0 ≤ a) (hab : a < b) (hbL : b ≤ L)
    (hfab : f b < f a) : L ≤ b + f b * (b - a) / (f a - f b) := by
  have hd : 0 < f a - f b := sub_pos.2 hfab
  have hba : 0 < b - a := sub_pos.2 hab
  have hb0 : 0 ≤ f b := h0 b ⟨by linarith, hbL⟩
  rcases hbL.eq_or_lt with h | h
  · have : 0 ≤ f b * (b - a) / (f a - f b) := by positivity
    linarith
  · have hL : 0 ≤ f L := h0 L ⟨by linarith, le_rfl⟩
    have hs := hf.slope_anti_adjacent (x := a) (y := b) (z := L)
      ⟨ha, by linarith⟩ ⟨by linarith, le_rfl⟩ hab h
    rw [div_le_div_iff₀ (sub_pos.2 h) hba] at hs
    have : L - b ≤ f b * (b - a) / (f a - f b) := by
      rw [le_div_iff₀ hd]
      nlinarith [mul_nonneg hL hba.le]
    linarith

theorem mono (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) (h0 : ∀ x, 0 ≤ x → 0 ≤ f x) :
    MonotoneOn f (Set.Ici 0) := by
  intro a ha b hb hab
  by_contra hlt
  push Not at hlt
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  have hne : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ hlt)
  have hq : 0 ≤ f b * (b - a) / (f a - f b) :=
    div_nonneg (mul_nonneg (h0 b hb') (by linarith)) (by linarith)
  have := focus f (b + f b * (b - a) / (f a - f b) + 1) a b
    (hf.subset (fun x hx => hx.1) (convex_Icc _ _)) (fun x hx => h0 x hx.1) ha' hne
    (by linarith) hlt
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_373973.main := by
  refine ⟨OMA_Helpers.mono, ?_, ?_, OMA_Helpers.focus⟩
  · intro X _ μ f hf h0 hi a ha b hb hab
    refine integral_mono (hi a ha) (hi b hb) fun p => ?_
    exact pow_le_pow_left₀ (h0 p a ha) (OMA_Helpers.mono (f p) (hf p) (h0 p) ha hb hab) 2
  · intro T _
    refine ⟨fun x => T - x, ⟨convex_Ico _ _, ?_⟩, fun x hx => sub_pos.2 hx.2, ?_⟩
    · intro x _ y _ a b _ _ h
      simp only [smul_eq_mul]
      apply le_of_eq
      linear_combination T * h
    · intro x _ y _ h
      exact sub_lt_sub_left h T
