import OMAStatements.S_arxiv_2006_07189
import Mathlib

open OMA.S_arxiv_2006_07189

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_07189.main := by
  intro x₁ x₂ h₁ h₁₂ h₂
  dsimp only
  have sine_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
      2 * t ≤ Real.sin (Real.pi * t) := by
    have h₀ : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht
    have h₁ : Real.pi * t ≤ Real.pi / 2 := by
      calc
        Real.pi * t ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left ht' Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    calc
      2 * t = (2 / Real.pi) * (Real.pi * t) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ Real.sin (Real.pi * t) := Real.mul_le_sin h₀ h₁
  let s := (x₁ + x₂) / 2
  let d := (x₂ - x₁) / 2
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    linarith
  have hd₁ : d ≤ 1 / 2 := by
    dsimp [d]
    linarith
  have hs₀ : 0 ≤ s := by
    dsimp [s]
    linarith
  have hs₁ : s ≤ 1 := by
    dsimp [s]
    linarith
  have hd := sine_bound hd₀ hd₁
  have hsub : Real.pi * s - Real.pi * d = Real.pi * x₁ := by
    dsimp [s, d]
    ring
  have hadd : Real.pi * s + Real.pi * d = Real.pi * x₂ := by
    dsimp [s, d]
    ring
  have hcos : Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) =
      2 * (Real.sin (Real.pi * s) * Real.sin (Real.pi * d)) := by
    rw [← hsub, ← hadd, Real.cos_sub, Real.cos_add]
    ring
  have hprod (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2)
      (ha : Real.sin (Real.pi * a) = Real.sin (Real.pi * s)) :
      2 * ((2 * a) * (2 * d)) ≤ Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) := by
    have hsa := sine_bound ha₀ ha₁
    rw [ha] at hsa
    rw [hcos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hsa hd (by positivity) (le_trans (by positivity) hsa)) (by norm_num)
  constructor
  · intro h
    have hs : s ≤ 1 / 2 := by
      dsimp [s]
      linarith
    have hlower : (x₂ - x₁) * (x₂ + x₁) / 8 ≤
        Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) := by
      calc
        (x₂ - x₁) * (x₂ + x₁) / 8 ≤ 2 * ((2 * s) * (2 * d)) := by
          have hp : 0 ≤ (x₂ - x₁) * (x₂ + x₁) :=
            mul_nonneg (sub_nonneg.mpr h₁₂) (by linarith)
          dsimp [s, d]
          nlinarith only [hp]
        _ ≤ _ := hprod s hs₀ hs rfl
    calc
      _ = (Real.sqrt 2 / Real.pi ^ 2) * ((x₂ - x₁) * (x₂ + x₁) / 8) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
  · intro h
    have ha₀ : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
    have ha₁ : 1 - s ≤ 1 / 2 := by
      dsimp [s]
      linarith
    have ha : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    have hlower : (x₂ - x₁) * (1 - (x₂ + x₁) / 2) / 2 ≤
        Real.cos (Real.pi * x₁) - Real.cos (Real.pi * x₂) := by
      calc
        (x₂ - x₁) * (1 - (x₂ + x₁) / 2) / 2 ≤ 2 * ((2 * (1 - s)) * (2 * d)) := by
          have hp : 0 ≤ (x₂ - x₁) * (1 - (x₂ + x₁) / 2) :=
            mul_nonneg (sub_nonneg.mpr h₁₂) (by linarith)
          dsimp [s, d]
          nlinarith only [hp]
        _ ≤ _ := hprod (1 - s) ha₀ ha₁ ha
    calc
      _ = (Real.sqrt 2 / Real.pi ^ 2) * ((x₂ - x₁) * (1 - (x₂ + x₁) / 2) / 2) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
