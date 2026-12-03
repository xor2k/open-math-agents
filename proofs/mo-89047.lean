import OMAStatements.S_mo_89047
import Mathlib

open OMA.S_mo_89047
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω mΩ μ hμ X Y hX hY hXY
  let mX : ℝ := ∫ ω, X ω ∂μ
  let mY : ℝ := ∫ ω, Y ω ∂μ
  change (∫ ω, X ω * Y ω ∂μ) = mX * mY + ∫ ω, (X ω - mX) * (Y ω - mY) ∂μ
  have h_mYX : Integrable (fun ω => mY • X ω) μ := hX.smul mY
  have h_mXY : Integrable (fun ω => mX • Y ω) μ := hY.smul mX
  have h1 : Integrable (fun ω => X ω * Y ω - mY • X ω) μ := hXY.sub h_mYX
  have h2 : Integrable (fun ω => (X ω * Y ω - mY • X ω) - mX • Y ω) μ := h1.sub h_mXY
  have h_const : Integrable (fun _ : Ω => mX * mY) μ := integrable_const (mX * mY)
  have hc : (∫ _ : Ω, mX * mY ∂μ) = mX * mY := by simp [integral_const]
  have h_smul_X : (∫ ω, mY • X ω ∂μ) = mY • mX := by rw [integral_smul]
  have h_smul_Y : (∫ ω, mX • Y ω ∂μ) = mX • mY := by rw [integral_smul]
  have h_eq : ∀ ω, (X ω - mX) * (Y ω - mY) = ((X ω * Y ω - mY • X ω) - mX • Y ω) + mX * mY := by
    intro ω
    simp only [smul_eq_mul]
    ring
  have h_cov : (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ) = (∫ ω, X ω * Y ω ∂μ) - mX * mY := by
    calc
      (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ)
        = ∫ ω, (((X ω * Y ω - mY • X ω) - mX • Y ω) + mX * mY) ∂μ := by
          simp_rw [h_eq]
      _ = (∫ ω, ((X ω * Y ω - mY • X ω) - mX • Y ω) ∂μ) + ∫ _ : Ω, mX * mY ∂μ :=
          integral_add h2 h_const
      _ = ((∫ ω, (X ω * Y ω - mY • X ω) ∂μ) - ∫ ω, mX • Y ω ∂μ) + ∫ _ : Ω, mX * mY ∂μ := by
          rw [integral_sub h1 h_mXY]
      _ = (((∫ ω, X ω * Y ω ∂μ) - ∫ ω, mY • X ω ∂μ) - ∫ ω, mX • Y ω ∂μ) + ∫ _ : Ω, mX * mY ∂μ := by
          rw [integral_sub hXY h_mYX]
      _ = (((∫ ω, X ω * Y ω ∂μ) - mY • mX) - mX • mY) + mX * mY := by
          rw [h_smul_X, h_smul_Y, hc]
      _ = (∫ ω, X ω * Y ω ∂μ) - mX * mY := by
          simp only [smul_eq_mul]
          ring
  rw [h_cov]
  ring
