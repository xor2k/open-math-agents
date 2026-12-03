import OMAStatements.S_mo_421001
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  have hA_deriv : ∀ t : ℝ, HasDerivAt (OMA.S_mo_421001.A a) (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter volume (𝓝 t))
      ha.continuousAt
  have hA_cont : Continuous (OMA.S_mo_421001.A a) :=
    continuous_iff_continuousAt.mpr fun t => (hA_deriv t).continuousAt
  let g : ℝ → ℝ := fun s => Real.exp (C * OMA.S_mo_421001.A a s)
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_const.mul hA_cont)
  have hg_pos : ∀ s : ℝ, 0 < g s := fun s => Real.exp_pos _
  have hF_deriv : ∀ t : ℝ, HasDerivAt (OMA.S_mo_421001.F C T a) (-g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_left
      (hg_cont.intervalIntegrable t T)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cont.continuousAt
  have hF_pos : ∀ t : ℝ, t < T → 0 < OMA.S_mo_421001.F C T a t := by
    intro t ht
    exact intervalIntegral.integral_pos ht hg_cont.continuousOn
      (fun s _ => (hg_pos s).le) ⟨t, Set.left_mem_Icc.mpr ht.le, hg_pos t⟩
  constructor
  · intro t ht
    have hg_deriv : HasDerivAt g (C * a t * g t) t := by
      have h1 : HasDerivAt (fun s => C * OMA.S_mo_421001.A a s) (C * a t) t :=
        (hA_deriv t).const_mul C
      simpa [g, mul_comm, mul_assoc, mul_left_comm] using h1.exp
    have hCF_deriv : HasDerivAt (fun s => C * OMA.S_mo_421001.F C T a s) (C * (-g t)) t :=
      (hF_deriv t).const_mul C
    have hCF_ne : C * OMA.S_mo_421001.F C T a t ≠ 0 :=
      mul_ne_zero hC.ne' (hF_pos t ht).ne'
    have hX_deriv := hg_deriv.div hCF_deriv hCF_ne
    have hX_eq : OMA.S_mo_421001.X C T a = g / fun s => C * OMA.S_mo_421001.F C T a s := rfl
    rw [hX_eq]
    refine hX_deriv.congr_deriv ?_
    simp only [Pi.div_apply, g]
    have hF_ne : OMA.S_mo_421001.F C T a t ≠ 0 := (hF_pos t ht).ne'
    have hC_ne : C ≠ 0 := hC.ne'
    field_simp
    ring
  · have hF_cont : Continuous (OMA.S_mo_421001.F C T a) :=
      continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
    have hF_tendsto : Tendsto (OMA.S_mo_421001.F C T a) (𝓝[<] T) (𝓝 0) := by
      have h0 : OMA.S_mo_421001.F C T a T = 0 := intervalIntegral.integral_same
      rw [← h0]
      exact hF_cont.continuousWithinAt.tendsto
    have hCF_tendsto : Tendsto (fun t => C * OMA.S_mo_421001.F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using hF_tendsto.const_mul C
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (hF_pos t ht)
    have hinv_tendsto : Tendsto (fun t => (C * OMA.S_mo_421001.F C T a t)⁻¹) (𝓝[<] T) atTop :=
      tendsto_inv_nhdsGT_zero.comp hCF_tendsto
    have hg_tendsto : Tendsto g (𝓝[<] T) (𝓝 (g T)) :=
      hg_cont.continuousWithinAt.tendsto
    have hX_eq : OMA.S_mo_421001.X C T a = fun t => g t * (C * OMA.S_mo_421001.F C T a t)⁻¹ := by
      ext t
      simp [OMA.S_mo_421001.X, g, div_eq_mul_inv]
    rw [hX_eq]
    exact hg_tendsto.pos_mul_atTop (hg_pos T) hinv_tendsto
