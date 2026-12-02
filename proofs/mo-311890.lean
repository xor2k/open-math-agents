import OMAStatements.S_mo_311890
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  have hc : ∀ x, 0 < Real.cosh x := Real.cosh_pos
  have h1 : ∀ x, HasDerivAt OMA.S_mo_311890.Q (-(Real.sinh x) / Real.cosh x ^ 2) x := by
    intro x
    have := (Real.hasDerivAt_cosh x).inv (hc x).ne'
    have e : OMA.S_mo_311890.Q = fun x => (Real.cosh x)⁻¹ := rfl
    rw [e]
    exact this
  have hd : deriv OMA.S_mo_311890.Q = fun x => -(Real.sinh x) / Real.cosh x ^ 2 := funext fun x => (h1 x).deriv
  have h2 : ∀ x, HasDerivAt (deriv OMA.S_mo_311890.Q) (OMA.S_mo_311890.Q x - 2 * OMA.S_mo_311890.Q x ^ 3) x := by
    intro x
    rw [hd]
    have := ((Real.hasDerivAt_sinh x).neg).div ((Real.hasDerivAt_cosh x).pow 2) (pow_pos (hc x) 2).ne'
    refine this.congr_deriv ?_
    have := hc x
    have hs := Real.cosh_sq x
    have e : OMA.S_mo_311890.Q x = (Real.cosh x)⁻¹ := rfl
    rw [e]
    simp only [Pi.neg_apply, Pi.pow_apply]
    norm_num
    field_simp
    have hs' : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith
    rw [hs']
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ContDiff ℝ 2 OMA.S_mo_311890.Q := by
      unfold OMA.S_mo_311890.Q
      exact (Real.contDiff_cosh).inv (fun x => (hc x).ne')
    exact this
  · intro x
    rw [(h2 x).deriv]; ring
  · rw [hd]; simp
  · intro x; exact inv_pos.2 (hc x)
  · have e : OMA.S_mo_311890.Q = fun x => (Real.cosh x)⁻¹ := rfl
    rw [e]
    refine Tendsto.inv_tendsto_atTop ?_
    refine tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
    rw [Real.cosh_eq]
    have := Real.exp_pos (-x)
    linarith
