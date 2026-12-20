import OMAStatements.S_mo_221247
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_221247.main := by
  intro g _ P W D hW hind hD F L hF hFD
  have key : ∀ p, L (W p 0) = 0 := by
    intro p
    have h0 : OMA.S_mo_221247.arc W p 0 = 0 := by
      simp [OMA.S_mo_221247.arc]
    have hA : HasDerivAt (OMA.S_mo_221247.arc W p) (W p 0) 0 :=
      ((hW p).integral_hasStrictDerivAt 0 0).hasDerivAt
    have hF' : HasFDerivAt F (L.restrictScalars ℝ) (OMA.S_mo_221247.arc W p 0) := by
      rw [h0]; exact hF.restrictScalars ℝ
    have hc := hF'.comp_hasDerivAt (0:ℝ) hA
    have ht : Tendsto (OMA.S_mo_221247.arc W p) (𝓝 0) (𝓝 0) := by
      have := hA.continuousAt.tendsto
      rwa [h0] at this
    have hev : (F ∘ OMA.S_mo_221247.arc W p) =ᶠ[𝓝 0] fun _ => (0:ℂ) := by
      filter_upwards [hD p, ht.eventually hFD] with t h1 h2
      exact h2 h1
    have h2 : HasDerivAt (F ∘ OMA.S_mo_221247.arc W p) 0 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq hev
    have := hc.unique h2
    simpa using this
  have hc := hind (fun i => L (Pi.single i 1)) (by
    intro p
    rw [← key p]
    conv_rhs => rw [← Finset.univ_sum_single (W p 0)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (W p 0 i) : Fin g → ℂ) = W p 0 i • Pi.single i 1 by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul])
  ext1 v
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  simp only [ContinuousLinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (Pi.single i (v i) : Fin g → ℂ) = v i • Pi.single i 1 by
      rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul]
  have := congrFun hc i
  simp only [Pi.zero_apply] at this
  rw [this, mul_zero]
