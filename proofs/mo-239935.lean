import OMAStatements.S_mo_239935
import Mathlib

open OMA.S_mo_239935

theorem OMA.solution : type_of% @OMA.S_mo_239935.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Orthogonal splitting, Pythagoras, and self-adjoint projections
    intro p q u v
    refine ⟨by simp [prodDot], by simp [prodDot], by simp [prodDot], by simp [prodDot]⟩
  · -- (2) Product energy additivity and geodesic decoupling
    intro p q a b g1 g2
    refine ⟨fun v1 v2 h1 h2 => ?_, fun t ⟨hg1, hg2⟩ i j => by rw [(hg1 i).deriv, (hg2 j).deriv]; norm_num⟩
    exact intervalIntegral.integral_add
      (h1.intervalIntegrable (μ := MeasureTheory.volume))
      (h2.intervalIntegrable (μ := MeasureTheory.volume))
  · -- (3) Linear isometry preserving W and T⁻¹(W) preserves W⊥
    intro E _ _ T W _ hinv v hv w hw
    rw [show inner ℝ w (T v) = inner ℝ (T.symm w) v by
      rw [← T.inner_map_map (T.symm w) v, T.apply_symm_apply]]
    exact hv (T.symm w) (hinv w hw)
  · -- (4) Additive product Laplacian splitting
    intro f1 f2 x y _ _
    have hd1 : deriv (fun s : ℝ => f1 s + f2 y) = fun s : ℝ => deriv f1 s :=
      funext fun s => deriv_add_const (f2 y)
    have hd2 : deriv (fun s : ℝ => f1 x + f2 s) = fun s : ℝ => deriv f2 s :=
      funext fun s => deriv_const_add (f1 x)
    rw [hd1, hd2]
