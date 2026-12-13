import OMAStatements.S_mo_141467
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open Set
open scoped Topology ContDiff

namespace OMA.Mo141467Aux

private theorem kernel_zero (y : ℝ → ℝ) (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (heq : ∀ x : ℝ, x * deriv y x + (1 / 2 : ℝ) * y x = 0) :
    ∀ x, y x = 0 := by
  have hd := hy.differentiable (by simp)
  have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => t * y t ^ 2) 0 x := by
    have hz : 1 * y x ^ 2 + x * (2 * y x ^ (2 - 1) * deriv y x) = 0 := by
      linear_combination 2 * y x * heq x
    rw [← hz]
    exact (hasDerivAt_id x).mul ((hd x).hasDerivAt.pow 2)
  intro x
  have hz : x * y x ^ 2 = 0 := by
    simpa using is_const_of_deriv_eq_zero
      (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) x 0
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using heq 0
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hx)

private theorem weighted_derivative {f g : ℝ → ℝ} (hd : Differentiable ℝ g)
    (heq : ∀ x : ℝ, -(x * deriv g x + (1 / 2 : ℝ) * g x) = f x)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * g t) (-(2 * f x) / (2 * Real.sqrt x)) x := by
  have hn : 2 * Real.sqrt x ≠ 0 := by positivity
  suffices he :
      -(2 * f x) / (2 * Real.sqrt x) = 1 / (2 * Real.sqrt x) * g x +
        Real.sqrt x * deriv g x by
    rw [he]
    exact (Real.hasDerivAt_sqrt hx.ne').mul (hd x).hasDerivAt
  apply (div_eq_iff hn).2
  rw [add_mul]
  have h₁ : 1 / (2 * Real.sqrt x) * g x * (2 * Real.sqrt x) = g x := by
    field_simp
  have h₂ : Real.sqrt x * deriv g x * (2 * Real.sqrt x) =
      2 * x * deriv g x := by
    calc
      _ = 2 * Real.sqrt x ^ 2 * deriv g x := by ring
      _ = _ := by rw [Real.sq_sqrt hx.le]
  rw [h₁, h₂]
  linarith [heq x]

end OMA.Mo141467Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141467.main) := by
  intro h
  obtain ⟨f, _, hfcompact, hfsmooth, hfrange, hfone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 3 / 2 by norm_num))
  obtain ⟨g, hgsmooth, hgcompact, hgeq⟩ :=
    h OMA.Mo141467Aux.kernel_zero f hfsmooth hfcompact
  let u : ℝ → ℝ := fun t => Real.sqrt t * g t
  have hu (x : ℝ) (hx : 0 < x) :
      HasDerivAt u (-(2 * f x) / (2 * Real.sqrt x)) x :=
    OMA.Mo141467Aux.weighted_derivative (hgsmooth.differentiable (by simp)) hgeq hx
  have hanti : AntitoneOn u (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (Real.continuous_sqrt.mul hgsmooth.continuous).continuousOn
    · rw [interior_Ici]
      intro x hx
      exact (hu x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      change deriv u x ≤ 0
      rw [(hu x hx).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by norm_num) (hfrange (mem_range_self x)).1)) (by positivity)
  obtain ⟨a, ha⟩ := hgcompact.bddAbove
  let b : ℝ := max a 1 + 1
  have hb : 1 < b := by
    dsimp [b]
    linarith [le_max_right a (1 : ℝ)]
  have hgb : g b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hab := ha hm
    dsimp [b] at hab
    linarith [le_max_left a (1 : ℝ)]
  have hu0 : u 0 = 0 := by simp [u]
  have hub : u b = 0 := by simp [u, hgb]
  have hlocal : u =ᶠ[𝓝 1] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) hb] with x hx
    have hlo := hanti (show x ∈ Ici (0 : ℝ) from hx.1.le)
      (show b ∈ Ici (0 : ℝ) from (zero_lt_one.trans hb).le) hx.2.le
    have hhi := hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      (show x ∈ Ici (0 : ℝ) from hx.1.le) hx.1.le
    rw [hub] at hlo
    rw [hu0] at hhi
    exact le_antisymm hhi hlo
  have hzero : deriv u 1 = 0 := by simpa using hlocal.deriv_eq
  rw [(hu 1 zero_lt_one).deriv, hfone, Real.sqrt_one] at hzero
  norm_num at hzero
