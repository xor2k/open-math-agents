import OMAStatements.S_mo_302356

open OMA.S_mo_302356
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : TestFunction := ⟨b, b.contDiff, b.hasCompactSupport⟩
  have hf (x : ℝ) : 0 ≤ f.val x := b.nonneg
  have hf0 : f.val 0 = 1 := by
    exact b.one_of_mem_closedBall (by simp [b])
  let u := (P (P f)).val
  have hu : ContDiff ℝ ∞ u := (P (P f)).property.1
  have hus : HasCompactSupport u := (P (P f)).property.2
  have hdu : Differentiable ℝ (deriv u) := by
    have hs : ContDiff ℝ (1 + 1) u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (contDiff_succ_iff_deriv.mp hs).2.2.differentiable (by simp)
  let g (x : ℝ) := Real.exp x * (u x - deriv u x)
  have hg (x : ℝ) : HasDerivAt g (Real.exp x * f.val x) x := by
    have hu1 : HasDerivAt u (deriv u x) x :=
      ((hu.differentiable (by simp)) x).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
      (hdu x).hasDerivAt
    have hh : HasDerivAt g
        (Real.exp x * (u x - deriv u x) +
          Real.exp x * (deriv u x - deriv (deriv u) x)) x :=
      (Real.hasDerivAt_exp x).mul (hu1.sub hu2)
    have hfx : u x - deriv (deriv u) x = f.val x := hP f x
    have he : Real.exp x * (u x - deriv u x) +
        Real.exp x * (deriv u x - deriv (deriv u) x) =
        Real.exp x * (u x - deriv (deriv u) x) := by ring
    rw [he, hfx] at hh
    exact hh
  have hgs : HasCompactSupport g := by
    exact (hus.sub hus.deriv).mul_left
  have hm : Monotone g := by
    apply monotone_of_deriv_nonneg
    · exact fun x => (hg x).differentiableAt
    · intro x
      rw [(hg x).deriv]
      exact mul_nonneg (Real.exp_pos x).le (hf x)
  obtain ⟨a, ha⟩ := hgs.bddBelow
  obtain ⟨c, hc⟩ := hgs.bddAbove
  have hz : g = 0 := by
    funext x
    have hleft : g (min a x - 1) = 0 := by
      by_contra hn
      have hh := ha (subset_tsupport g hn)
      linarith [min_le_left a x]
    have hright : g (max c x + 1) = 0 := by
      by_contra hn
      have hh := hc (subset_tsupport g hn)
      linarith [le_max_left c x]
    change g x = 0
    exact le_antisymm (hright ▸ hm (by linarith [le_max_right c x]))
      (hleft ▸ hm (by linarith [min_le_right a x]))
  have hzero := (hg 0).deriv
  rw [hz, hf0] at hzero
  norm_num at hzero
