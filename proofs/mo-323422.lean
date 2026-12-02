import OMAStatements.S_mo_323422

open Filter Topology
open OMA.S_mo_323422 (sol)

theorem OMA.solution : type_of% @OMA.S_mo_323422.main := by
  intro g b hb hg
  let a : ℝ → ℝ := fun y => 1 + 2 * y
  have hb' : 0 < a b := by dsimp [a]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h : a b ≤ a b * Real.exp (2 * t) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 2 * t)) hb'.le
    rw [sol, if_pos h, div_self hb'.ne']
    simp
  · intro x _ hxb
    have h : a x < a b := by dsimp [a]; linarith
    rw [sol, mul_zero, Real.exp_zero, mul_one, if_neg (not_le.mpr h)]
  · intro t x _ hx _ hsep
    have hx' : 0 < a x := by dsimp [a]; linarith
    let τ : ℝ → ℝ := fun y => t + Real.log (a y / a b) / 2
    have ha (y : ℝ) : HasDerivAt a 2 y := by
      simpa [a] using (((hasDerivAt_id' y).const_mul 2).const_add 1)
    have htime : ContinuousAt (fun s : ℝ => a x * Real.exp (2 * s)) t := by
      fun_prop
    have hspace : ContinuousAt (fun y : ℝ => a y * Real.exp (2 * t)) x :=
      (ha x).continuousAt.mul continuousAt_const
    have hsep' : a x * Real.exp (2 * t) ≠ a b := hsep
    obtain ⟨d, hdtime, hdspace⟩ :
        ∃ d : ℝ, HasDerivAt (fun s => sol g b s x) d t ∧
          HasDerivAt (fun y => a y * sol g b t y) d x := by
      rcases lt_or_gt_of_ne hsep' with h | h
      · refine ⟨0, (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_,
          (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_⟩
        · filter_upwards [htime.eventually_lt continuousAt_const h] with s hs
          rw [sol, if_neg (not_le.mpr hs)]
        · filter_upwards [hspace.eventually_lt continuousAt_const h] with y hy
          rw [sol, if_neg (not_le.mpr hy)]
          exact mul_zero _
      · have hτtime :
            HasDerivAt (fun s => s + Real.log (a x / a b) / 2) 1 t :=
          (hasDerivAt_id' t).add_const _
        have hτspace : HasDerivAt τ (1 / a x) x := by
          have hratio : a x / a b ≠ 0 := div_ne_zero hx'.ne' hb'.ne'
          have hlog := ((ha x).div_const (a b)).log hratio
          exact ((hlog.div_const 2).const_add t).congr_deriv (by
            field_simp [hx'.ne', hb'.ne'])
        have hg' := (hg (τ x)).hasDerivAt
        refine ⟨a b / a x * deriv g (τ x), ?_, ?_⟩
        · have hd : HasDerivAt
              (fun s => a b / a x * g (s + Real.log (a x / a b) / 2))
              (a b / a x * deriv g (τ x)) t := by
            simpa only [mul_one, Function.comp_def] using
              ((hg'.comp t hτtime).const_mul (a b / a x))
          apply hd.congr_of_eventuallyEq
          filter_upwards [continuousAt_const.eventually_lt htime h] with s hs
          rw [sol, if_pos hs.le]
        · have hd : HasDerivAt (fun y => a b * g (τ y))
              (a b / a x * deriv g (τ x)) x :=
            ((hg'.comp x hτspace).const_mul (a b)).congr_deriv (by ring)
          apply hd.congr_of_eventuallyEq
          filter_upwards [continuousAt_const.eventually_lt hspace h] with y hy
          have hy' : a y ≠ 0 := by
            intro hzero
            rw [hzero, zero_mul] at hy
            exact (lt_asymm hb' hy)
          rw [sol, if_pos hy.le]
          change a y * (a b / a y * g (τ y)) = a b * g (τ y)
          rw [← mul_assoc, mul_comm (a y), div_mul_cancel₀ _ hy']
    exact ⟨hdtime.differentiableAt, hdspace.differentiableAt,
      hdtime.deriv.trans hdspace.deriv.symm⟩
