import OMAStatements.S_mo_350163

open OMA.S_mo_350163

namespace OMA.H350163

lemma between (c s t u : ℝ) (h : (s ≤ t ∧ t ≤ u) ∨ (u ≤ t ∧ t ≤ s)) :
    min (c*s) (c*u) ≤ c*t ∧ c*t ≤ max (c*s) (c*u) := by
  rcases le_total 0 c with hc | hc <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals constructor
  all_goals first
    | exact min_le_of_left_le (by nlinarith)
    | exact min_le_of_right_le (by nlinarith)
    | exact le_max_of_le_left (by nlinarith)
    | exact le_max_of_le_right (by nlinarith)

lemma pow_between (L U x p : ℝ) (hL : 0 < L) (hx1 : L ≤ x) (hx2 : x ≤ U) :
    (L^p ≤ x^p ∧ x^p ≤ U^p) ∨ (U^p ≤ x^p ∧ x^p ≤ L^p) := by
  rcases le_total 0 p with hp | hp
  · left; exact ⟨Real.rpow_le_rpow hL.le hx1 hp, Real.rpow_le_rpow (by linarith) hx2 hp⟩
  · right; exact ⟨Real.rpow_le_rpow_of_nonpos (by linarith) hx2 hp, Real.rpow_le_rpow_of_nonpos hL hx1 hp⟩

lemma term_bounds (a k : Fin 4 → ℝ) (L U x : ℝ) (hL : 0 < L) (hx1 : L ≤ x) (hx2 : x ≤ U) (i : Fin 4) :
    min (term a k i L) (term a k i U) ≤ term a k i x ∧ term a k i x ≤ max (term a k i L) (term a k i U) := by
  unfold term
  exact between _ _ _ _ (pow_between L U x _ hL hx1 hx2)

lemma hasDeriv (a k : Fin 4 → ℝ) (e x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => value a k e y) (∑ i, term a k i x) x := by
  unfold value term
  have : ∀ i ∈ (Finset.univ : Finset (Fin 4)), HasDerivAt (fun y => a i * y ^ k i) (a i * k i * x ^ (k i - 1)) x := by
    intro i _
    have := (Real.hasDerivAt_rpow_const (p := k i) (Or.inl hx.ne')).const_mul (a i)
    simpa [mul_assoc] using this
  exact (HasDerivAt.fun_sum this).add_const e

lemma clamp (L U w r : ℝ) (hr1 : L ≤ r) (hr2 : r ≤ U) : |max L (min U w) - r| ≤ |w - r| := by
  rcases le_total U w with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h]
    rcases le_total L w with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

end OMA.H350163

open OMA.H350163 in
theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  intro a k e L U q hL hLU hq0 hq1 hvL hvU hmin hmax
  set g := fun y => y - value a k e y with hg
  have hS : ∀ y ∈ Set.Icc L U, 0 < y := fun y hy => lt_of_lt_of_le hL hy.1
  have hgd : ∀ y ∈ Set.Icc L U, HasDerivWithinAt g (1 - ∑ i, term a k i y) (Set.Icc L U) y := by
    intro y hy
    exact ((hasDerivAt_id y).sub (hasDeriv a k e y (hS y hy))).hasDerivWithinAt
  have hgb : ∀ y ∈ Set.Icc L U, ‖1 - ∑ i, term a k i y‖ ≤ q := by
    intro y hy
    have h1 : ∑ i, min (term a k i L) (term a k i U) ≤ ∑ i, term a k i y :=
      Finset.sum_le_sum fun i _ => (term_bounds a k L U y hL hy.1 hy.2 i).1
    have h2 : ∑ i, term a k i y ≤ ∑ i, max (term a k i L) (term a k i U) :=
      Finset.sum_le_sum fun i _ => (term_bounds a k L U y hL hy.1 hy.2 i).2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hlip : ∀ x ∈ Set.Icc L U, ∀ y ∈ Set.Icc L U, |g y - g x| ≤ q * |y - x| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb (convex_Icc L U) hx hy
    simpa only [Real.norm_eq_abs] using this
  have hcont : ContinuousOn (fun y => value a k e y) (Set.Icc L U) := fun y hy =>
    (hasDeriv a k e y (hS y hy)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hLU hcont ⟨hvL, hvU⟩
  have hgr : g r = r := by simp [g, hr0]
  refine ⟨r, hr, hr0, ?_, ?_⟩
  · intro y hy hy0
    have := hlip r hr y hy
    have hgy : g y = y := by simp [g, hy0]
    rw [hgy, hgr] at this
    have h0 : |y - r| = 0 := by
      have := abs_nonneg (y - r)
      nlinarith
    have := abs_eq_zero.mp h0
    linarith
  · intro x hx n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set z := (step a k e L U)^[n] x
      have hz := ih.1
      refine ⟨⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩, ?_⟩
      have h1 : |step a k e L U z - r| ≤ |g z - r| := clamp L U _ r hr.1 hr.2
      have h2 := hlip r hr z hz
      rw [hgr] at h2
      have h3 : q * |z - r| ≤ q * (q ^ n * |x - r|) := mul_le_mul_of_nonneg_left ih.2 hq0
      rw [pow_succ]
      nlinarith
