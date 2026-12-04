import OMAStatements.S_mo_375223

open OMA.S_mo_375223
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Interval

lemma constant_of_ae_deriv_zero_375223 {g : ℝ → ℝ} {K : NNReal}
    (hK : LipschitzWith K g) (hg : ∀ᵐ x ∂volume, deriv g x = 0)
    (a b : ℝ) : g b = g a := by
  have hFTC : (∫ x in a..b, deriv g x) = g b - g a := by
    have hAC : AbsolutelyContinuousOnInterval g a b := by exact?
    apply?
  rw [intervalIntegral.integral_congr_ae (g := fun _ : ℝ => (0 : ℝ))] at hFTC
  · simpa [sub_eq_zero, eq_comm] using hFTC
  · filter_upwards [hg] with x hx using fun _ => hx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375223.main) := by
  intro h
  let E : Set ℝ := Iio 0 ∪ Ioi 1
  let f : ℝ → ℝ := fun x => if x < 0 then 0 else 1
  have hE : IsOpen E := isOpen_Iio.union isOpen_Ioi
  have hL : LipschitzOnWith 1 f E := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · change x < 0 at hx
      change y < 0 at hy
      simp [f, hx, hy]
    · change x < 0 at hx
      change 1 < y at hy
      have hy' : ¬ y < 0 := by linarith
      simp [f, hx, hy', Real.dist_eq, abs_of_nonpos (show x - y ≤ 0 by linarith)]
      linarith
    · change 1 < x at hx
      change y < 0 at hy
      have hx' : ¬ x < 0 := by linarith
      simp [f, hx', hy, Real.dist_eq, abs_of_nonneg (show 0 ≤ x - y by linarith)]
      linarith
    · change 1 < x at hx
      change 1 < y at hy
      have hx' : ¬ x < 0 := by linarith
      have hy' : ¬ y < 0 := by linarith
      simp [f, hx', hy']
  have hd : ∀ᵐ x ∂volume.restrict E, |deriv f x| ≤ 0 := by
    rw [ae_restrict_iff' hE.measurableSet]
    filter_upwards [] with x hx
    have hz : HasDerivAt f 0 x := by
      rcases hx with hx | hx
      · change x < 0 at hx
        apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact if_pos hy
      · change 1 < x at hx
        apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hx] with y hy
        change 1 < y at hy
        exact if_neg (by linarith)
    simp [hz.deriv]
  obtain ⟨g, K, hK, heq, hg⟩ := h E f 1 0 hE hL le_rfl hd
  have hg' : ∀ᵐ x ∂volume, deriv g x = 0 := by
    filter_upwards [hg] with x hx
    exact abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
  have hl : g (-1) = 0 := by
    rw [heq (show (-1 : ℝ) ∈ E from Or.inl (by norm_num))]
    norm_num [f]
  have hr : g 2 = 1 := by
    rw [heq (show (2 : ℝ) ∈ E from Or.inr (by norm_num))]
    norm_num [f]
  have hc := constant_of_ae_deriv_zero_375223 hK hg' (-1) 2
  rw [hl, hr] at hc
  norm_num at hc
