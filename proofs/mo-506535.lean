import OMAStatements.S_mo_506535

open Filter Asymptotics
open scoped Topology BigOperators

/-- The point obtained from `a` by taking the first `k` coordinates from `x`. -/
private def replaceFirst {n : ℕ} (a x : Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val < k then x i else a i

private theorem update_replaceFirst {n : ℕ} (a x : Fin n → ℝ) (i : Fin n) :
    Function.update (replaceFirst a x i.val) i (x i) = replaceFirst a x (i.val + 1) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [replaceFirst]
  · have hval : j.val ≠ i.val := fun e ↦ h (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    rw [Function.update_of_ne h]
    simp [replaceFirst, hlt]

private theorem replaceFirst_telescope {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (a x : Fin n → ℝ) :
    (∑ i : Fin n, (f (replaceFirst a x (i.val + 1)) - f (replaceFirst a x i.val))) = f x - f a := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (replaceFirst a x (k + 1)) - f (replaceFirst a x k)),
    Finset.sum_range_sub (fun k ↦ f (replaceFirst a x k))]
  have hzero : replaceFirst a x 0 = a := by
    funext j
    simp [replaceFirst]
  have hfull : replaceFirst a x n = x := by
    funext j
    simp [replaceFirst, j.isLt]
  rw [hzero, hfull]

theorem OMA.solution : type_of% @OMA.S_mo_506535.main := by
  intro n m U f a hU ha hd hc
  let d (i : Fin n) (x : Fin n → ℝ) :=
    deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (d i a)
  let e (i : Fin n) (x : Fin n → ℝ) :=
    f (replaceFirst a x (i.val + 1)) - f (replaceFirst a x i.val) - (x i - a i) • d i a
  refine ⟨L, hasFDerivAt_iff_isLittleO.mpr ?_⟩
  -- Each coordinate change has a remainder of order `o(‖x - a‖)` by the mean value bound.
  have he (i : Fin n) : e i =o[𝓝 a] (fun x ↦ x - a) := by
    rw [isLittleO_iff]
    intro ε hε
    have hclose : ∀ᶠ y in 𝓝 a, d i y ∈ Metric.ball (d i a) ε :=
      (hc i).eventually (Metric.ball_mem_nhds _ hε)
    have hnear : ∀ᶠ y in 𝓝 a, y ∈ U ∧ d i y ∈ Metric.ball (d i a) ε := by
      filter_upwards [hU.mem_nhds ha, hclose] with y hyU hyε using ⟨hyU, hyε⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
    filter_upwards [Metric.ball_mem_nhds a hδ] with x hx
    have hxnorm : ‖x - a‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxcoord : ‖x i - a i‖ ≤ ‖x - a‖ := norm_le_pi_norm (x - a) i
    let p := replaceFirst a x i.val
    let y (t : ℝ) := Function.update p i t
    have hy (t : ℝ) (ht : t ∈ Metric.ball (a i) δ) : y t ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
      intro j
      change ‖y t j - a j‖ < δ
      by_cases hj : j = i
      · subst j
        simpa [y, Metric.mem_ball, dist_eq_norm] using ht
      · rw [show y t j = p j from Function.update_of_ne hj t p]
        change ‖(if j.val < i.val then x j else a j) - a j‖ < δ
        split
        · exact (norm_le_pi_norm (x - a) j).trans_lt hxnorm
        · simpa using hδ
    let g (t : ℝ) := f (y t) - t • d i a
    have hg (t : ℝ) (ht : t ∈ Metric.ball (a i) δ) :
        HasDerivWithinAt g (d i (y t) - d i a) (Metric.ball (a i) δ) t := by
      have hf : HasDerivAt (fun s : ℝ ↦ f (y s)) (d i (y t)) t := by
        simpa only [d, y, Function.update_self, Function.update_idem] using
          (hd (y t) (hball _ (hy t ht)).1 i).hasDerivAt
      have hgAt : HasDerivAt g (d i (y t) - d i a) t := by
        change HasDerivAt ((fun s : ℝ ↦ f (y s)) - (fun s : ℝ ↦ s • d i a)) _ _
        simpa using hf.sub ((hasDerivAt_id t).smul_const (d i a))
      exact hgAt.hasDerivWithinAt
    have hb (t : ℝ) (ht : t ∈ Metric.ball (a i) δ) :
        ‖d i (y t) - d i a‖ ≤ ε := by
      have ht' := (hball _ (hy t ht)).2
      rw [Metric.mem_ball, dist_eq_norm] at ht'
      exact ht'.le
    have hend : x i ∈ Metric.ball (a i) δ :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hxcoord.trans_lt hxnorm)
    have hmv := (convex_ball (a i) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg hb (Metric.mem_ball_self hδ) hend
    have hstart : y (a i) = p := by
      have hp : p i = a i := by simp [p, replaceFirst]
      rw [← hp]
      exact Function.update_eq_self i p
    have herr : g (x i) - g (a i) = e i x := by
      dsimp only [g, e]
      rw [hstart, show y (x i) = replaceFirst a x (i.val + 1) from update_replaceFirst a x i,
        sub_smul]
      abel
    rw [herr] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hxcoord hε.le)
  have hsum : (fun x ↦ ∑ i : Fin n, e i x) =o[𝓝 a] (fun x ↦ x - a) :=
    IsLittleO.fun_sum (s := Finset.univ) (A := e) (fun i _ ↦ he i)
  have herror : (fun x ↦ ∑ i : Fin n, e i x) =
      fun x ↦ f x - f a - L (x - a) := by
    funext x
    dsimp only [e, L]
    rw [Finset.sum_sub_distrib, replaceFirst_telescope, sum_apply]
    rfl
  rwa [herror] at hsum
