import OMAStatements.S_mo_304136

open scoped BigOperators
open Filter
open OMA.S_mo_304136

/-- Only the diagonal term survives on a coordinate axis
(adapted from `sum_single` in arxiv-2303.05626.lean). -/
private lemma landscape_single {n : ℕ} (a : Fin n → Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) (t : ℝ) :
    landscape a s (Pi.single i t) = (if s i then 1 else -1) * t * t := by
  unfold landscape
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private lemma landscape_hasFDerivAt_zero {n : ℕ} (a : Fin n → Fin n → ℝ)
    (s : Fin n → Bool) :
    HasFDerivAt (𝕜 := ℝ) (landscape a s) 0 0 := by
  let c (i j : Fin n) : ℝ :=
    if i = j then (if s i then 1 else -1) else a i j
  have hterm (i j : Fin n) :
      HasFDerivAt (𝕜 := ℝ) (fun x : Fin n → ℝ => c i j * x i * x j) 0 0 := by
    have h := ((hasFDerivAt_const (𝕜 := ℝ) (c i j) (0 : Fin n → ℝ)).fun_mul
      (hasFDerivAt_apply i (0 : Fin n → ℝ))).fun_mul (hasFDerivAt_apply j (0 : Fin n → ℝ))
    simpa only [Pi.zero_apply, zero_smul, mul_zero, zero_add] using h
  have hrow (i : Fin n) :
      HasFDerivAt (𝕜 := ℝ) (fun x : Fin n → ℝ => ∑ j, c i j * x i * x j) 0 0 := by
    simpa only [Finset.sum_const_zero] using
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm i j)
  change HasFDerivAt (𝕜 := ℝ)
    (fun x : Fin n → ℝ => ∑ i, ∑ j, c i j * x i * x j) 0 0
  simpa only [Finset.sum_const_zero] using
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hrow i)

private lemma sign_of_localMin {n : ℕ} (a : Fin n → Fin n → ℝ)
    (s : Fin n → Bool) (h : IsLocalMin (landscape a s) 0) (i : Fin n) :
    s i = true := by
  cases hsign : s i with
  | true => rfl
  | false =>
    let axis : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.single ℝ (fun _ => ℝ) i
    have haxis : IsLocalMin (landscape a s) (axis 0) := by simpa only [map_zero] using h
    have hmin := haxis.comp_continuous axis.continuous.continuousAt
    have hvalues (t : ℝ) : (landscape a s ∘ axis) t = -1 * t * t := by
      change landscape a s (Pi.single i t) = _
      simp [landscape_single, hsign]
    change ∀ᶠ t in nhds (0 : ℝ),
      (landscape a s ∘ axis) 0 ≤ (landscape a s ∘ axis) t at hmin
    simp only [hvalues, mul_zero] at hmin
    obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hmin
    have ht : 0 < ε / 2 := half_pos hε
    have hdist : dist (ε / 2) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      exact half_lt_self hε
    have hneg : -1 * (ε / 2) * (ε / 2) < 0 := by
      nlinarith
    exact (hneg.not_ge (hnear hdist)).elim

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨fun s => landscape_hasFDerivAt_zero (a s) s, ?_, ?_⟩
  · rw [Set.ncard_le_one]
    intro s hs t ht
    funext i
    exact (sign_of_localMin (a s) s hs i).trans (sign_of_localMin (a t) t ht i).symm
  · simp
