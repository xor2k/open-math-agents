import OMAStatements.S_mo_304136

namespace OMA.Helper304136
open OMA.S_mo_304136

lemma val_single {n : ℕ} (a : Fin n → Fin n → ℝ) (s : Fin n → Bool) (i : Fin n) (c : ℝ) :
    landscape a s (Pi.single i c) = (if s i then 1 else -1) * c * c := by
  unfold landscape
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

lemma all_true {n : ℕ} (a : Fin n → Fin n → ℝ) (s : Fin n → Bool)
    (h : IsLocalMin (landscape a s) 0) : s = fun _ => true := by
  funext i
  by_contra hne
  have hf : s i = false := by simpa using hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hx : dist (Pi.single i (ε/2) : Fin n → ℝ) 0 < ε := by
    rw [dist_zero_right, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have := hball hx
  rw [val_single, hf] at this
  have h0 : landscape a s 0 = 0 := by simp [landscape]
  rw [h0] at this
  simp at this
  nlinarith

end OMA.Helper304136

open OMA.S_mo_304136 in
theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have h : ∀ i j (c : ℝ), HasFDerivAt (fun x : Fin n → ℝ => c * x i * x j)
        (0 : (Fin n → ℝ) →L[ℝ] ℝ) 0 := by
      intro i j c
      have hi := hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ)
      have hj := hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin n → ℝ)
      have := ((hasFDerivAt_const c (0 : Fin n → ℝ)).mul hi).mul hj
      exact this.congr_fderiv (by simp)
    have := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        h i j (if i = j then (if s i then 1 else -1) else a s i j)))
    have e : landscape (a s) s = fun y => ∑ i, ∑ j,
        (if i = j then (if s i then 1 else -1) else a s i j) * y i * y j := rfl
    rw [e]
    exact this.congr_fderiv (by simp)
  · rw [Set.ncard_le_one]
    intro x hx y hy
    rw [OMA.Helper304136.all_true _ _ hx, OMA.Helper304136.all_true _ _ hy]
  · simp
