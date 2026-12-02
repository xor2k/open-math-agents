import OMAStatements.S_arxiv_2611_05527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hconv x y
  intro H
  have hd : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Differentiable ℝ f →
      OMA.S_arxiv_2611_05527.divergence f y x = f y - f x - fderiv ℝ f x (y - x) := fun _ _ => rfl
  have hHd : fderiv ℝ H x = fderiv ℝ F x + fderiv ℝ G x + L := by
    have h1 : HasFDerivAt H (fderiv ℝ F x + fderiv ℝ G x + L) x :=
      (((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c))
    exact h1.fderiv
  have hdG : 0 ≤ OMA.S_arxiv_2611_05527.divergence G y x := by
    let φ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := AffineMap.lineMap x y
    have hgc : ConvexOn ℝ Set.univ (G ∘ φ) := hconv.comp_affineMap φ
    have hφ : ∀ t : ℝ, φ t = x + t • (y - x) := by
      intro t; simp [φ, AffineMap.lineMap_apply, add_comm]
    have hφd : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (y - x)).const_add x
    have hx0 : x + (0:ℝ) • (y - x) = x := by simp
    have hGd : HasDerivAt (fun t : ℝ => G (x + t • (y - x))) (fderiv ℝ G x (y - x)) 0 := by
      have h := (hG x).hasFDerivAt
      rw [← hx0] at h
      have := h.comp_hasDerivAt (0:ℝ) hφd
      rw [hx0] at this
      exact this
    have hfun : (G ∘ φ) = fun t : ℝ => G (x + t • (y - x)) := by
      funext t; simp [hφ]
    rw [hfun] at hgc
    have := hgc.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_lt_one hGd
    simp [slope_def_field] at this
    simp only [OMA.S_arxiv_2611_05527.divergence]
    rw [map_sub]
    linarith
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_arxiv_2611_05527.divergence, hHd, H]
    simp
    ring
  · have : OMA.S_arxiv_2611_05527.divergence H y x = OMA.S_arxiv_2611_05527.divergence F y x + OMA.S_arxiv_2611_05527.divergence G y x := by
      simp only [OMA.S_arxiv_2611_05527.divergence, hHd, H]
      simp
      ring
    linarith
