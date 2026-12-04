import OMAStatements.S_mo_383283

open OMA.S_mo_383283
open Set Filter

lemma OMA.mo383283_map_interpolation
    {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (i : F →L[ℂ] E) (j : F' →L[ℂ] E')
    (A : E →L[ℂ] E') (B : F →L[ℂ] F')
    (hcomm : ∀ y, A (i y) = j (B y)) {θ : ℝ} {x : E}
    (hx : x ∈ interpolation i θ) : A x ∈ interpolation j θ := by
  unfold interpolation at hx ⊢
  rcases hx with ⟨f, g, hfc, hfd, ⟨C, hC, hfC⟩, hgc, ⟨D, hD, hgD⟩,
    hfg, hf0, hg0, hfx⟩
  refine ⟨fun z => A (f z), fun t => B (g t), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact A.continuous.comp_continuousOn hfc
  · exact A.differentiable.comp_differentiableOn hfd
  · refine ⟨‖A‖ * C, mul_nonneg (norm_nonneg A) hC, ?_⟩
    intro z hz
    exact (A.le_opNorm (f z)).trans
      (mul_le_mul_of_nonneg_left (hfC z hz) (norm_nonneg A))
  · exact B.continuous.comp hgc
  · refine ⟨‖B‖ * D, mul_nonneg (norm_nonneg B) hD, ?_⟩
    intro t
    exact (B.le_opNorm (g t)).trans
      (mul_le_mul_of_nonneg_left (hgD t) (norm_nonneg B))
  · intro t
    change A (f (1 + (t : ℂ) * Complex.I)) = j (B (g t))
    rw [hfg t, hcomm]
  · have hA : Tendsto (fun y : E => A y) (nhds 0) (nhds (A 0)) :=
      A.continuous.continuousAt
    simpa only [Function.comp_def, map_zero] using hA.comp hf0
  · have hB : Tendsto (fun y : F => B y) (nhds 0) (nhds (B 0)) :=
      B.continuous.continuousAt
    simpa only [Function.comp_def, map_zero] using hB.comp hg0
  · exact congrArg (fun y => A y) hfx

theorem OMA.solution : type_of% @OMA.S_mo_383283.main := by
  intro E F _ _ _ _ _ _ i _ X P Q hP hPX hcomm θ _ _
  apply Set.ext
  intro x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.property, ?_⟩
    exact OMA.mo383283_map_interpolation (intersectionInclusion i X) i
      X.subtypeL (X.comap i.toLinearMap).subtypeL (fun y => rfl) hu
  · rintro ⟨hxX, hx⟩
    have hQ : ∀ y, Q y ∈ X.comap i.toLinearMap := by
      intro y
      change i (Q y) ∈ X
      rw [← hcomm y]
      exact hP (i y)
    let A : E →L[ℂ] X := P.codRestrict X hP
    let B : F →L[ℂ] X.comap i.toLinearMap := Q.codRestrict (X.comap i.toLinearMap) hQ
    have hAB : ∀ y, A (i y) = intersectionInclusion i X (B y) := by
      intro y
      apply Subtype.ext
      change P (i y) = i (Q y)
      exact hcomm y
    refine ⟨A x, OMA.mo383283_map_interpolation i (intersectionInclusion i X) A B hAB hx, ?_⟩
    change P x = x
    exact hPX x hxX
