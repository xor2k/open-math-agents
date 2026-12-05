import OMAStatements.S_mo_295569

open scoped Manifold ContDiff

/-- The cubic parametrization of a line is a topological embedding whose differential at
zero vanishes. Taking the closed subset to be the entire domain forces the parametrization. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295569.main) := by
  intro h
  let F := ℝ × (ℝ × ℝ)
  let cube : ℝ → ℝ := fun x => x ^ 3
  let f : ℝ → F := fun x => (cube x, 0)
  have hdim : 2 * Module.finrank ℝ ℝ < Module.finrank ℝ F := by
    simp [F, Module.finrank_prod]
  have hcube : ContDiff ℝ ∞ cube := contDiff_id.pow 3
  have hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, F)) ∞ f :=
    contMDiff_iff_contDiff.mpr (hcube.prodMk contDiff_const)
  have hmono : StrictMono cube := (show Odd (3 : ℕ) by decide).strictMono_pow
  have hcubeEmb : Topology.IsEmbedding cube :=
    hmono.isEmbedding_of_ordConnected
      (isPreconnected_range hcube.continuous).ordConnected
  have hfEmb : Topology.IsEmbedding (fun x : (Set.univ : Set ℝ) => f x) :=
    (isEmbedding_prodMkLeft (0 : ℝ × ℝ)).comp
      (hcubeEmb.comp Topology.IsEmbedding.subtypeVal)
  obtain ⟨g, -, -, hgInj, hagree, -⟩ := h ℝ F ℝ F hdim Set.univ isClosed_univ f hf hfEmb
  have hgf : g = f := funext fun x => hagree (Set.mem_univ x)
  subst g
  have hcubeDeriv : HasFDerivAt cube (0 : ℝ →L[ℝ] ℝ) 0 := by
    have hd : HasDerivAt cube 0 0 := by
      simpa [cube] using (hasDerivAt_pow 3 (0 : ℝ))
    simpa using hd.hasFDerivAt
  have hfDeriv : HasFDerivAt f (0 : ℝ →L[ℝ] F) 0 := by
    have hzero : (0 : ℝ →L[ℝ] F) = (0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] (ℝ × ℝ)) := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [hzero]
    exact hcubeDeriv.prodMk (hasFDerivAt_const (0 : ℝ × ℝ) (0 : ℝ))
  have hz := hgInj (0 : ℝ)
  rw [mfderiv_eq_fderiv, hfDeriv.fderiv] at hz
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (hz (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
