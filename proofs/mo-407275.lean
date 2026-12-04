import OMAStatements.S_mo_407275
open OMA.S_mo_407275
open scoped Manifold ContDiff
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_407275.main := by
  intro C S _ _ _ _ _ _ h hdiff
  obtain ⟨x, hx⟩ := h
  obtain ⟨f⟩ := hdiff
  let a := extChartAt (𝓡∂ 4) x
  let b := extChartAt 𝓘(ℝ, Fin 2 → ℂ) (f x)
  let p := a x
  let q := b (f x)
  let R := Set.range (𝓡∂ 4)
  let F : EuclideanSpace ℝ (Fin 4) → (Fin 2 → ℂ) := b ∘ f ∘ a.symm
  let G : (Fin 2 → ℂ) → EuclideanSpace ℝ (Fin 4) := a ∘ f.symm ∘ b.symm
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0
  have hpa : a.symm p = x := a.left_inv (mem_extChartAt_source (I := 𝓡∂ 4) x)
  have hqb : b.symm q = f x :=
    b.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, Fin 2 → ℂ)) (f x))
  have hs : f.symm (f x) = x := f.symm_apply_apply x
  have hFp : F p = q := by
    change b (f (a.symm p)) = q
    rw [hpa]
  have hGq : G q = p := by
    change a (f.symm (b.symm q)) = p
    rw [hqb, hs]
  have hp0 : L p = 0 := by
    change p ∈ frontier R at hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hx
    exact hx.symm
  have hat : a.target ∈ 𝓝[R] p := extChartAt_target_mem_nhdsWithin x
  have hbt : b.target ∈ 𝓝 q := extChartAt_target_mem_nhds (I := 𝓘(ℝ, Fin 2 → ℂ)) (f x)
  have hap : p ∈ a.target := mem_extChartAt_target (I := 𝓡∂ 4) x
  have hbq : q ∈ b.target := mem_extChartAt_target (I := 𝓘(ℝ, Fin 2 → ℂ)) (f x)
  have ha : Tendsto a.symm (𝓝[R] p) (𝓝 x) := by
    have hc := ((continuousOn_extChartAt_symm (I := 𝓡∂ 4) x) p hap).mono_of_mem_nhdsWithin hat
    change Tendsto a.symm (𝓝[R] p) (𝓝 (a.symm p)) at hc
    rwa [hpa] at hc
  have hb : Tendsto b.symm (𝓝 q) (𝓝 (f x)) := by
    have hc := ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, Fin 2 → ℂ)) (f x)) q hbq).continuousAt hbt
    change Tendsto b.symm (𝓝 q) (𝓝 (b.symm q)) at hc
    rwa [hqb] at hc
  have hforward : ∀ᶠ u in 𝓝[R] p, f (a.symm u) ∈ b.source :=
    (f.continuous.continuousAt.tendsto.comp ha).eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin 2 → ℂ)) (f x))
  have hinverse : ∀ᶠ u in 𝓝 q, f.symm (b.symm u) ∈ a.source := by
    have hc : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
      simpa only [hs] using (f.symm.continuous.continuousAt (x := f x)).tendsto
    exact (hc.comp hb).eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 4) x)
  have hfd : DifferentiableWithinAt ℝ F R p :=
    ((contMDiffAt_iff.mp (f.contMDiff.contMDiffAt (x := x))).2).differentiableWithinAt (by simp)
  have hgd : DifferentiableAt ℝ G q := by
    have hc := (contMDiffAt_iff.mp (f.symm.contMDiff.contMDiffAt (x := f x))).2
    rw [hs, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hc
    exact hc.differentiableAt (by simp)
  have hmin : IsLocalMin (L ∘ G) q := by
    change ∀ᶠ u in 𝓝 q, L (G q) ≤ L (G u)
    rw [hGq, hp0]
    filter_upwards [hinverse] with u hu
    have hm : G u ∈ R :=
      extChartAt_target_subset_range x (a.map_source hu)
    change G u ∈ Set.range (𝓡∂ 4) at hm
    rw [range_modelWithCornersEuclideanHalfSpace] at hm
    exact hm
  have hzero : HasFDerivAt (L ∘ G) (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) q := by
    have hd := L.hasFDerivAt.comp q hgd.hasFDerivAt
    have hz := hmin.hasFDerivAt_eq_zero hd
    rwa [hz] at hd
  have hcomp : HasFDerivWithinAt ((L ∘ G) ∘ F) (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) R p := by
    have hh : HasFDerivAt (L ∘ G) (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (F p) := by simpa only [hFp] using hzero
    simpa only [ContinuousLinearMap.zero_comp] using hh.comp_hasFDerivWithinAt p hfd.hasFDerivWithinAt
  have heq : L =ᶠ[𝓝[R] p] ((L ∘ G) ∘ F) := by
    filter_upwards [hat, hforward] with u hu hfu
    change L u = L (a (f.symm (b.symm (b (f (a.symm u))))))
    rw [b.left_inv hfu, f.symm_apply_apply, a.right_inv hu]
  have hL : HasFDerivWithinAt L (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) R p :=
    hcomp.congr_of_eventuallyEq heq (by simp only [Function.comp_apply, hFp, hGq])
  have hp : p ∈ R := extChartAt_target_subset_range x hap
  have hlz : L = 0 := ((𝓡∂ 4).uniqueDiffOn p hp).eq L.hasFDerivAt.hasFDerivWithinAt hL
  have hh := DFunLike.congr_fun hlz (WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ)))
  simpa [L] using hh
