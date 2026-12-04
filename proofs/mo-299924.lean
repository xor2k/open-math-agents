import OMAStatements.S_mo_299924
open OMA.S_mo_299924
open scoped Manifold ContDiff
open Filter
open scoped Topology

lemma mo299924_chart_inverse
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (c : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ c.source)
    (hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : M => c z) x)
    (hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => c.symm z) (c x))
    (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => c.symm z) (c x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : M => c z) x v) = v := by
  have he : (fun z : M => c.symm (c z)) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with z hz
    exact c.left_inv hz
  have h := he.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
    ((fun z : E => c.symm z) ∘ (fun z : M => c z)) x = _ at h
  rw [mfderiv_comp x hs hc, mfderiv_id] at h
  exact DFunLike.congr_fun h v

theorem OMA.solution : type_of% @OMA.S_mo_299924.main := by
  intro E F A B _ _ _ _ _ _ _ _ _ _ _ _ X Y _ _ _ _ hsX hsY hiX hiY f hf x
  let iX : X → A := fun z => z.val
  let iY : Y → B := fun z => z.val
  let LX : E →L[ℝ] A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) iX x
  let LY : F →L[ℝ] B := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) iY (f x)
  let Lf : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
  let e : E ≃ₗ[ℝ] LinearMap.range LX.toLinearMap :=
    LinearEquiv.ofInjective LX.toLinearMap (hiX x)
  let D : LinearMap.range LX.toLinearMap →ₗ[ℝ] B :=
    (LY.comp Lf).toLinearMap.comp e.symm.toLinearMap
  refine ⟨LinearMap.range LX.toLinearMap, D, ?_⟩
  intro c d hcx hc0 hdy hd0 hcs hcis hds hdis
  have hc' : c.symm (0 : E) = x := by
    rw [← hc0]
    exact c.left_inv hcx
  have hd' : d.symm (0 : F) = f x := by
    rw [← hd0]
    exact d.left_inv hdy
  have hcT : (0 : E) ∈ c.target := hc0 ▸ c.map_source hcx
  have hdT : (0 : F) ∈ d.target := hd0 ▸ d.map_source hdy
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : X => c z) x :=
    (hcs.contMDiffAt (c.open_source.mem_nhds hcx)).mdifferentiableAt (by simp)
  have hci : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => c.symm z) 0 :=
    (hcis.contMDiffAt (c.open_target.mem_nhds hcT)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun z : Y => d z) (f x) :=
    (hds.contMDiffAt (d.open_source.mem_nhds hdy)).mdifferentiableAt (by simp)
  have hdi : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun z : F => d.symm z) 0 :=
    (hdis.contMDiffAt (d.open_target.mem_nhds hdT)).mdifferentiableAt (by simp)
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : X => c z) x
  let C' : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => c.symm z) 0
  let K : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun z : Y => d z) (f x)
  let K' : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun z : F => d.symm z) 0
  have hC (v : E) : C' (C v) = v := by
    have hh := mo299924_chart_inverse c hcx hc (hc0.symm ▸ hci) v
    rw [hc0] at hh
    exact hh
  have hK (v : F) : K' (K v) = v := by
    have hh := mo299924_chart_inverse d hdy hd (hd0.symm ▸ hdi) v
    rw [hd0] at hh
    exact hh
  have hxD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A) iX (c.symm (0 : E)) := by
    rw [hc']
    exact hsX.contMDiffAt.mdifferentiableAt (by simp)
  have hyD : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, B) iY (d.symm (0 : F)) := by
    rw [hd']
    exact hsY.contMDiffAt.mdifferentiableAt (by simp)
  have hfx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (c.symm (0 : E)) := by
    rw [hc']
    exact hf.contMDiffAt.mdifferentiableAt (by simp)
  have hdfx : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun z : Y => d z)
      (f (c.symm (0 : E))) := by
    rw [hc']
    exact hd
  have h1 : fderiv ℝ (fun z : E => (c.symm z : A)) 0 = LX.comp C' := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (iX ∘ (fun z : E => c.symm z)) 0 = _
    rw [mfderiv_comp (0 : E) hxD hci, hc']
    rfl
  have h2 : fderiv ℝ (fun z : F => (d.symm z : B)) 0 = LY.comp K' := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) (iY ∘ (fun z : F => d.symm z)) 0 = _
    rw [mfderiv_comp (0 : F) hyD hdi, hd']
    rfl
  have h3 : fderiv ℝ (fun z : E => d (f (c.symm z))) 0 = K.comp (Lf.comp C') := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F)
      ((fun z : Y => d z) ∘ (f ∘ (fun z : E => c.symm z))) 0 = _
    rw [mfderiv_comp (0 : E) hdfx (hfx.comp (0 : E) hci),
      mfderiv_comp (0 : E) hfx hci]
    simp only [Function.comp_apply]
    rw [hc']
    rfl
  rw [h1, h2, h3]
  simp only [ContinuousLinearMap.comp_apply, hK]
  have he (v : E) : (e v : A) = LX v := LinearEquiv.ofInjective_apply _ _
  have hD (v : LinearMap.range LX.toLinearMap) : D v = LY (Lf (e.symm v)) := rfl
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨e (C' v), ?_⟩
    simp only [he, hD, e.symm_apply_apply]
  · rintro ⟨v, rfl⟩
    refine ⟨C (e.symm v), ?_⟩
    change (LX (C' (C (e.symm v))), LY (Lf (C' (C (e.symm v))))) = ((v : A), D v)
    rw [hC, hD, ← he, e.apply_symm_apply]
