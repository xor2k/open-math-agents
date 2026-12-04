import OMAStatements.S_mo_464331

open OMA.S_mo_464331
open Set Topology Filter
open scoped ContDiff

namespace OMA.Mo464331

def coord (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

noncomputable def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

noncomputable def liftPlane : Plane →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (axis 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (axis 1)

lemma coord_axis (i j : Fin 3) : coord i (axis j) = if i = j then 1 else 0 := by
  simp [coord, axis, EuclideanSpace.single, PiLp.single_apply]

@[simp] lemma lift_zero (p : Plane) : coord 0 (liftPlane p) = p.1 := by
  norm_num [liftPlane, coord_axis]

@[simp] lemma lift_one (p : Plane) : coord 1 (liftPlane p) = p.2 := by
  norm_num [liftPlane, coord_axis]

@[simp] lemma lift_two (p : Plane) : coord 2 (liftPlane p) = 0 := by
  have h₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₁ : (2 : Fin 3) ≠ 1 := by decide
  simp [liftPlane, coord_axis, h₀, h₁]

lemma coord_ext (p q : Space) (h : ∀ i, coord i p = coord i q) : p = q := by
  ext i
  exact h i

lemma axis_norm : ‖axis 2‖ = 1 := by
  simp [axis]

lemma axis_inner (p : Space) : inner ℝ (axis 2) p = coord 2 p := by
  simp [axis, coord, PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]

def project (p : Space) : Plane := (coord 0 p, coord 1 p)

lemma project_cont : Continuous project :=
  (coord 0).continuous.prodMk (coord 1).continuous

lemma project_lift : Function.LeftInverse project liftPlane := by
  intro p
  ext <;> simp [project]

lemma lift_injective : Function.Injective liftPlane := project_lift.injective

lemma lift_embedding : IsEmbedding liftPlane :=
  project_lift.isEmbedding project_cont liftPlane.continuous

lemma lift_project (p : Space) (hp : coord 2 p = 0) : liftPlane (project p) = p := by
  apply coord_ext
  intro i
  fin_cases i <;> simp [project, hp]

def domain : Set Plane := Ioi 0 ×ˢ Ioi 0

def surface : Set Space := liftPlane '' domain

def quadrant : Set Space := {p | 0 ≤ coord 0 p ∧ 0 ≤ coord 1 p ∧ coord 2 p = 0}

lemma domain_open : IsOpen domain := isOpen_Ioi.prod isOpen_Ioi

lemma quadrant_closed : IsClosed quadrant := by
  exact (isClosed_le continuous_const (coord 0).continuous).inter
    ((isClosed_le continuous_const (coord 1).continuous).inter
      (isClosed_eq (coord 2).continuous continuous_const))

lemma surface_closure : closure surface = quadrant := by
  apply Subset.antisymm
  · apply closure_minimal _ quadrant_closed
    rintro p ⟨q, hq, rfl⟩
    change 0 < q.1 ∧ 0 < q.2 at hq
    simpa [quadrant] using And.intro hq.1.le hq.2.le
  · intro p hp
    change 0 ≤ coord 0 p ∧ 0 ≤ coord 1 p ∧ coord 2 p = 0 at hp
    have hq : project p ∈ closure domain := by
      rw [domain, closure_prod_eq, closure_Ioi]
      exact ⟨hp.1, hp.2.1⟩
    exact image_closure_subset_closure_image liftPlane.continuous
      ⟨project p, hq, lift_project p hp.2.2⟩

noncomputable def smoothChart : SurfaceChart univ surface where
  source := domain
  source_open := domain_open
  param := liftPlane
  mapsTo := fun a ha => ⟨a, ha.1, rfl⟩
  embedding := lift_embedding.comp IsEmbedding.subtypeVal
  image_open := by
    simpa [surface] using (isOpen_univ : IsOpen (univ : Set surface))

lemma smoothChart_deriv (a : Plane) (ha : a ∈ domain) :
    fderivWithin ℝ liftPlane domain a = liftPlane :=
  liftPlane.hasFDerivAt.hasFDerivWithinAt.fderivWithin (domain_open.uniqueDiffWithinAt ha)

lemma oriented : IsOrientedC1Surface surface (fun _ => axis 2) := by
  refine ⟨continuous_const, ?_⟩
  rintro ⟨p, q, hq, rfl⟩
  refine ⟨axis_norm, smoothChart, q, ⟨hq, mem_univ _⟩, rfl, ⟨?_, ?_⟩, ?_⟩
  · exact liftPlane.contDiff.contDiffOn
  · intro a ha
    change a ∈ domain ∩ univ at ha
    change Function.Injective (fderivWithin ℝ liftPlane (domain ∩ univ) a)
    rw [inter_univ, smoothChart_deriv a ha.1]
    exact lift_injective
  · intro v
    change inner ℝ (axis 2) (fderivWithin ℝ liftPlane (domain ∩ univ) q v) = 0
    rw [inter_univ, smoothChart_deriv q hq, axis_inner, lift_two]

noncomputable def fold (p : Plane) : Plane :=
  (max p.1 0 + p.2, max (-p.1) 0 + p.2)

noncomputable def unfoldPlane (p : Plane) : Plane := (p.1 - p.2, min p.1 p.2)

lemma fold_cont : Continuous fold := by
  unfold fold
  fun_prop

lemma unfold_cont : Continuous unfoldPlane := by
  unfold unfoldPlane
  fun_prop

lemma unfold_fold : Function.LeftInverse unfoldPlane fold := by
  intro p
  rcases le_total 0 p.1 with h | h
  · have hn : -p.1 ≤ 0 := by linarith
    have hs : p.2 ≤ p.1 + p.2 := by linarith
    simp [fold, unfoldPlane, max_eq_left h, max_eq_right hn, min_eq_right hs]
  · have hn : 0 ≤ -p.1 := by linarith
    have hs : p.2 ≤ -p.1 + p.2 := by linarith
    simp [fold, unfoldPlane, max_eq_left hn, max_eq_right h, min_eq_left hs]

lemma fold_unfold (p : Plane) : fold (unfoldPlane p) = p := by
  rcases le_total p.1 p.2 with h | h
  · have h₁ : p.1 - p.2 ≤ 0 := by linarith
    have h₂ : 0 ≤ p.2 - p.1 := by linarith
    ext <;> simp [fold, unfoldPlane, min_eq_left h, max_eq_right h₁, max_eq_left h₂]
  · have h₁ : 0 ≤ p.1 - p.2 := by linarith
    have h₂ : p.2 - p.1 ≤ 0 := by linarith
    ext <;> simp [fold, unfoldPlane, min_eq_right h, max_eq_left h₁, max_eq_right h₂]

lemma fold_into (p : Plane) (hp : p ∈ halfPlane) : liftPlane (fold p) ∈ quadrant := by
  change 0 ≤ p.2 at hp
  simp only [quadrant, mem_ofPred_eq, lift_zero, lift_one, lift_two, and_true]
  exact ⟨add_nonneg (le_max_right _ _) hp, add_nonneg (le_max_right _ _) hp⟩

lemma fold_onto (p : Space) (hp : p ∈ quadrant) :
    ∃ a : Plane, a ∈ univ ∩ halfPlane ∧ liftPlane (fold a) = p := by
  change 0 ≤ coord 0 p ∧ 0 ≤ coord 1 p ∧ coord 2 p = 0 at hp
  refine ⟨unfoldPlane (project p), ⟨mem_univ _, ?_⟩, ?_⟩
  · exact le_min hp.1 hp.2.1
  · rw [fold_unfold, lift_project p hp.2.2]

noncomputable def topChart : SurfaceChart halfPlane quadrant where
  source := univ
  source_open := isOpen_univ
  param := liftPlane ∘ fold
  mapsTo := fun a ha => fold_into a ha.2
  embedding := lift_embedding.comp
    ((unfold_fold.isEmbedding unfold_cont fold_cont).comp IsEmbedding.subtypeVal)
  image_open := by
    have h : (Subtype.val : quadrant → Space) ⁻¹' ((liftPlane ∘ fold) '' (univ ∩ halfPlane)) =
        univ := by
      ext p
      simp only [mem_preimage, mem_univ, iff_true]
      exact fold_onto p p.property
    rw [h]
    exact isOpen_univ

lemma topological : IsTopologicalSurfaceWithBoundary quadrant := by
  intro p hp
  obtain ⟨a, ha, he⟩ := fold_onto p hp
  exact ⟨topChart, a, ha, he⟩

lemma no_regular_quadrant : ¬ IsC1SurfaceWithBoundary quadrant := by
  intro h
  have hzero : (0 : Space) ∈ quadrant := by simp [quadrant]
  obtain ⟨c, a, ha, he, hc, hi⟩ := h 0 hzero
  let D := fderivWithin ℝ c.param (c.source ∩ halfPlane) a
  let ray : ℝ → Plane := fun t => (a.1 + t, a.2)
  let s := ray ⁻¹' c.source
  have ray_zero : ray 0 = a := by simp [ray]
  have hray : HasDerivAt ray ((1, 0) : Plane) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add a.1).prodMk (hasDerivAt_const (0 : ℝ) a.2)
  have hs : s ∈ 𝓝 (0 : ℝ) :=
    (c.source_open.preimage (continuous_const.add continuous_id |>.prodMk continuous_const)).mem_nhds
      (show ray 0 ∈ c.source by rw [ray_zero]; exact ha.1)
  have hmaps : MapsTo ray s (c.source ∩ halfPlane) := fun t ht => ⟨ht, ha.2⟩
  have hD : HasFDerivWithinAt c.param D (c.source ∩ halfPlane) a :=
    (hc.differentiableOn (by norm_num) a ha).hasFDerivWithinAt
  have hline : HasDerivAt (c.param ∘ ray) (D (1, 0)) 0 := by
    refine (HasFDerivWithinAt.comp_hasDerivWithinAt 0 ?_ hray.hasDerivWithinAt hmaps).hasDerivAt hs
    rwa [ray_zero]
  have hvanish (i : Fin 3) : coord i (D (1, 0)) = 0 := by
    have hder : HasDerivAt (coord i ∘ (c.param ∘ ray)) (coord i (D (1, 0))) 0 :=
      (coord i).hasFDerivAt.comp_hasDerivAt 0 hline
    have hmin : IsLocalMin (coord i ∘ (c.param ∘ ray)) 0 := by
      filter_upwards [hs] with t ht
      change coord i (c.param (ray 0)) ≤ coord i (c.param (ray t))
      rw [ray_zero, he, map_zero]
      have hq := c.mapsTo (hmaps ht)
      change 0 ≤ coord 0 (c.param (ray t)) ∧ 0 ≤ coord 1 (c.param (ray t)) ∧
        coord 2 (c.param (ray t)) = 0 at hq
      fin_cases i
      · exact hq.1
      · exact hq.2.1
      · exact hq.2.2.ge
    exact hder.deriv.symm.trans hmin.deriv_eq_zero
  have hv : D (1, 0) = D 0 := by
    apply coord_ext
    intro i
    simpa only [map_zero] using hvanish i
  have hk : ((1, 0) : Plane) = 0 := hi a ha hv
  have hk' : (1 : ℝ) = 0 := congrArg Prod.fst hk
  exact one_ne_zero hk'

end OMA.Mo464331

open OMA.Mo464331

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464331.main) := by
  intro h
  have ht : IsTopologicalSurfaceWithBoundary (closure surface) := surface_closure.symm ▸ topological
  have hf := h surface (fun _ => axis 2) oriented ht
    ⟨fun _ => axis 2, continuous_const, fun _ => rfl⟩
  exact OMA.Mo464331.no_regular_quadrant (OMA.Mo464331.surface_closure ▸ hf)
