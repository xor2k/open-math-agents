import OMAStatements.S_mo_488298

open Set
open scoped unitInterval

namespace OMA.MO488298

universe u

-- A contraction would give a section of the exponential covering.
private theorem noCircleContraction (F : C(unitInterval × Circle, Circle))
    (h₀ : ∀ z, F (0, z) = 1) (h₁ : ∀ z, F (1, z) = z) : False := by
  let p := Circle.isCoveringMap_exp
  let f : C(Circle, ℝ) := .const _ 0
  have hf (z : Circle) : F (0, z) = Circle.exp (f z) := by simpa [f] using h₀ z
  let L := p.liftHomotopy F f hf
  let g (x : ℝ) := L (1, Circle.exp x)
  have hg (x : ℝ) : Circle.exp (g x) = Circle.exp x :=
    (congrFun (p.liftHomotopy_lifts F f hf) (1, Circle.exp x)).trans (h₁ _)
  have hgc : Continuous g := L.continuous.comp (continuous_const.prodMk Circle.exp.continuous)
  have he : Circle.exp ∘ g = Circle.exp ∘ (fun x => g 0 + x) := by
    funext x
    change Circle.exp (g x) = Circle.exp (g 0 + x)
    rw [hg, Circle.exp_add, hg, Circle.exp_zero, one_mul]
  have h := p.eq_of_comp_eq hgc (continuous_const.add continuous_id) he 0
    (show g 0 = g 0 + 0 from (add_zero _).symm)
  have hper : g (2 * Real.pi) = g 0 := by simp only [g, Circle.exp_two_pi, Circle.exp_zero]
  have hval : g (2 * Real.pi) = g 0 + 2 * Real.pi := congrFun h _
  linarith [Real.pi_pos]

-- The circle sits at height zero and the interval is attached at the circle point 1.
private abbrev Whisker := ULift.{u} {p : Circle × unitInterval // p.2 = 0 ∨ p.1 = 1}

private def angle (x : Whisker.{u}) : Circle := x.down.val.1
private def height (x : Whisker.{u}) : unitInterval := x.down.val.2

private def point (z : Circle) (s : unitInterval) (h : s = 0 ∨ z = 1) : Whisker.{u} :=
  ULift.up ⟨(z, s), h⟩

private theorem point_eq {x y : Whisker.{u}} (h₁ : angle x = angle y)
    (h₂ : height x = height y) : x = y :=
  ULift.down_injective (Subtype.ext (Prod.ext h₁ h₂))

private theorem continuous_angle : Continuous (angle : Whisker.{u} → Circle) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

private theorem continuous_height : Continuous (height : Whisker.{u} → unitInterval) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)

private theorem continuous_point {T : Type*} [TopologicalSpace T]
    {z : T → Circle} {s : T → unitInterval} (hz : Continuous z) (hs : Continuous s)
    (h : ∀ x, s x = 0 ∨ z x = 1) : Continuous (fun x => point (z x) (s x) (h x)) :=
  continuous_uliftUp.comp ((hz.prodMk hs).subtype_mk h)

private def bottom (z : Circle) : Whisker.{u} := point z 0 (Or.inl rfl)
private noncomputable def stem (s : unitInterval) : Whisker.{u} := point 1 s (Or.inr rfl)

private theorem whisker_preconnected : PreconnectedSpace Whisker.{u} := by
  have hb : Continuous (bottom : Circle → Whisker.{u}) :=
    continuous_point continuous_id continuous_const _
  have hs : Continuous (stem : unitInterval → Whisker.{u}) :=
    continuous_point continuous_const continuous_id _
  apply preconnectedSpace_iff_univ.mpr
  have hcover : range bottom ∪ range stem = (univ : Set Whisker.{u}) := by
    refine eq_univ_of_forall fun x => ?_
    rcases x.down.property with hx | hx
    · exact Or.inl ⟨angle x, point_eq rfl hx.symm⟩
    · exact Or.inr ⟨height x, point_eq hx.symm rfl⟩
  rw [← hcover]
  exact (isPreconnected_range hb).union (bottom 1) ⟨1, rfl⟩ ⟨0, rfl⟩ (isPreconnected_range hs)

-- At positive output time the first component has reached the free endpoint.
private noncomputable def slide (z : Whisker.{u} × unitInterval) : ℝ :=
  (height z.1 : ℝ) * (1 + (z.2 : ℝ))

private theorem continuous_slide : Continuous (slide : Whisker.{u} × unitInterval → ℝ) := by
  exact (continuous_subtype_val.comp (continuous_height.comp continuous_fst)).mul
    (continuous_const.add (continuous_subtype_val.comp continuous_snd))

private theorem slide_bounds (z : Whisker.{u} × unitInterval) : 0 ≤ slide z ∧ slide z ≤ 2 := by
  unfold slide
  have hs := (height z.1).property
  have ht := z.2.property
  constructor
  · exact mul_nonneg hs.1 (by linarith [ht.1])
  · calc
      _ ≤ 1 * (1 + (z.2 : ℝ)) := mul_le_mul_of_nonneg_right hs.2 (by linarith [ht.1])
      _ ≤ 2 := by linarith [ht.2]

private noncomputable def lower (z : Whisker.{u} × unitInterval) : unitInterval :=
  ⟨min 1 (slide z), le_min zero_le_one (slide_bounds z).1, min_le_left _ _⟩

private noncomputable def upper (z : Whisker.{u} × unitInterval) : unitInterval :=
  ⟨max 0 (slide z - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [(slide_bounds z).2])⟩

private theorem lower_mem (z : Whisker.{u} × unitInterval) : lower z = 0 ∨ angle z.1 = 1 := by
  rcases z.1.down.property with h | h
  · left
    apply Subtype.ext
    have hz : height z.1 = 0 := h
    simp [lower, slide, hz]
  · exact Or.inr h

private noncomputable def cylinderRetraction :
    C(Whisker.{u} × unitInterval, Whisker.{u} × unitInterval) :=
  ⟨fun z => (point (angle z.1) (lower z) (lower_mem z), upper z),
    (continuous_point (continuous_angle.comp continuous_fst)
      ((continuous_const.min continuous_slide).subtype_mk _) lower_mem).prodMk
      ((continuous_const.max (continuous_slide.sub continuous_const)).subtype_mk _)⟩

private theorem retraction_bottom (x : Whisker.{u}) : cylinderRetraction (x, 0) = (x, 0) := by
  apply Prod.ext
  · refine point_eq (by rfl) ?_
    apply Subtype.ext
    change min 1 (slide (x, 0)) = (height x : ℝ)
    simp [slide, min_eq_right (height x).property.2]
  · apply Subtype.ext
    change max 0 (slide (x, 0) - 1) = (0 : ℝ)
    simp [slide, max_eq_left (sub_nonpos.mpr (height x).property.2)]

private theorem retraction_stem (t : unitInterval) :
    cylinderRetraction (stem 1, t) = (stem 1, t) := by
  have hs : slide (stem 1, t) = 1 + (t : ℝ) := by
    change (1 : ℝ) * (1 + (t : ℝ)) = _
    rw [one_mul]
  apply Prod.ext
  · refine point_eq (by rfl) ?_
    apply Subtype.ext
    change min 1 (slide (stem 1, t)) = 1
    rw [hs, min_eq_left (by linarith [t.property.1])]
  · apply Subtype.ext
    change max 0 (slide (stem 1, t) - 1) = (t : ℝ)
    rw [hs, add_sub_cancel_left, max_eq_right t.property.1]

private theorem retraction_range (z : Whisker.{u} × unitInterval) :
    (cylinderRetraction z).2 = 0 ∨ (cylinderRetraction z).1 = stem 1 := by
  rcases le_total (slide z) 1 with h | h
  · left
    apply Subtype.ext
    change max 0 (slide z - 1) = 0
    exact max_eq_left (sub_nonpos.mpr h)
  · right
    have hl : lower z = 1 := Subtype.ext (min_eq_left h)
    have ha : angle z.1 = 1 := (lower_mem z).resolve_left (hl ▸ one_ne_zero)
    exact point_eq ha hl

private noncomputable def collapseHeight (z : Whisker.{u} × unitInterval) : unitInterval :=
  height z.1 * unitInterval.symm z.2

private theorem collapseHeight_mem (z : Whisker.{u} × unitInterval) :
    collapseHeight z = 0 ∨ angle z.1 = 1 := by
  rcases z.1.down.property with h | h
  · have hz : height z.1 = 0 := h
    exact Or.inl (by simp [collapseHeight, hz])
  · exact Or.inr h

private noncomputable def collapse : C(Whisker.{u} × unitInterval, Whisker.{u}) :=
  ⟨fun z => point (angle z.1) (collapseHeight z) (collapseHeight_mem z),
    continuous_point (continuous_angle.comp continuous_fst)
      ((continuous_height.comp continuous_fst).mul
        (unitInterval.continuous_symm.comp continuous_snd)) collapseHeight_mem⟩

private def target : Set Whisker.{u} := {x | height x = 0 ∨ x = stem 1}

private theorem collapse_zero (x : Whisker.{u}) : collapse (x, 0) = x := by
  refine point_eq (by rfl) ?_
  change collapseHeight (x, 0) = height x
  simp [collapseHeight]

private theorem collapse_one (x : Whisker.{u}) : collapse (x, 1) ∈ target := by
  left
  change collapseHeight (x, 1) = 0
  simp [collapseHeight]

-- The terminal image of a deformation fixing the endpoint has constant height one.
private theorem fixedEndpoint_impossible (K : C(Whisker.{u} × unitInterval, Whisker.{u}))
    (h₀ : ∀ x, K (x, 0) = x) (h₁ : ∀ x, K (x, 1) ∈ target)
    (hfixed : ∀ t, K (stem 1, t) = stem 1) : False := by
  let : PreconnectedSpace Whisker.{u} := whisker_preconnected
  let g (x : Whisker.{u}) : ℝ := height (K (x, 1))
  have hg : Continuous g := continuous_subtype_val.comp
    (continuous_height.comp (K.continuous.comp (continuous_id.prodMk continuous_const)))
  have ha : g (stem 1) = 1 := by unfold g; rw [hfixed]; rfl
  have hK (x : Whisker.{u}) : K (x, 1) = stem 1 := by
    rcases h₁ x with hx | hx
    · have hzero : g x = 0 := by unfold g; rw [hx]; rfl
      obtain ⟨y, hy⟩ := intermediate_value_univ x (stem 1) hg
        (show (1 / 2 : ℝ) ∈ Icc (g x) (g (stem 1)) by rw [hzero, ha]; norm_num)
      rcases h₁ y with h | h
      · have : g y = 0 := by unfold g; rw [h]; rfl
        linarith
      · have : g y = 1 := by unfold g; rw [h]; rfl
        linarith
    · exact hx
  have hb : Continuous (bottom : Circle → Whisker.{u}) :=
    continuous_point continuous_id continuous_const _
  let F : C(unitInterval × Circle, Circle) :=
    ⟨fun z => angle (K (bottom z.2, unitInterval.symm z.1)),
      continuous_angle.comp (K.continuous.comp ((hb.comp continuous_snd).prodMk
        (unitInterval.continuous_symm.comp continuous_fst)))⟩
  apply noCircleContraction F
  · intro z
    change angle (K (bottom z, unitInterval.symm 0)) = 1
    rw [unitInterval.symm_zero, hK]
    rfl
  · intro z
    change angle (K (bottom z, unitInterval.symm 1)) = z
    rw [unitInterval.symm_one, h₀]
    rfl

end OMA.MO488298

open OMA.MO488298

theorem OMA.solution : type_of% @OMA.S_mo_488298.main := by
  intro claim
  obtain ⟨K, h₀, h₁, hfixed⟩ := claim Whisker target (stem 1) (Or.inr rfl)
    isClosed_singleton
    ⟨cylinderRetraction, retraction_bottom, retraction_stem, retraction_range⟩
    ⟨collapse, collapse_zero, collapse_one⟩
  exact fixedEndpoint_impossible K h₀ h₁ hfixed
