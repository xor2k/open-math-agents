import OMAStatements.S_mo_321955

open Set MeasureTheory Metric Real
open OMA.S_mo_321955
open scoped RealInnerProductSpace Pointwise

private noncomputable abbrev sphereMeasure (d : ℕ) : Measure (Sphere d) :=
  (volume : Measure (Space d)).toSphere

private lemma sphere_norm {d : ℕ} (x : Sphere d) : ‖(x : Space d)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private noncomputable def equatorialReflection {d : ℕ} (p : Sphere d) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  (ℝ ∙ (p : Space d))ᗮ.reflection

private lemma equatorialReflection_involutive {d : ℕ} (p : Sphere d) :
    Function.Involutive (equatorialReflection p) :=
  Submodule.reflection_involutive _

private noncomputable def reflectSphere {d : ℕ} (p x : Sphere d) : Sphere d :=
  ⟨equatorialReflection p x,
    mem_sphere_zero_iff_norm.mpr ((equatorialReflection p).norm_map _ |>.trans (sphere_norm x))⟩

private lemma reflectSphere_involutive {d : ℕ} (p : Sphere d) :
    Function.Involutive (reflectSphere p) :=
  fun x => Subtype.ext (equatorialReflection_involutive p (x : Space d))

private lemma continuous_reflectSphere {d : ℕ} (p : Sphere d) :
    Continuous (reflectSphere p) :=
  ((equatorialReflection p).continuous.comp continuous_subtype_val).subtype_mk _

private lemma inner_reflectSphere {d : ℕ} (p z y : Sphere d) :
    inner ℝ (z : Space d) (reflectSphere p y : Space d) =
      inner ℝ (z : Space d) (y : Space d) -
        2 * inner ℝ (p : Space d) (z : Space d) * inner ℝ (p : Space d) (y : Space d) := by
  change inner ℝ (z : Space d) (equatorialReflection p (y : Space d)) = _
  rw [equatorialReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, sphere_norm p]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, two_smul, inner_neg_right,
    inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_comm (z : Space d) (p : Space d)]
  ring

private lemma inner_p_reflectSphere {d : ℕ} (p y : Sphere d) :
    inner ℝ (p : Space d) (reflectSphere p y : Space d) = -inner ℝ (p : Space d) (y : Space d) := by
  rw [inner_reflectSphere, real_inner_self_eq_norm_sq, sphere_norm p]
  ring

private lemma mem_dome_or_reflect {d : ℕ} (p x : Sphere d) :
    x ∈ dome p ∨ reflectSphere p x ∈ dome p := by
  change 0 ≤ inner ℝ (p : Space d) (x : Space d) ∨
    0 ≤ inner ℝ (p : Space d) (reflectSphere p x : Space d)
  rw [inner_p_reflectSphere, neg_nonneg]
  exact le_total _ _

private lemma measurableSet_dome {d : ℕ} (p : Sphere d) : MeasurableSet (dome p) :=
  (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet

private noncomputable def angular {d : ℕ} (z y : Sphere d) : ℝ :=
  arccos (inner ℝ (z : Space d) (y : Space d))

private lemma angular_reflect_reflect {d : ℕ} (p z y : Sphere d) :
    angular (reflectSphere p z) (reflectSphere p y) = angular z y := by
  unfold angular
  exact congrArg arccos ((equatorialReflection p).inner_map_map _ _)

private lemma angular_le_reflect {d : ℕ} {p z y : Sphere d}
    (hz : z ∈ dome p) (hy : y ∈ dome p) : angular z y ≤ angular z (reflectSphere p y) := by
  apply Real.antitone_arccos
  rw [inner_reflectSphere]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hz) hy)

private lemma mem_expand_iff {d : ℕ} {T : Set (Sphere d)} {ε : ℝ} {z : Sphere d} :
    z ∈ expand T ε ↔ ∀ m : ℕ, ∃ y ∈ T, angular z y < ε + 1 / ((m : ℝ) + 1) := by
  simp [expand, angular]

private lemma measurableSet_expand {d : ℕ} (T : Set (Sphere d)) (ε : ℝ) :
    MeasurableSet (expand T ε) := by
  unfold expand
  refine MeasurableSet.iInter fun m => IsOpen.measurableSet (isOpen_iUnion fun y => ?_)
  exact isOpen_iUnion fun _ =>
    isOpen_lt (continuous_arccos.comp (continuous_subtype_val.inner continuous_const)) continuous_const

private noncomputable def symmetrize {d : ℕ} (p : Sphere d) (T : Set (Sphere d)) :
    Set (Sphere d) :=
  T ∪ reflectSphere p ⁻¹' T

private lemma measurableSet_symmetrize {d : ℕ} (p : Sphere d) {T : Set (Sphere d)}
    (hT : MeasurableSet T) : MeasurableSet (symmetrize p T) :=
  hT.union ((continuous_reflectSphere p).measurable hT)

private lemma mem_symmetrize_reflect_iff {d : ℕ} (p z : Sphere d) (T : Set (Sphere d)) :
    reflectSphere p z ∈ symmetrize p T ↔ z ∈ symmetrize p T := by
  change (reflectSphere p z ∈ T ∨ reflectSphere p (reflectSphere p z) ∈ T) ↔
    (z ∈ T ∨ reflectSphere p z ∈ T)
  rw [reflectSphere_involutive p z, or_comm]

private lemma symmetrize_dome {d : ℕ} (p : Sphere d) : symmetrize p (dome p) = univ :=
  eq_univ_of_forall (mem_dome_or_reflect p)

private lemma symmetrize_inter_dome {d : ℕ} (p : Sphere d) (T : Set (Sphere d))
    (hT : ∀ z, reflectSphere p z ∈ T ↔ z ∈ T) : symmetrize p (dome p ∩ T) = T := by
  ext z
  change (z ∈ dome p ∧ z ∈ T) ∨ (reflectSphere p z ∈ dome p ∧ reflectSphere p z ∈ T) ↔ z ∈ T
  rw [hT z, ← or_and_right, and_iff_right (mem_dome_or_reflect p z)]

private lemma mem_expand_symmetrize_reflect_iff {d : ℕ} (p z : Sphere d)
    (T : Set (Sphere d)) (ε : ℝ) :
    reflectSphere p z ∈ expand (symmetrize p T) ε ↔ z ∈ expand (symmetrize p T) ε := by
  suffices h : ∀ x, x ∈ expand (symmetrize p T) ε →
      reflectSphere p x ∈ expand (symmetrize p T) ε by
    exact ⟨fun hz => by simpa only [reflectSphere_involutive p z] using h _ hz, h z⟩
  intro x hx
  rw [mem_expand_iff] at hx ⊢
  intro m
  obtain ⟨y, hy, hlt⟩ := hx m
  exact ⟨reflectSphere p y, (mem_symmetrize_reflect_iff p y T).2 hy,
    by simpa only [angular_reflect_reflect] using hlt⟩

/-- On the original hemisphere, a witness on the reflected side can be reflected back. -/
private lemma dome_inter_expand_symmetrize {d : ℕ} (p : Sphere d) {T : Set (Sphere d)}
    (hT : T ⊆ dome p) (ε : ℝ) :
    dome p ∩ expand (symmetrize p T) ε = dome p ∩ expand T ε := by
  ext z
  simp only [mem_inter_iff, mem_expand_iff]
  refine and_congr_right (fun hz => ⟨?_, ?_⟩)
  · intro h m
    obtain ⟨y, hy, hlt⟩ := h m
    rcases hy with hy | hy
    · exact ⟨y, hy, hlt⟩
    · have hy' : reflectSphere p y ∈ T := hy
      have hle := angular_le_reflect hz (hT hy')
      rw [reflectSphere_involutive p y] at hle
      exact ⟨reflectSphere p y, hy', hle.trans_lt hlt⟩
  · intro h m
    obtain ⟨y, hy, hlt⟩ := h m
    exact ⟨y, Or.inl hy, hlt⟩

private lemma expand_symmetrize {d : ℕ} (p : Sphere d) {T : Set (Sphere d)}
    (hT : T ⊆ dome p) (ε : ℝ) :
    expand (symmetrize p T) ε = symmetrize p (dome p ∩ expand T ε) := by
  rw [← dome_inter_expand_symmetrize p hT ε,
    symmetrize_inter_dome p _ (fun z => mem_expand_symmetrize_reflect_iff p z T ε)]

private def sector {d : ℕ} (T : Set (Sphere d)) : Set (Space d) :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' T)

private lemma sector_preimage_reflect {d : ℕ} (p : Sphere d) (T : Set (Sphere d)) :
    sector (reflectSphere p ⁻¹' T) = equatorialReflection p ⁻¹' sector T := by
  ext v
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    change equatorialReflection p (t • (x : Space d)) ∈ sector T
    rw [map_smul]
    exact ⟨t, ht, _, ⟨reflectSphere p x, hx, rfl⟩, rfl⟩
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, hv⟩
    have h := congrArg (equatorialReflection p) hv
    rw [map_smul, equatorialReflection_involutive p v] at h
    have hx' : reflectSphere p x ∈ reflectSphere p ⁻¹' T := by
      simpa only [mem_preimage, reflectSphere_involutive p x] using hx
    exact ⟨t, ht, _, ⟨reflectSphere p x, hx', rfl⟩, h⟩

/-- Euclidean volume is preserved by reflection, which commutes with forming radial sectors. -/
private lemma measure_reflectSphere_preimage {d : ℕ} (p : Sphere d) {T : Set (Sphere d)}
    (hT : MeasurableSet T) : sphereMeasure d (reflectSphere p ⁻¹' T) = sphereMeasure d T := by
  rw [Measure.toSphere_apply' _ ((continuous_reflectSphere p).measurable hT),
    Measure.toSphere_apply' _ hT, ← sector, ← sector, sector_preimage_reflect]
  rw [(equatorialReflection p).measurePreserving.measure_preimage_emb
    (equatorialReflection p).toMeasurableEquiv.measurableEmbedding]

private lemma measure_equator_zero {d : ℕ} (p : Sphere d) :
    sphereMeasure d {x | inner ℝ (p : Space d) (x : Space d) = 0} = 0 := by
  let T : Set (Sphere d) := {x | inner ℝ (p : Space d) (x : Space d) = 0}
  have hT : MeasurableSet T :=
    (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  change sphereMeasure d T = 0
  rw [Measure.toSphere_apply' _ hT, ← sector]
  let K := (ℝ ∙ (p : Space d))ᗮ
  have hpK : (p : Space d) ∉ K := by
    simp [K, Submodule.mem_orthogonal_singleton_iff_inner_right, sphere_norm p]
  have hK : K ≠ ⊤ := by
    intro h
    exact hpK (h ▸ Submodule.mem_top)
  have hsector : sector T ⊆ (K : Set (Space d)) := by
    rintro _ ⟨t, _, _, ⟨x, hx, rfl⟩, rfl⟩
    exact K.smul_mem t (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx)
  rw [measure_mono_null hsector (Measure.addHaar_submodule volume K hK), mul_zero]

private lemma area_symmetrize {d : ℕ} (p : Sphere d) {T : Set (Sphere d)}
    (hT : MeasurableSet T) (hsubset : T ⊆ dome p) : area (symmetrize p T) = 2 * area T := by
  have hdisj : AEDisjoint (sphereMeasure d) T (reflectSphere p ⁻¹' T) := by
    apply measure_mono_null _ (measure_equator_zero p)
    rintro x ⟨hx, hx'⟩
    have h₁ : 0 ≤ inner ℝ (p : Space d) (x : Space d) := hsubset hx
    have h₂ : 0 ≤ inner ℝ (p : Space d) (reflectSphere p x : Space d) := hsubset hx'
    rw [inner_p_reflectSphere, neg_nonneg] at h₂
    exact le_antisymm h₂ h₁
  change (sphereMeasure d).real (T ∪ reflectSphere p ⁻¹' T) = 2 * (sphereMeasure d).real T
  rw [measureReal_union₀ ((continuous_reflectSphere p).measurable hT).nullMeasurableSet hdisj]
  simp only [Measure.real, measure_reflectSphere_preimage p hT, two_mul]

theorem OMA.solution : type_of% @OMA.S_mo_321955.main := by
  intro d _ p S hS hSD
  have htotal : area (d := d) univ = 2 * area (dome p) := by
    rw [← symmetrize_dome p, area_symmetrize p (measurableSet_dome p) Subset.rfl]
  have hratio {T : Set (Sphere d)} (hT : MeasurableSet T) (hTD : T ⊆ dome p) :
      area (symmetrize p T) / area (d := d) univ = area T / area (dome p) := by
    rw [area_symmetrize p hT hTD, htotal, mul_div_mul_left _ _ (two_ne_zero' ℝ)]
  have hexpand (ε : ℝ) :
      area (expand (symmetrize p S) ε) / area (d := d) univ =
        area (dome p ∩ expand S ε) / area (dome p) := by
    rw [expand_symmetrize p hSD]
    exact hratio ((measurableSet_dome p).inter (measurableSet_expand S ε)) inter_subset_left
  have hB := measurableSet_symmetrize p hS
  refine ⟨⟨symmetrize p S, hB, hratio hS hSD, fun ε _ => hexpand ε⟩, ?_⟩
  intro hiso hbound hhalf ε hε
  have hle := hiso (symmetrize p S) hB ((hratio hS hSD).trans hhalf) ε hε
  calc
    bound d ε ≤ area (expand (dome p) ε) / area (d := d) univ := hbound ε hε
    _ ≤ area (expand (symmetrize p S) ε) / area (d := d) univ :=
      div_le_div_of_nonneg_right hle measureReal_nonneg
    _ = _ := hexpand ε
