import OMAStatements.S_mo_156721
import Mathlib

open Set Filter TopologicalSpace Topology
open scoped Topology

/-!
The Hilbert cube remains convex after deleting any collection of its corners.
The spaces below retain a countable set of corners with no isolated points in one
coordinate slice and finitely many additional corners in the opposite slice.
The retained corners form the locus where local compactness fails.
-/

namespace OMA.ConvexCube

private abbrev Ambient := ℕ → ℝ

private def cube : Set Ambient := univ.pi (fun _ => Icc 0 1)

private def corners : Set Ambient := univ.pi (fun _ => ({0, 1} : Set ℝ))

private def support (x : Ambient) : Set ℕ := {k | x k ≠ 0}

private def bulk : Set Ambient :=
  {x | x ∈ corners ∧ x 0 = 1 ∧ (support x).Finite}

private def spike (k : ℕ) : Ambient := Pi.single (k + 1) 1

private def spikes (n : ℕ) : Set Ambient := range (fun k : Fin n => spike k)

private def kept (n : ℕ) : Set Ambient := bulk ∪ spikes n

private def model (n : ℕ) : Set Ambient := cube \ (corners \ kept n)

private lemma mem_cube {x : Ambient} : x ∈ cube ↔ ∀ k, x k ∈ Icc (0 : ℝ) 1 := by
  simp only [cube, Set.mem_pi, mem_univ, forall_const]

private lemma mem_corners {x : Ambient} : x ∈ corners ↔ ∀ k, x k = 0 ∨ x k = 1 := by
  simp [corners, Set.mem_pi]

private lemma corners_subset_cube : corners ⊆ cube := by
  intro x hx
  apply mem_cube.mpr
  intro k
  rcases mem_corners.mp hx k with hk | hk <;> simp [hk]

private lemma corners_closed : IsClosed corners := by
  exact isClosed_set_pi fun _ _ => isClosed_singleton.union isClosed_singleton

private lemma cube_compact : IsCompact cube :=
  isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := 1)

private lemma spike_apply_zero (k : ℕ) : spike k 0 = 0 := by
  simp [spike, Pi.single, Function.update]

private lemma spike_mem_corners (k : ℕ) : spike k ∈ corners := by
  apply mem_corners.mpr
  intro i
  by_cases h : i = k + 1 <;> simp [spike, Pi.single, Function.update, h]

private lemma spike_support_finite (k : ℕ) : (support (spike k)).Finite := by
  apply (Set.finite_singleton (k + 1)).subset
  intro i hi
  by_contra h
  exact hi (Pi.single_eq_of_ne (show i ≠ k + 1 from h) 1)

private lemma spike_injective : Function.Injective spike := by
  intro i j h
  have he := congrFun h (i + 1)
  by_contra hn
  exact hn (by simpa [spike, Pi.single, Function.update] using he)

private lemma kept_subset_corners (n : ℕ) : kept n ⊆ corners := by
  intro x hx
  rcases hx with hb | ⟨k, rfl⟩
  · exact hb.1
  · exact spike_mem_corners k

private lemma kept_subset_model (n : ℕ) : kept n ⊆ model n := by
  intro x hx
  exact ⟨corners_subset_cube (kept_subset_corners n hx), fun h => h.2 hx⟩

private lemma mem_kept_iff (n : ℕ) (x : model n) :
    x.val ∈ kept n ↔ x.val ∈ corners := by
  refine ⟨fun h => kept_subset_corners n h, fun hc => ?_⟩
  by_contra ha
  exact x.property.2 ⟨hc, ha⟩

/-- An open cylinder constrains only finitely many coordinates, adapted from
`cc_eq_zero_on_pi_real` in proofs/mo-287648.lean. -/
private lemma finite_coordinates {U : Set Ambient} (hU : IsOpen U) {x : Ambient} (hx : x ∈ U) :
    ∃ I : Finset ℕ, ∀ y : Ambient, (∀ k ∈ I, y k = x k) → y ∈ U := by
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I, fun y hy => hsub ?_⟩
  intro k hk
  rw [hy k hk]
  exact (hV k hk).2

private lemma open_meets_noncorners {U : Set Ambient} (hU : IsOpen U)
    {x : Ambient} (hx : x ∈ U) (hc : x ∈ cube) :
    ∃ y ∈ U, y ∈ cube \ corners := by
  obtain ⟨I, hI⟩ := finite_coordinates hU hx
  obtain ⟨k, hk⟩ := I.exists_notMem
  let y := Function.update x k (1 / 2 : ℝ)
  refine ⟨y, hI y ?_, ?_, ?_⟩
  · intro i hi
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    exact Function.update_of_ne hik _ _
  · apply mem_cube.mpr
    intro i
    by_cases h : i = k
    · subst i
      norm_num [y]
    · simpa [y, Function.update_of_ne h] using mem_cube.mp hc i
  · intro h
    have := mem_corners.mp h k
    norm_num [y] at this

private lemma open_meets_removed {n : ℕ} {U : Set Ambient} (hU : IsOpen U)
    {x : Ambient} (hx : x ∈ U) (hc : x ∈ corners) :
    ∃ y ∈ U, y ∈ corners \ kept n := by
  classical
  obtain ⟨I, hI⟩ := finite_coordinates hU hx
  let y : Ambient := fun i => if i ∈ I then x i else 1
  refine ⟨y, hI y (fun i hi => if_pos hi), ?_, ?_⟩
  · apply mem_corners.mpr
    intro i
    by_cases hi : i ∈ I
    · simpa [y, hi] using mem_corners.mp hc i
    · simp [y, hi]
  · intro ha
    have hf : (support y).Finite := by
      rcases ha with hb | ⟨k, hky⟩
      · exact hb.2.2
      · rw [← hky]
        exact spike_support_finite k
    obtain ⟨k, hk⟩ := (hf.union I.finite_toSet).exists_notMem
    have hk' : k ∉ I := fun h => hk (Or.inr h)
    exact hk (Or.inl (by simp [support, y, hk']))

private lemma closure_model (n : ℕ) : closure (model n) = cube := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx => hx.1) cube_compact.isClosed
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨y, hyU, hy, hyc⟩ := open_meets_noncorners hU hxU hx
    exact ⟨y, hyU, hy, fun hh => hyc hh.1⟩

private lemma eq_endpoint_of_combo {x y a b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : a * x + b * y = 0 ∨ a * x + b * y = 1) : x = a * x + b * y := by
  rcases he with he | he
  · rw [he]
    by_contra hn
    have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hn)
    linarith [mul_pos ha hpos, mul_nonneg hb hy.1]
  · rw [he]
    by_contra hn
    have hpos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hn)
    nlinarith [mul_pos ha hpos, mul_nonneg hb (sub_nonneg.mpr hy.2)]

private lemma model_convex (n : ℕ) : Convex ℝ (model n) := by
  intro x hx y hy a b ha hb hab
  have hconv : Convex ℝ cube := convex_pi (fun _ _ => convex_Icc _ _)
  by_cases haz : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [haz, hb1] using hy
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  refine ⟨hconv hx.1 hy.1 ha hb hab, ?_⟩
  intro hc
  have hxz : x = a • x + b • y := by
    ext i
    exact eq_endpoint_of_combo (mem_cube.mp hx.1 i) (mem_cube.mp hy.1 i) ha' hb hab
      (mem_corners.mp hc.1 i)
  exact hx.2 (hxz.symm ▸ hc)

private lemma model_infinite_span (n : ℕ) :
    ¬ FiniteDimensional ℝ (Submodule.span ℝ (model n)) := by
  classical
  intro h
  let v (k : ℕ) : Ambient := Pi.single k (1 / 2)
  have hm (k : ℕ) : v k ∈ model n := by
    refine ⟨mem_cube.mpr ?_, fun hc => ?_⟩
    · intro i
      by_cases hi : i = k
      · subst i
        norm_num [v]
      · simp [v, Pi.single_eq_of_ne hi]
    · have hk := mem_corners.mp hc.1 k
      norm_num [v] at hk
  let w (k : ℕ) : Submodule.span ℝ (model n) := ⟨v k, Submodule.subset_span (hm k)⟩
  have hw : LinearIndependent ℝ w := by
    apply LinearIndependent.of_comp (Submodule.span ℝ (model n)).subtype
    exact Pi.linearIndependent_single_of_ne_zero (fun _ : ℕ => by norm_num : ∀ _ : ℕ, (1 / 2 : ℝ) ≠ 0)
  have : Finite ℕ := Cardinal.mk_lt_aleph0_iff.mp hw.lt_aleph0_of_finiteDimensional
  exact not_finite ℕ

private def hasCompactNhds {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x

private def bad (X : Type*) [TopologicalSpace X] : Set X := {x | ¬ hasCompactNhds x}

private lemma compactNhds_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) (hx : hasCompactNhds x) : hasCompactNhds (e x) := by
  obtain ⟨K, hK, hxK⟩ := hx
  refine ⟨e '' K, hK.image e.continuous, ?_⟩
  rw [← e.map_nhds_eq]
  exact image_mem_map hxK

private lemma bad_iff_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : x ∈ bad X ↔ e x ∈ bad Y := by
  change ¬ hasCompactNhds x ↔ ¬ hasCompactNhds (e x)
  refine not_congr ⟨compactNhds_image e x, fun h => ?_⟩
  simpa using compactNhds_image e.symm (e x) h

private lemma bad_iff_corners (n : ℕ) (x : model n) :
    x ∈ bad (model n) ↔ x.val ∈ corners := by
  let f : model n → Ambient := Subtype.val
  have hF : IsEmbedding f := IsEmbedding.subtypeVal
  constructor
  · intro hbad
    by_contra hxc
    obtain ⟨V, hxV, hV, hVc⟩ :=
      exists_mem_nhds_isClosed_subset (corners_closed.isOpen_compl.mem_nhds hxc)
    have hK : IsCompact (cube ∩ V) := cube_compact.inter_right hV
    have hKm : cube ∩ V ⊆ model n := fun y hy => ⟨hy.1, fun hc => hVc hy.2 hc.1⟩
    apply hbad
    refine ⟨f ⁻¹' (cube ∩ V), hF.isInducing.isCompact_preimage' hK ?_, ?_⟩
    · rwa [Subtype.range_coe]
    · apply mem_of_superset (hF.continuous.continuousAt.preimage_mem_nhds hxV)
      exact fun y hy => ⟨y.property.1, hy⟩
  · intro hxc ⟨K, hK, hxK⟩
    rw [hF.isInducing.nhds_eq_comap x] at hxK
    obtain ⟨W, hxW, hWK⟩ := mem_comap.mp hxK
    obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp hxW
    obtain ⟨y, hyU, hyc, hyk⟩ := open_meets_removed (n := n) hU hxU hxc
    have hycl : y ∈ closure (model n) := by
      rw [closure_model]
      exact corners_subset_cube hyc
    have hyK : y ∈ closure (f '' K) := by
      apply mem_closure_iff.mpr
      intro V hV hyV
      obtain ⟨z, hz, hzm⟩ := mem_closure_iff.mp hycl (V ∩ U) (hV.inter hU) ⟨hyV, hyU⟩
      exact ⟨z, hz.1, ⟨⟨z, hzm⟩, hWK (hUW hz.2), rfl⟩⟩
    rw [(hK.image hF.continuous).isClosed.closure_eq] at hyK
    obtain ⟨z, _, rfl⟩ := hyK
    exact z.property.2 ⟨hyc, hyk⟩

private lemma bulk_nonempty : bulk.Nonempty := by
  let x : Ambient := Pi.single 0 1
  refine ⟨x, mem_corners.mpr ?_, by simp [x], ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      simp [x]
    · simp [x, Pi.single_eq_of_ne hi]
  · apply (finite_singleton 0).subset
    intro i hi
    by_contra hn
    exact hi (Pi.single_eq_of_ne hn 1)

private lemma model_not_locallyCompact (n : ℕ) : ¬ LocallyCompactSpace (model n) := by
  intro h
  obtain ⟨x, hx⟩ := bulk_nonempty
  let z : model n := ⟨x, kept_subset_model n (Or.inl hx)⟩
  exact (bad_iff_corners n z).2 hx.1 (exists_compact_mem_nhds z)

private lemma bulk_countable : bulk.Countable := by
  refine MapsTo.countable_of_injOn (f := support)
    (fun _ hx => hx.2.2) ?_ Countable.ofPred_finite
  intro x hx y hy hxy
  ext i
  have hi : x i ≠ 0 ↔ y i ≠ 0 := by
    change i ∈ support x ↔ i ∈ support y
    rw [hxy]
  rcases mem_corners.mp hx.1 i with h | h <;>
    rcases mem_corners.mp hy.1 i with h' | h' <;> simp_all

private lemma bulk_approach {x : Ambient} (hx : x ∈ bulk) {U : Set Ambient}
    (hU : IsOpen U) (hxU : x ∈ U) : ∃ y ∈ bulk, y ∈ U ∧ y ≠ x := by
  classical
  obtain ⟨I, hI⟩ := finite_coordinates hU hxU
  obtain ⟨k, hk⟩ := ((hx.2.2.union I.finite_toSet).insert 0).exists_notMem
  have hk0 : k ≠ 0 := fun h => hk (Or.inl h)
  have hkI : k ∉ I := fun h => hk (Or.inr (Or.inr h))
  have hxk : x k = 0 := by
    by_contra h
    exact hk (Or.inr (Or.inl h))
  let y := Function.update x k 1
  have hyk : y k = 1 := Function.update_self k 1 x
  refine ⟨y, ⟨mem_corners.mpr ?_, ?_, ?_⟩, hI y ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · subst i
      exact Or.inr hyk
    · simpa [y, Function.update_of_ne hi] using mem_corners.mp hx.1 i
  · simpa [y, Function.update_of_ne (Ne.symm hk0)] using hx.2.1
  · apply (hx.2.2.insert k).subset
    intro i hi
    by_cases hik : i = k
    · exact Or.inl hik
    · exact Or.inr (by simpa [support, y, Function.update_of_ne hik] using hi)
  · intro i hi
    have hik : i ≠ k := fun h => hkI (h ▸ hi)
    exact Function.update_of_ne hik _ _
  · intro h
    have h' := congrFun h k
    rw [hyk, hxk] at h'
    norm_num at h'

private lemma nonisolated_of_bulk {S : Set Ambient} (hS : bulk ⊆ S) (x : S)
    (hx : x.val ∈ bulk) : ¬ IsOpen ({x} : Set S) := by
  intro ho
  obtain ⟨U, hU, he⟩ := IsInducing.subtypeVal.isOpen_iff.mp ho
  have hxU : x.val ∈ U := by
    change x ∈ Subtype.val ⁻¹' U
    rw [he]
    exact mem_singleton x
  obtain ⟨y, hy, hyU, hyx⟩ := bulk_approach hx hU hxU
  let z : S := ⟨y, hS hy⟩
  have hz : z ∈ Subtype.val ⁻¹' U := hyU
  rw [he] at hz
  exact hyx (congrArg Subtype.val (mem_singleton_iff.mp hz))

private def nestedHomeomorph {X : Type*} [TopologicalSpace X] {S T : Set X}
    (h : S ⊆ T) : {x : T // x.val ∈ S} ≃ₜ S where
  toEquiv := Equiv.subtypeSubtypeEquivSubtype (fun {_} hx => h hx)
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma bulk_closed_in_model (n : ℕ) :
    IsClosed {x : model n | x.val ∈ bulk} := by
  have he : {x : model n | x.val ∈ bulk} =
      Subtype.val ⁻¹' corners ∩ {x : model n | x.val 0 = 1} := by
    ext x
    change x.val ∈ bulk ↔ x.val ∈ corners ∧ x.val 0 = 1
    refine ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun ⟨hc, h0⟩ => ?_⟩
    rcases (mem_kept_iff n x).2 hc with hb | ⟨k, hk⟩
    · exact hb
    · change spike (k : ℕ) = x.val at hk
      rw [← hk, spike_apply_zero] at h0
      norm_num at h0
  rw [he]
  exact (corners_closed.preimage continuous_subtype_val).inter
    (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const)

private lemma model_not_polish (n : ℕ) : ¬ PolishSpace (model n) := by
  intro h
  have hsub : bulk ⊆ model n := fun _ hx => kept_subset_model n (Or.inl hx)
  let Q : Set (model n) := {x | x.val ∈ bulk}
  let : PolishSpace Q := (bulk_closed_in_model n).polishSpace
  let e : Q ≃ₜ bulk := nestedHomeomorph hsub
  let : PolishSpace bulk := e.symm.isClosedEmbedding.polishSpace
  let : Countable bulk := bulk_countable
  let : Nonempty bulk := bulk_nonempty.to_subtype
  have hcover : ⋃ x : bulk, ({x} : Set bulk) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨x, mem_singleton x⟩
  obtain ⟨x, y, hy⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun _ : bulk => isClosed_singleton) hcover
  have he : interior ({x} : Set bulk) = {x} :=
    Subset.antisymm interior_subset (singleton_subset_iff.mpr (by
      have hyx := mem_singleton_iff.mp (interior_subset hy)
      simpa [← hyx] using hy))
  exact nonisolated_of_bulk Subset.rfl x x.property (he ▸ isOpen_interior)

private def isolated (X : Type*) [TopologicalSpace X] : Set X :=
  {x | IsOpen ({x} : Set X)}

private lemma spike_isolated (n : ℕ) (k : Fin n) :
    (⟨spike k, Or.inr (mem_range_self k)⟩ : kept n) ∈ isolated (kept n) := by
  let z : kept n := ⟨spike k, Or.inr (mem_range_self k)⟩
  let U : Set Ambient :=
    (fun x : Ambient => x 0) ⁻¹' Iio (1 / 2) ∩ (spikes n \ {spike k})ᶜ
  have hfin : (spikes n).Finite := finite_range _
  have ho : IsOpen U := (isOpen_Iio.preimage (continuous_apply 0)).inter
    (hfin.sdiff (t := {spike k})).isClosed.isOpen_compl
  have he : Subtype.val ⁻¹' U = ({z} : Set (kept n)) := by
    ext x
    rw [mem_singleton_iff]
    change (x.val 0 < 1 / 2 ∧ ¬ (x.val ∈ spikes n ∧ x.val ∉ {spike k})) ↔ x = z
    constructor
    · rintro ⟨h0, hs⟩
      apply Subtype.ext
      change x.val = spike k
      rcases x.property with hb | hk
      · rw [hb.2.1] at h0
        norm_num at h0
      · by_contra hn
        exact hs ⟨hk, hn⟩
    · rintro rfl
      change spike k 0 < 1 / 2 ∧ ¬ (spike k ∈ spikes n ∧ spike k ∉ {spike k})
      norm_num [spike_apply_zero]
  change IsOpen ({z} : Set (kept n))
  rw [← he]
  exact ho.preimage continuous_subtype_val

private lemma card_isolated_kept (n : ℕ) : Nat.card (isolated (kept n)) = n := by
  let f (k : Fin n) : isolated (kept n) := ⟨⟨spike k, Or.inr (mem_range_self k)⟩, spike_isolated n k⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact Fin.ext (spike_injective (congrArg (fun z : isolated (kept n) => z.val.val) h))
    · intro z
      rcases z.val.property with hb | ⟨k, hk⟩
      · exact (nonisolated_of_bulk (fun _ h => Or.inl h) z.val hb z.property).elim
      · exact ⟨k, Subtype.ext (Subtype.ext hk)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_fin n)

private def badHomeomorphKept (n : ℕ) : bad (model n) ≃ₜ kept n := by
  have he : bad (model n) = {x : model n | x.val ∈ kept n} := by
    ext x
    exact (bad_iff_corners n x).trans (mem_kept_iff n x).symm
  exact (Homeomorph.setCongr he).trans (nestedHomeomorph (kept_subset_model n))

private lemma model_distinct {i j : ℕ} (h : i ≠ j) : ¬ Nonempty (model i ≃ₜ model j) := by
  rintro ⟨e⟩
  let f := (badHomeomorphKept i).symm.trans
    ((e.subtype (bad_iff_homeomorph e)).trans (badHomeomorphKept j))
  have hf (x : kept i) : x ∈ isolated (kept i) ↔ f x ∈ isolated (kept j) := by
    change IsOpen ({x} : Set (kept i)) ↔ IsOpen ({f x} : Set (kept j))
    rw [← image_singleton]
    exact f.isOpen_image.symm
  have hc := Nat.card_congr (f.subtype hf).toEquiv
  rw [card_isolated_kept i, card_isolated_kept j] at hc
  exact h hc

end OMA.ConvexCube

open OMA.ConvexCube in
theorem OMA.solution : type_of% @OMA.S_mo_156721.main := by
  refine ⟨fun n => TopCat.of (model n), ?_, ?_⟩
  · intro n
    refine ⟨Ambient, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      model n, model_convex n, model_infinite_span n, model_not_locallyCompact n,
      model_not_polish n, ⟨Homeomorph.refl _⟩⟩
  · intro i j hij
    exact model_distinct hij
