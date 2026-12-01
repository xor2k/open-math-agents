import OMAStatements.S_mo_413215

open Set Function Topology TopologicalSpace
open OMA.S_mo_413215

namespace OMA.Mo413215

private lemma open_u : IsOpen ({M.u} : Set M) :=
  isOpen_generateFrom_of_mem (by simp)

private lemma open_v : IsOpen ({M.v} : Set M) :=
  isOpen_generateFrom_of_mem (by simp)

private lemma open_left : IsOpen ({M.a, M.u} : Set M) :=
  isOpen_generateFrom_of_mem (by simp)

private lemma open_right : IsOpen ({M.v, M.b} : Set M) :=
  isOpen_generateFrom_of_mem (by simp)

private lemma open_middle : IsOpen ({M.u, M.x, M.v} : Set M) :=
  isOpen_generateFrom_of_mem (by simp)

private lemma continuous_to_M {X : Type*} [TopologicalSpace X] {f : X → M}
    (hu : IsOpen (f ⁻¹' {M.u})) (hv : IsOpen (f ⁻¹' {M.v}))
    (hl : IsOpen (f ⁻¹' {M.a, M.u})) (hr : IsOpen (f ⁻¹' {M.v, M.b}))
    (hm : IsOpen (f ⁻¹' {M.u, M.x, M.v})) : Continuous f := by
  apply continuous_generateFrom_iff.mpr
  intro s hs
  simp only [mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  exacts [hu, hv, hl, hr, hm]

private lemma continuous_to_lambda {X : Type*} [TopologicalSpace X] {f : X → Lambda} :
    Continuous f ↔ IsClosed (f ⁻¹' {Lambda.a}) ∧ IsClosed (f ⁻¹' {Lambda.b}) := by
  have ha : ({Lambda.a} : Set Lambda)ᶜ = {Lambda.b, Lambda.center} := by
    ext z
    cases z <;> simp
  have hb : ({Lambda.b} : Set Lambda)ᶜ = {Lambda.a, Lambda.center} := by
    ext z
    cases z <;> simp
  have hm : ({Lambda.center} : Set Lambda) =
      {Lambda.a, Lambda.center} ∩ {Lambda.b, Lambda.center} := by
    ext z
    cases z <;> simp
  constructor
  · intro hf
    exact ⟨isOpen_compl_iff.mp (by
      rw [← preimage_compl, ha]
      exact hf.isOpen_preimage _ (isOpen_generateFrom_of_mem (by simp))),
      isOpen_compl_iff.mp (by
        rw [← preimage_compl, hb]
        exact hf.isOpen_preimage _ (isOpen_generateFrom_of_mem (by simp)))⟩
  · rintro ⟨hfa, hfb⟩
    have hoa : IsOpen (f ⁻¹' {Lambda.b, Lambda.center}) := by
      rw [← ha, preimage_compl]
      exact hfa.isOpen_compl
    have hob : IsOpen (f ⁻¹' {Lambda.a, Lambda.center}) := by
      rw [← hb, preimage_compl]
      exact hfb.isOpen_compl
    apply continuous_generateFrom_iff.mpr
    intro s hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · rw [hm, preimage_inter]
      exact hob.inter hoa
    · exact hob
    · exact hoa

private lemma collapse_continuous : Continuous collapse := by
  apply continuous_to_lambda.mpr
  constructor
  · apply isOpen_compl_iff.mp
    convert open_middle.union open_right using 1
    ext z
    cases z <;> simp [collapse]
  · apply isOpen_compl_iff.mp
    convert open_middle.union open_left using 1
    ext z
    cases z <;> simp [collapse]

/-- Lifting maps into the two-point subspace `{u, x}` extends every open set. -/
private lemma inducing_of_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {i : A → B} (hi : Continuous i) (h : LiftProperty i collapse) : IsInducing i := by
  classical
  refine ⟨TopologicalSpace.ext ?_⟩
  funext s
  apply propext
  change IsOpen s ↔ ∃ U, IsOpen U ∧ i ⁻¹' U = s
  refine ⟨?_, ?_⟩
  · intro hs
    let top : A → M := fun z => if z ∈ s then M.u else M.x
    have hu : top ⁻¹' {M.u} = s := by
      ext z
      by_cases hz : z ∈ s <;> simp [top, hz]
    have hv : top ⁻¹' {M.v} = ∅ := by
      ext z
      by_cases hz : z ∈ s <;> simp [top, hz]
    have hl : top ⁻¹' {M.a, M.u} = s := by
      ext z
      by_cases hz : z ∈ s <;> simp [top, hz]
    have hr : top ⁻¹' {M.v, M.b} = ∅ := by
      ext z
      by_cases hz : z ∈ s <;> simp [top, hz]
    have hm : top ⁻¹' {M.u, M.x, M.v} = univ := by
      ext z
      by_cases hz : z ∈ s <;> simp [top, hz]
    have htop : Continuous top := continuous_to_M (hu ▸ hs) (hv ▸ isOpen_empty)
      (hl ▸ hs) (hr ▸ isOpen_empty) (hm ▸ isOpen_univ)
    obtain ⟨lift, hlift, hli, _⟩ := h top (fun _ => Lambda.center) htop continuous_const (by
      funext z
      by_cases hz : z ∈ s <;> simp [top, hz, collapse])
    exact ⟨lift ⁻¹' {M.u}, hlift.isOpen_preimage _ open_u, by
      rw [← preimage_comp, hli, hu]⟩
  · rintro ⟨U, hU, rfl⟩
    exact hi.isOpen_preimage _ hU

/-- A lift over the map with a singleton end fibre separates that point from the range. -/
private lemma closedRange_of_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T1Space B] {i : A → B} (h : LiftProperty i collapse) : IsClosed (range i) := by
  classical
  apply isClosed_of_closure_subset
  intro y hy
  by_contra hyi
  let bottom : B → Lambda := fun z => if z = y then Lambda.a else Lambda.center
  have hbottom : Continuous bottom := by
    apply continuous_to_lambda.mpr
    have ha : bottom ⁻¹' {Lambda.a} = {y} := by
      ext z
      by_cases hz : z = y <;> simp [bottom, hz]
    have hb : bottom ⁻¹' {Lambda.b} = ∅ := by
      ext z
      by_cases hz : z = y <;> simp [bottom, hz]
    rw [ha, hb]
    exact ⟨isClosed_singleton, isClosed_empty⟩
  have hiy (x : A) : i x ≠ y := fun he => hyi ⟨x, he⟩
  obtain ⟨lift, hlift, hli, hpl⟩ := h (fun _ => M.x) bottom continuous_const hbottom (by
    funext x
    simp [bottom, collapse, hiy x])
  have hyLift : lift y = M.a := by
    have he : collapse (lift y) = Lambda.a := by
      simpa [bottom] using congrFun hpl y
    cases hz : lift y <;> simp_all [collapse]
  obtain ⟨z, hz, x, rfl⟩ := mem_closure_iff.mp hy (lift ⁻¹' {M.a, M.u})
    (hlift.isOpen_preimage _ open_left) (by simp [hyLift])
  have hxl : lift (i x) = M.x := congrFun hli x
  simp [hxl] at hz

/-- An open set with a prescribed trace can contain one closed fibre and avoid the other. -/
private lemma openForSide {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {i : A → B} (hi : IsClosedEmbedding i) {s t : Set A} {P Q : Set B}
    (hs : IsOpen s) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    (hPs : i ⁻¹' P ⊆ s) (hQt : i ⁻¹' Q ⊆ t) (hst : Disjoint s t) :
    ∃ U : Set B, IsOpen U ∧ P ∪ i '' s ⊆ U ∧ i ⁻¹' U = s ∧ Disjoint U (Q ∪ i '' t) := by
  have hsQ := hst.mono_right hQt
  refine ⟨(Q ∪ i '' sᶜ)ᶜ, (hQ.union (hi.isClosedMap _ hs.isClosed_compl)).isOpen_compl,
    ?_, ?_, ?_⟩
  · intro y hy
    rcases hy with hyP | ⟨x, hxs, rfl⟩
    · rintro (hyQ | ⟨x, hxs, rfl⟩)
      · exact disjoint_left.mp hPQ hyP hyQ
      · exact hxs (hPs hyP)
    · rintro (hxQ | ⟨z, hzs, he⟩)
      · exact disjoint_left.mp hsQ hxs hxQ
      · exact hzs (hi.injective he ▸ hxs)
  · rw [preimage_compl, preimage_union, preimage_image_eq _ hi.injective, compl_union, compl_compl]
    exact inter_eq_right.mpr (fun x hx hxQ => disjoint_left.mp hsQ hx hxQ)
  · refine disjoint_left.mpr fun y hy hyQt => ?_
    rcases hyQt with hyQ | ⟨x, hxt, rfl⟩
    · exact hy (Or.inl hyQ)
    · exact hy (Or.inr ⟨x, fun hxs => disjoint_left.mp hst hxs hxt, rfl⟩)

/-- Each side avoids the closure of the other because it has an open neighbourhood
disjoint from the other side. -/
private lemma disjoint_closure_of_open {X : Type*} [TopologicalSpace X]
    {S T U : Set X} (hU : IsOpen U) (hSU : S ⊆ U) (hUT : Disjoint U T) :
    Disjoint S (closure T) := by
  refine disjoint_left.mpr fun x hx hxt => ?_
  exact closure_minimal (fun y hy hyU => disjoint_left.mp hUT hyU hy)
    hU.isClosed_compl hxt (hSU hx)

private lemma lift_of_closedEmbedding {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompletelyNormalSpace B] {i : A → B} (hi : IsClosedEmbedding i) :
    LiftProperty i collapse := by
  classical
  intro top bottom ht hb square
  let P := bottom ⁻¹' ({Lambda.a} : Set Lambda)
  let Q := bottom ⁻¹' ({Lambda.b} : Set Lambda)
  let L := top ⁻¹' ({M.a, M.u} : Set M)
  let R := top ⁻¹' ({M.v, M.b} : Set M)
  have hP : IsClosed P := (continuous_to_lambda.mp hb).1
  have hQ : IsClosed Q := (continuous_to_lambda.mp hb).2
  have hPQ : Disjoint P Q := by
    refine disjoint_left.mpr fun y hyP hyQ => ?_
    have ha : bottom y = Lambda.a := hyP
    have hb' : bottom y = Lambda.b := hyQ
    exact Lambda.noConfusion (ha.symm.trans hb')
  have htrace (z : A) : collapse (top z) = bottom (i z) := congrFun square z
  have hPL : i ⁻¹' P ⊆ L := by
    intro z hz
    have he : collapse (top z) = Lambda.a := (htrace z).trans hz
    cases ht' : top z <;> simp_all [collapse, L]
  have hQR : i ⁻¹' Q ⊆ R := by
    intro z hz
    have he : collapse (top z) = Lambda.b := (htrace z).trans hz
    cases ht' : top z <;> simp_all [collapse, R]
  have hLR : Disjoint L R := by
    refine disjoint_left.mpr fun z hzL hzR => ?_
    cases ht' : top z <;> simp_all [L, R]
  obtain ⟨U, hU, hLU, hUi, hUQR⟩ := openForSide hi (s := L)
    (ht.isOpen_preimage _ open_left) hQ hPQ hPL hQR hLR
  obtain ⟨V, hV, hRV, hVi, hVPL⟩ := openForSide hi (s := R)
    (ht.isOpen_preimage _ open_right) hP hPQ.symm hQR hPL hLR.symm
  obtain ⟨N, W, hN, hW, hLN, hRW, hNW⟩ := separatedNhds_iff_disjoint.mpr
    (completely_normal (disjoint_closure_of_open hV hRV hVPL).symm
      (disjoint_closure_of_open hU hLU hUQR))
  let left := N ∩ U
  let right := W ∩ V
  have hleft : IsOpen left := hN.inter hU
  have hright : IsOpen right := hW.inter hV
  have hPleft : P ⊆ left := fun _ hz => ⟨hLN (Or.inl hz), hLU (Or.inl hz)⟩
  have hQright : Q ⊆ right := fun _ hz => ⟨hRW (Or.inl hz), hRV (Or.inl hz)⟩
  have hdis : Disjoint left right := hNW.mono inter_subset_left inter_subset_left
  have hlefti (z : A) : i z ∈ left ↔ z ∈ L := by
    change (i z ∈ N ∧ z ∈ i ⁻¹' U) ↔ z ∈ L
    rw [← hUi]
    exact ⟨And.right, fun hz => ⟨hLN (Or.inr ⟨z, hUi ▸ hz, rfl⟩), hz⟩⟩
  have hrighti (z : A) : i z ∈ right ↔ z ∈ R := by
    change (i z ∈ W ∧ z ∈ i ⁻¹' V) ↔ z ∈ R
    rw [← hVi]
    exact ⟨And.right, fun hz => ⟨hRW (Or.inr ⟨z, hVi ▸ hz, rfl⟩), hz⟩⟩
  let center := bottom ⁻¹' ({Lambda.center} : Set Lambda)
  have hcenter : IsOpen center :=
    hb.isOpen_preimage _ (isOpen_generateFrom_of_mem (by simp))
  let lift : B → M := fun y => match bottom y with
    | .a => .a
    | .b => .b
    | .center => if y ∈ left then .u else if y ∈ right then .v else .x
  have classifications (y : B) :
      (lift y ∈ ({M.a, M.u} : Set M) ↔ y ∈ left) ∧
      (lift y ∈ ({M.v, M.b} : Set M) ↔ y ∈ right) ∧
      (lift y ∈ ({M.u} : Set M) ↔ y ∈ left ∩ center) ∧
      (lift y ∈ ({M.v} : Set M) ↔ y ∈ right ∩ center) ∧
      (lift y ∈ ({M.u, M.x, M.v} : Set M) ↔ y ∈ center) := by
    cases he : bottom y with
    | a =>
      have hl := hPleft (show y ∈ P from he)
      have hr := disjoint_left.mp hdis hl
      simp [lift, he, center, hl, hr]
    | b =>
      have hr := hQright (show y ∈ Q from he)
      have hl := disjoint_left.mp hdis.symm hr
      simp [lift, he, center, hl, hr]
    | center =>
      by_cases hl : y ∈ left
      · have hr := disjoint_left.mp hdis hl
        simp [lift, he, center, hl, hr]
      · by_cases hr : y ∈ right <;> simp [lift, he, center, hl, hr]
  refine ⟨lift, continuous_to_M ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · convert hleft.inter hcenter using 1
    exact Set.ext fun y => (classifications y).2.2.1
  · convert hright.inter hcenter using 1
    exact Set.ext fun y => (classifications y).2.2.2.1
  · convert hleft using 1
    exact Set.ext fun y => (classifications y).1
  · convert hright using 1
    exact Set.ext fun y => (classifications y).2.1
  · convert hcenter using 1
    exact Set.ext fun y => (classifications y).2.2.2.2
  · funext z
    have hl := hlefti z
    have hr := hrighti z
    have he := (htrace z).symm
    change lift (i z) = top z
    cases ht' : top z <;> simp_all [lift, collapse, L, R]
  · funext y
    change collapse (lift y) = bottom y
    cases he : bottom y with
    | a | b => simp [lift, he, collapse]
    | center =>
      by_cases hl : y ∈ left <;> by_cases hr : y ∈ right <;> simp [lift, he, hl, hr, collapse]

private lemma endpoints_finite : ({0, 1} : Set ℝ).Finite :=
  (finite_singleton 1).insert 0

/-- A continuous map from the real line to a discrete space cannot separate its endpoints. -/
private lemma no_projection_lift : ¬ LiftProperty endInclusion projection := by
  classical
  let : Finite ↥({0, 1} : Set ℝ) := endpoints_finite.to_subtype
  let : DiscreteTopology TwoPoint := discreteTopology_bot TwoPoint
  let top : ↥({0, 1} : Set ℝ) → TwoPoint :=
    fun z => if z.val = 0 then TwoPoint.zero else TwoPoint.one
  intro h
  obtain ⟨lift, hlift, hli, _⟩ :=
    h top (fun _ => ()) continuous_of_discreteTopology continuous_const rfl
  let z : ↥({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let o : ↥({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have hz : lift 0 = TwoPoint.zero := by
    simpa [endInclusion, z, top] using congrFun hli z
  have ho : lift 1 = TwoPoint.one := by
    simpa [endInclusion, o, top] using congrFun hli o
  have he : lift 0 = lift 1 := PreconnectedSpace.constant inferInstance hlift
  rw [hz, ho] at he
  exact TwoPoint.noConfusion he

end OMA.Mo413215

open OMA.Mo413215 in
theorem OMA.solution : type_of% @OMA.S_mo_413215.main := by
  refine ⟨collapse_continuous, ?_, ?_, no_projection_lift⟩
  · intro A B _ _ _ _ _ i hi
    refine ⟨?_, lift_of_closedEmbedding⟩
    intro h
    have hind := inducing_of_lift hi h
    exact ⟨⟨hind, hind.injective⟩, closedRange_of_lift h⟩
  · exact lift_of_closedEmbedding endpoints_finite.isClosed.isClosedEmbedding_subtypeVal
