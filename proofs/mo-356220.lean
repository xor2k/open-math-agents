import OMAStatements.S_mo_356220

/-!
The transfinite avoidance argument is due to Andreas Blass and Will Brian
in the discussion of MathOverflow 356220. Closed weakly monotone sets
provide the family to avoid. The open coloring uses Noah Schweber's
observation that strictly negative slopes form an open relation.
-/

open Cardinal Set
open OMA.S_mo_356220

namespace OMA.Mo356220

universe u

private def coordinateProduct (p q : Plane) : ℝ :=
  (q.2 - p.2) * (q.1 - p.1)

private theorem slope_nonneg_iff (p q : Plane) :
    0 ≤ (q.2 - p.2) / (q.1 - p.1) ↔ 0 ≤ coordinateProduct p q := by
  rw [coordinateProduct, div_nonneg_iff, mul_nonneg_iff]

private theorem slope_neg_iff (p q : Plane) :
    (q.2 - p.2) / (q.1 - p.1) < 0 ↔ coordinateProduct p q < 0 := by
  rw [coordinateProduct, div_neg_iff, mul_neg_iff]

private theorem coordinateProduct_comm (p q : Plane) :
    coordinateProduct p q = coordinateProduct q p := by
  unfold coordinateProduct
  ring

private theorem continuous_coordinateProduct :
    Continuous (fun pq : Plane × Plane ↦ coordinateProduct pq.1 pq.2) :=
  (continuous_snd.snd.sub continuous_fst.snd).mul
    (continuous_snd.fst.sub continuous_fst.fst)

private def WeakUpward (S : Set Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, 0 ≤ coordinateProduct p q

private def WeakDownward (S : Set Plane) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, coordinateProduct p q ≤ 0

private theorem upward_weak {S : Set Plane} (h : Upward S) : WeakUpward S := by
  intro p hp q hq
  by_cases hpq : p = q
  · simp [hpq, coordinateProduct]
  · exact (slope_nonneg_iff p q).mp (h p hp q hq hpq).2

private theorem downward_weak {S : Set Plane} (h : Downward S) : WeakDownward S := by
  intro p hp q hq
  by_cases hfst : p.1 = q.1
  · simp [coordinateProduct, hfst]
  · rcases h p hp q hq (fun hpq ↦ hfst (congrArg Prod.fst hpq)) with heq | hneg
    · exact (hfst heq).elim
    · exact ((slope_neg_iff p q).mp hneg).le

private theorem pair_property_closure {R : Set (Plane × Plane)} (hR : IsClosed R)
    {S : Set Plane} (hS : ∀ p ∈ S, ∀ q ∈ S, (p, q) ∈ R) :
    ∀ p ∈ closure S, ∀ q ∈ closure S, (p, q) ∈ R := by
  have hsub : S ×ˢ S ⊆ R := fun p hp ↦ hS p.1 hp.1 p.2 hp.2
  have h := closure_minimal hsub hR
  rw [closure_prod_eq] at h
  exact fun _ hp _ hq ↦ h (mk_mem_prod hp hq)

private theorem closure_weakUpward {S : Set Plane} (h : WeakUpward S) :
    WeakUpward (closure S) :=
  pair_property_closure (isClosed_le continuous_const continuous_coordinateProduct) h

private theorem closure_weakDownward {S : Set Plane} (h : WeakDownward S) :
    WeakDownward (closure S) :=
  pair_property_closure (isClosed_le continuous_coordinateProduct continuous_const) h

private theorem upward_subset {S T : Set Plane} (hST : S ⊆ T) (hT : Upward T) :
    Upward S :=
  fun p hp q hq hpq ↦ hT p (hST hp) q (hST hq) hpq

private theorem downward_subset {S T : Set Plane} (hST : S ⊆ T) (hT : Downward T) :
    Downward S :=
  fun p hp q hq hpq ↦ hT p (hST hp) q (hST hq) hpq

private def verticalFiber (S : Set Plane) (x : ℝ) : Set ℝ :=
  {y | (x, y) ∈ S}

private def multipleFibers (S : Set Plane) : Set ℝ :=
  {x | ∃ a b : ℝ, a < b ∧ a ∈ verticalFiber S x ∧ b ∈ verticalFiber S x}

private theorem verticalFiber_subsingleton {S : Set Plane} {x : ℝ}
    (hx : x ∉ multipleFibers S) : (verticalFiber S x).Subsingleton := by
  intro a ha b hb
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (hx ⟨a, b, hab, ha, hb⟩).elim
  · exact hab
  · exact (hx ⟨b, a, hba, hb, ha⟩).elim

/-- The gaps between two heights in different vertical fibers are disjoint. -/
private theorem countable_multipleFibers {S : Set Plane} (hS : WeakUpward S ∨ WeakDownward S) :
    (multipleFibers S).Countable := by
  classical
  have hgaps (x : multipleFibers S) :
      ∃ a b : ℝ, a < b ∧ ((x : ℝ), a) ∈ S ∧ ((x : ℝ), b) ∈ S := x.2
  choose a b hab ha hb using hgaps
  have hrat (x : multipleFibers S) : ∃ r : ℚ, a x < (r : ℝ) ∧ (r : ℝ) < b x :=
    exists_rat_btwn (hab x)
  choose r har hrb using hrat
  have hne (x y : multipleFibers S) (hxy : (x : ℝ) < y) : r x ≠ r y := by
    intro heq
    have hc : (r x : ℝ) = r y := congrArg (fun t : ℚ ↦ (t : ℝ)) heq
    rcases hS with hup | hdown
    · have hsep : b x ≤ a y := sub_nonneg.mp
        (nonneg_of_mul_nonneg_left (hup (x, b x) (hb x) (y, a y) (ha y)) (sub_pos.mpr hxy))
      exact ((hrb x).trans_le hsep).not_ge (by simpa only [← hc] using (har y).le)
    · have hsep : b y ≤ a x := sub_nonpos.mp
        (nonpos_of_mul_nonpos_left (hdown (x, a x) (ha x) (y, b y) (hb y)) (sub_pos.mpr hxy))
      exact ((hrb y).trans_le hsep).not_ge (by simpa only [hc] using (har x).le)
  have hinj : Function.Injective r := by
    intro x y heq
    rcases lt_trichotomy (x : ℝ) (y : ℝ) with h | h | h
    · exact (hne x y h heq).elim
    · exact Subtype.ext h
    · exact (hne y x h heq.symm).elim
  exact hinj.countable

private abbrev ClosedMonotone :=
  {S : Set Plane // IsClosed S ∧ (WeakUpward S ∨ WeakDownward S)}

/-- Closed sets in the plane belong to its countably generated Borel sigma-algebra. -/
private theorem card_closedMonotone : #ClosedMonotone = 𝔠 := by
  apply le_antisymm
  · have hmeasurable : #{S : Set Plane | MeasurableSet S} ≤ 𝔠 := by
      obtain ⟨B, hB, hgen⟩ :=
        (inferInstance : MeasurableSpace.CountablyGenerated Plane).isCountablyGenerated
      rw [hgen]
      exact MeasurableSpace.cardinal_measurableSet_le_continuum
        ((le_aleph0_iff_set_countable.mpr hB).trans aleph0_lt_continuum.le)
    let f : ClosedMonotone → {S : Set Plane | MeasurableSet S} :=
      fun S ↦ ⟨S, S.2.1.measurableSet⟩
    have hf : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (fun T : {S : Set Plane | MeasurableSet S} ↦ T.val) h)
    exact (mk_le_of_injective hf).trans hmeasurable
  · let f (x : ℝ) : ClosedMonotone := ⟨{(x, 0)}, isClosed_singleton, Or.inl (by
      intro p hp q hq
      rw [mem_singleton_iff.mp hp, mem_singleton_iff.mp hq]
      simp [coordinateProduct])⟩
    have hf : Function.Injective f := by
      intro x y h
      have hxy : ({(x, 0)} : Set Plane) = {(y, 0)} := congrArg Subtype.val h
      exact congrArg Prod.fst (singleton_eq_singleton_iff.mp hxy)
    rw [← mk_real]
    exact mk_le_of_injective hf

private theorem mk_iUnion_lt_continuum {I X : Type} (hI : #I < 𝔠)
    (F : I → Set X) (hF : ∀ i, #(F i) ≤ ℵ₀) : #(⋃ i, F i) < 𝔠 := by
  calc
    #(⋃ i, F i) ≤ #I * ⨆ i, #(F i) := mk_iUnion_le F
    _ ≤ #I * ℵ₀ := by
      gcongr
      exact ciSup_le' hF
    _ < 𝔠 := mul_lt_of_lt aleph0_lt_continuum.le hI aleph0_lt_continuum

private theorem exists_real_notMem {E : Set ℝ} (hE : #E < 𝔠) : ∃ x, x ∉ E := by
  by_contra! h
  rw [eq_univ_of_forall h, mk_univ, mk_real] at hE
  exact (lt_irrefl _ hE)

/-- First avoid all columns with multiple heights, then avoid the remaining heights. -/
private theorem exists_avoiding {I : Type} (hI : #I < 𝔠) (F : I → ClosedMonotone)
    (P : Set ℝ) (hP : #P < 𝔠) : ∃ p : Plane, p.1 ∉ P ∧ ∀ i, p ∉ (F i).val := by
  let B : Set ℝ := ⋃ i, multipleFibers (F i).val
  have hB : #B < 𝔠 := mk_iUnion_lt_continuum hI _ fun i ↦
    le_aleph0_iff_set_countable.mpr (countable_multipleFibers (F i).2.2)
  obtain ⟨x, hx⟩ := exists_real_notMem
    ((mk_union_le P B).trans_lt (add_lt_of_lt aleph0_lt_continuum.le hP hB))
  have hfiber (i : I) : (verticalFiber (F i).val x).Subsingleton :=
    verticalFiber_subsingleton (fun h ↦ hx (Or.inr (mem_iUnion.mpr ⟨i, h⟩)))
  obtain ⟨y, hy⟩ := exists_real_notMem
    (mk_iUnion_lt_continuum hI (fun i ↦ verticalFiber (F i).val x) fun i ↦
      (mk_le_one_iff_set_subsingleton.mpr (hfiber i)).trans one_lt_aleph0.le)
  exact ⟨(x, y), fun h ↦ hx (Or.inl h), fun i h ↦ hy (mem_iUnion.mpr ⟨i, h⟩)⟩

/-- Countable horizontal and vertical sets can be adjoined to supply both witnesses. -/
private theorem exception_of_CH (hCH : Cardinal.continuum.{u} = aleph.{u} 1)
    {S : Set Plane} (hcard : #S = 𝔠)
    (hsmall : ∀ T : Set Plane, T ⊆ S → (Upward T ∨ Downward T) → #T < 𝔠) :
    ∃ U : Set Plane, IsException U := by
  let a : ℕ → Plane := fun n ↦ (n, 0)
  let b : ℕ → Plane := fun n ↦ (0, n)
  have ha : Function.Injective a := fun _ _ h ↦ Nat.cast_injective (congrArg Prod.fst h)
  have hb : Function.Injective b := fun _ _ h ↦ Nat.cast_injective (congrArg Prod.snd h)
  refine ⟨S ∪ (range a ∪ range b), ?_, ?_, range a, range b,
    subset_union_left.trans subset_union_right, subset_union_right.trans subset_union_right,
    countable_range a, infinite_range_of_injective ha, countable_range b,
    infinite_range_of_injective hb, ?_, ?_⟩
  · intro h
    have hc : #S ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr (h.mono subset_union_left)
    rw [hcard] at hc
    exact aleph0_lt_continuum.not_ge hc
  · intro T hT hm
    have hCH0 : Cardinal.continuum.{0} = aleph.{0} 1 := by
      apply Cardinal.lift_inj.{0, u}.mp
      simpa only [lift_continuum, lift_aleph, Ordinal.lift_one] using hCH
    have hTS : (T ∩ S).Countable := by
      apply le_aleph0_iff_set_countable.mp ∘ lt_aleph_one_iff.mp
      rw [← hCH0]
      exact hsmall _ inter_subset_right
        (hm.imp (upward_subset inter_subset_left) (downward_subset inter_subset_left))
    refine (hTS.union ((countable_range a).union (countable_range b))).mono ?_
    intro p hp
    rcases hT hp with hpS | hpab
    · exact Or.inl ⟨hp, hpS⟩
    · exact Or.inr hpab
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
    exact ⟨fun h ↦ hmn (Prod.ext h rfl), by simp [a]⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    exact Or.inl rfl

/-- The initial ordinal indexing follows `Erdos593.erdos_593` and the recursive choice
follows `mo-264599`.
Each new point avoids the closed set at its stage and all earlier ones. -/
private theorem continuum_example :
    ∃ S : Set Plane, #S = 𝔠 ∧
      ∀ T : Set Plane, T ⊆ S → (Upward T ∨ Downward T) → #T < 𝔠 := by
  classical
  let I := Cardinal.continuum.{0}.ord.ToType
  have hI : #I = 𝔠 := mk_ord_toType _
  obtain ⟨e⟩ : Nonempty (I ≃ ClosedMonotone) := Cardinal.eq.mp (hI.trans card_closedMonotone.symm)
  have hord : (#I).ord = Ordinal.type ((· < ·) : I → I → Prop) :=
    (congrArg Cardinal.ord hI).trans (Ordinal.type_toType _).symm
  have hIio (i : I) : #(Iio i) < 𝔠 := (mk_Iio_lt i hord).trans_eq hI
  have hIic (i : I) : #(Iic i) < 𝔠 := by
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_lt_of_lt aleph0_lt_continuum.le (hIio i)
      (one_lt_aleph0.trans aleph0_lt_continuum))
  let chooseNext (i : I) (prev : ∀ j : I, j < i → Plane) (p : Plane) :=
    p.1 ∉ range (fun j : Iio i ↦ (prev j j.2).1) ∧ ∀ j : Iic i, p ∉ (e j).val
  have hexists (i : I) (prev : ∀ j : I, j < i → Plane) :
      ∃ p, chooseNext i prev p := by
    let P := range (fun j : Iio i ↦ (prev j j.2).1)
    have hP : #P < 𝔠 := mk_range_le.trans_lt (hIio i)
    exact exists_avoiding (hIic i) (fun j : Iic i ↦ e j) P hP
  let step (i : I) (prev : ∀ j : I, j < i → Plane) := Classical.choose (hexists i prev)
  let f : I → Plane := wellFounded_lt.fix step
  have hf (i : I) : chooseNext i (fun j _ ↦ f j) (f i) := by
    rw [show f i = step i (fun j _ ↦ f j) from wellFounded_lt.fix_eq step i]
    exact Classical.choose_spec (hexists i (fun j _ ↦ f j))
  have hne (i j : I) (hij : i < j) : f i ≠ f j := by
    intro heq
    exact (hf j).1 ⟨⟨i, hij⟩, congrArg Prod.fst heq⟩
  have hinj : Function.Injective f := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hne i j hij heq).elim
    · exact hij
    · exact (hne j i hji heq.symm).elim
  refine ⟨range f, (mk_range_eq f hinj).trans hI, ?_⟩
  intro T hT hm
  let C : ClosedMonotone := ⟨closure T, isClosed_closure,
    hm.imp (fun h ↦ closure_weakUpward (upward_weak h))
      (fun h ↦ closure_weakDownward (downward_weak h))⟩
  let j := e.symm C
  have hsub : T ⊆ f '' Iio j := by
    intro p hp
    obtain ⟨i, rfl⟩ := hT hp
    have hmem : f i ∈ (e j).val := by
      simpa only [j, Equiv.apply_symm_apply] using (subset_closure hp : f i ∈ C.val)
    have hij : i < j := lt_of_not_ge (fun h ↦ (hf i).2 ⟨j, h⟩ hmem)
    exact ⟨i, hij, rfl⟩
  exact ((mk_le_mk_of_subset hsub).trans mk_image_le).trans_lt (hIio j)

/-- A weakly upward set consists of an upward set and countably many vertical fibers. -/
private theorem countable_weakUpward_subset {S T : Set Plane}
    (hmono : ∀ U : Set Plane, U ⊆ S → (Upward U ∨ Downward U) → U.Countable)
    (hTS : T ⊆ S) (hUp : WeakUpward T) : T.Countable := by
  let good : Set Plane := {p ∈ T | p.1 ∉ multipleFibers T}
  let fiber (x : ℝ) : Set Plane := {p ∈ T | p.1 = x}
  have hgood : good.Countable := by
    apply hmono _ (fun _ hp ↦ hTS hp.1)
    left
    intro p hp q hq hpq
    refine ⟨?_, (slope_nonneg_iff p q).mpr (hUp p hp.1 q hq.1)⟩
    intro heq
    have hpy : p.2 ∈ verticalFiber T p.1 := hp.1
    have hqy : q.2 ∈ verticalFiber T p.1 := by
      rw [heq]
      exact hq.1
    exact hpq (Prod.ext heq (verticalFiber_subsingleton hp.2 hpy hqy))
  have hfiber (x : ℝ) : (fiber x).Countable := by
    apply hmono _ (fun _ hp ↦ hTS hp.1)
    right
    intro p hp q hq _
    exact Or.inl (hp.2.trans hq.2.symm)
  have hbad := (countable_multipleFibers (Or.inl hUp)).biUnion fun x _ ↦ hfiber x
  refine (hgood.union hbad).mono ?_
  intro p hp
  by_cases hm : p.1 ∈ multipleFibers T
  · exact Or.inr (mem_iUnion₂.mpr ⟨p.1, hm, hp, rfl⟩)
  · exact Or.inl ⟨hp, hm⟩

private theorem no_exception_of_OCA (hOCA : OpenColoringAxiom) :
    ¬ ∃ S : Set Plane, IsException S := by
  rintro ⟨S, hSc, hmono, -⟩
  let R (p q : S) : Prop := coordinateProduct p.val q.val < 0
  have hopen : IsOpen {pq : S × S | R pq.1 pq.2} := by
    exact isOpen_lt (continuous_coordinateProduct.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hirrefl (p : S) : ¬ R p p := by simp [R, coordinateProduct]
  have hsymm (p q : S) (h : R p q) : R q p := by
    change coordinateProduct q.val p.val < 0
    rw [coordinateProduct_comm]
    exact h
  have hsub (A : Set S) : Subtype.val '' A ⊆ S := by
    rintro _ ⟨p, _, rfl⟩
    exact p.2
  have hcount {A : Set S} (h : (Subtype.val '' A).Countable) : A.Countable :=
    countable_of_injective_of_countable_image Subtype.val_injective.injOn h
  rcases hOCA S R hopen hirrefl hsymm with ⟨C, hC, hClique⟩ | ⟨C, hCover, hIndependent⟩
  · apply hC
    apply hcount
    apply hmono _ (hsub _)
    right
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact Or.inr ((slope_neg_iff p q).mpr (hClique p hp q hq (fun h ↦ hpq (congrArg Subtype.val h))))
  · have hC (n : ℕ) : (C n).Countable := by
      apply hcount
      apply countable_weakUpward_subset hmono (hsub _)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      by_cases hpq : p = q
      · simp [hpq, coordinateProduct]
      · exact le_of_not_gt (hIndependent n p hp q hq hpq)
    have hc := countable_iUnion hC
    rw [hCover] at hc
    exact hSc (countable_univ_iff.mp hc)

end OMA.Mo356220

theorem OMA.solution : type_of% @OMA.S_mo_356220.main := by
  refine ⟨OMA.Mo356220.continuum_example, ?_, OMA.Mo356220.no_exception_of_OCA⟩
  · intro hCH
    obtain ⟨S, hcard, hsmall⟩ := OMA.Mo356220.continuum_example
    exact OMA.Mo356220.exception_of_CH hCH hcard hsmall
