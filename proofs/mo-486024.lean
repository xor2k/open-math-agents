import OMAStatements.S_mo_486024
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_486024

lemma real_no (r : ℝ → ℝ → Prop) (htri : ∀ a b, r a b ∨ a = b ∨ r b a)
    (hm : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (hc : ∀ x, {y | r y x}.Countable) : False := by
  have hm' : MeasurableSet {p : ℝ × ℝ | r p.2 p.1} := measurable_swap hm
  have h1 : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | r p.2 p.1} = 0 := by
    rw [Measure.measure_prod_null hm']
    exact Filter.Eventually.of_forall fun x => (hc x).measure_zero volume
  have h2 : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | r p.1 p.2} = 0 := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage hm'.nullMeasurableSet
    rw [h1] at h
    exact h
  rw [Measure.measure_prod_null hm] at h2
  obtain ⟨a, ha⟩ := h2.exists
  have ha' : volume {b | r a b} = 0 := ha
  have hu : (Set.univ : Set ℝ) ⊆ {b | r a b} ∪ ({a} ∪ {b | r b a}) := by
    intro b _
    rcases htri a b with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)
  have h0 : volume (Set.univ : Set ℝ) = 0 :=
    measure_mono_null hu (measure_union_null ha'
      (measure_union_null (by simp) ((hc a).measure_zero volume)))
  simp at h0

lemma no_seg (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X)
    (r : X → X → Prop) (htri : ∀ a b, r a b ∨ a = b ∨ r b a)
    (hm : MeasurableSet {p : X × X | r p.1 p.2}) (hc : ∀ x, {y | r y x}.Countable) : False := by
  have hR : ¬ Countable ℝ := by
    rw [not_countable_iff]; infer_instance
  let e : ℝ ≃ᵐ X := PolishSpace.measurableEquivOfNotCountable hR hX
  refine real_no (fun a b => r (e a) (e b)) (fun a b => ?_) ?_ (fun x => ?_)
  · rcases htri (e a) (e b) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (e.injective h))
    · exact Or.inr (Or.inr h)
  · exact ((e.measurable.comp measurable_fst).prodMk (e.measurable.comp measurable_snd)) hm
  · exact (hc (e x)).preimage e.injective

lemma no_wo (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X)
    (r : X → X → Prop) [IsWellOrder X r]
    (hm : MeasurableSet {p : X × X | r p.1 p.2}) : False := by
  by_cases h : ∀ x, {y | r y x}.Countable
  · exact no_seg X hX r (trichotomous_of r) hm h
  · push Not at h
    have wf : WellFounded r := IsWellFounded.wf
    let S : Set X := {x | ¬ {y | r y x}.Countable}
    have hS : S.Nonempty := h
    let x := wf.min S hS
    have hx : ¬ {y | r y x}.Countable := wf.min_mem S hS
    have hI : MeasurableSet {y | r y x} := (measurable_id.prodMk measurable_const) hm
    haveI : StandardBorelSpace {y | r y x} := hI.standardBorel
    refine no_seg {y | r y x} (fun h => hx h) (fun a b => r a b) (fun a b => ?_) ?_ (fun a => ?_)
    · rcases trichotomous_of r (a : X) b with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    · exact ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)) hm
    · have : {y | r y (a : X)}.Countable := by
        by_contra ha
        exact wf.not_lt_min S ha a.2
      exact this.preimage Subtype.val_injective

lemma no_total (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X)
    (r : X → X → Prop) [IsWellOrder X r] : ¬ ∃ m, Measurable m ∧ RealizesTotal r m := by
  rintro ⟨m, hm, h⟩
  refine no_wo X hX r ?_
  have : {p : X × X | r p.1 p.2} = m ⁻¹' {true} ∩ (Set.diagonal X)ᶜ := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_compl_iff, Set.mem_diagonal_iff]
    constructor
    · intro hr
      have hne : x ≠ y := fun e => irrefl_of r y (e ▸ hr)
      refine ⟨?_, hne⟩
      by_contra hf
      rcases (h x y).2 (by simpa using hf) with h' | h'
      · exact asymm_of r hr h'
      · exact hne h'
    · rintro ⟨h1, h2⟩
      exact ((h x y).1 h1).resolve_right h2
  rw [this]
  exact (hm (measurableSet_singleton _)).inter measurableSet_diagonal.compl

lemma cont_iff (X : Type) [TopologicalSpace X] (r : X → X → Prop) [IsStrictTotalOrder X r] :
    (∃ m, Continuous m ∧ RealizesTotal r m) ↔ DiscreteTopology X := by
  classical
  constructor
  · rintro ⟨m, hm, h⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have ho : IsOpen (m ⁻¹' {m (x, x)}) := (isOpen_discrete _).preimage hm
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := isOpen_prod_iff.1 ho x x rfl
    have : ({x} : Set X) = U ∩ V := by
      ext y
      constructor
      · rintro rfl
        exact ⟨hxU, hxV⟩
      · rintro ⟨h1, h2⟩
        have e1 : m (x, y) = m (x, x) := hUV (Set.mk_mem_prod hxU h2)
        have e2 : m (y, x) = m (x, x) := hUV (Set.mk_mem_prod h1 hxV)
        show y = x
        by_contra hne
        cases hb : m (x, x) <;> rw [hb] at e1 e2
        · exact asymm_of r (((h x y).2 e1).resolve_right (Ne.symm hne))
            (((h y x).2 e2).resolve_right hne)
        · exact asymm_of r (((h x y).1 e1).resolve_right (Ne.symm hne))
            (((h y x).1 e2).resolve_right hne)
    rw [this]
    exact hU.inter hV
  · intro _
    refine ⟨fun p => decide (r p.1 p.2), continuous_of_discreteTopology, fun x y => ⟨?_, ?_⟩⟩
    · intro h
      exact Or.inl (by simpa using h)
    · intro h
      have h' : ¬ r x y := by simpa using h
      rcases trichotomous_of r x y with h | h | h
      · exact absurd h h'
      · exact Or.inr h
      · exact Or.inl h

lemma baire_not_discrete : ¬ DiscreteTopology (ℕ → ℕ) := by
  intro _
  have h : Countable (ℕ → ℕ) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hf (fun k => f k k + 1)
  have := congrFun hn n
  simp at this

end OMA_Helpers

open OMA.S_mo_486024 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_486024.main := by
  classical
  refine ⟨fun X _ r _ => cont_iff X r, fun r _ h => baire_not_discrete ((cont_iff _ r).1 h),
    fun X _ _ hX r _ => ⟨no_total X hX r, ?_⟩, ?_⟩
  · rintro ⟨F, hF, h⟩
    let s : X × X → ℕ → X := fun p n => if n = 0 then p.1 else p.2
    have hs : Measurable s := by
      refine measurable_pi_lambda _ fun n => ?_
      by_cases hn : n = 0
      · simpa [s, hn] using measurable_fst
      · simpa [s, hn] using measurable_snd
    refine no_total X hX r ⟨fun p => decide (F (s p) = 0),
      (measurable_of_countable (fun n : ℕ => decide (n = 0))).comp (hF.comp hs),
      fun x y => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    · have h0 : F (s (x, y)) = 0 := by simpa using h1
      have := h (s (x, y)) 1
      rw [h0] at this
      simpa [s] using this
    · have h0 : F (s (x, y)) ≠ 0 := by simpa using h1
      have h2 := h (s (x, y)) 0
      have h3 : s (x, y) (F (s (x, y))) = y := if_neg h0
      rw [h3] at h2
      exact h2.imp id Eq.symm
  · refine ⟨fun p => decide (p.1 < p.2), ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine measurable_to_bool ?_
      have : (fun p : ℝ × ℝ => decide (p.1 < p.2)) ⁻¹' {true} = {p | p.1 < p.2} := by
        ext p; simp
      rw [this]
      exact measurableSet_lt measurable_fst measurable_snd
    · exact Or.inl (by simpa using h)
    · have h' : y ≤ x := by simpa using h
      exact (lt_or_eq_of_le h').imp id Eq.symm
