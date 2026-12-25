import OMAStatements.S_mo_514517
import Mathlib

namespace OMA_Helpers
open Filter MeasureTheory OMA.S_mo_514517

theorem large {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (l : Filter X) [CountableInterFilter l]
    (hl : ∀ s ∈ l, ∃ t ⊆ s, MeasurableSet t ∧ t ∈ l)
    (γ : ℕ → X → X) (E : X → X → Prop) (F : Y → Y → Prop) (f : X → Y)
    (hE : CBER γ E) (hF : Equivalence F) (hf : ∀ x y, E x y ↔ F (f x) (f y))
    (hm : MeasMod l f) : BorelOnLarge l E F f := by
  classical
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool Y) :=
    (MeasurableSpace.measurable_mapNatBool Y).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool Y)
  generalize MeasurableSpace.mapNatBool Y = e at he
  have hs : ∀ n, MeasurableSet {y | e y n = true} := fun n =>
    ((measurable_pi_apply n).comp he.measurable) (measurableSet_singleton true)
  choose t ht hft using fun n => hm _ (hs n)
  let h : X → ℕ → Bool := fun x n => decide (x ∈ t n)
  have hh : Measurable h := by
    refine measurable_pi_lambda _ fun n => measurable_to_bool ?_
    have : (fun x => h x n) ⁻¹' {true} = t n := by ext x; simp [h]
    rw [this]; exact ht n
  have hev : {x | h x = e (f x)} ∈ l := by
    filter_upwards [eventually_countable_forall.2 hft] with x hx
    funext n
    have this : e (f x) n = true ↔ x ∈ t n := hx n
    rw [Bool.eq_iff_iff, this]
    simp [h]
  obtain ⟨A, hAs, hA, hAl⟩ := hl _ hev
  by_cases hX : Nonempty X
  swap
  · refine ⟨Set.univ, MeasurableSet.univ, univ_mem, fun _ _ _ _ => trivial, f, ?_, ?_, ?_⟩
    · intro s _
      have : f ⁻¹' s = ∅ := by ext x; exact (hX ⟨x⟩).elim
      rw [this]; exact MeasurableSet.empty
    · intro x; exact (hX ⟨x⟩).elim
    · intro x; exact (hX ⟨x⟩).elim
  obtain ⟨x0⟩ := hX
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend measurable_id (fun _ => ⟨f x0⟩)
  have hrA : ∀ x ∈ A, r (h x) = f x := fun x hx => by
    have h1 : h x = e (f x) := hAs hx
    rw [h1]; exact congrFun hre (f x)
  let X0 : Set X := {x | ∃ n, γ n x ∈ A}
  have hX0 : MeasurableSet X0 := by
    have : X0 = ⋃ n, γ n ⁻¹' A := by ext x; simp [X0]
    rw [this]; exact MeasurableSet.iUnion fun n => hE.meas n hA
  have hp : ∀ x, ∃ n, γ n x ∈ A ∨ x ∉ X0 := fun x => by
    by_cases hx : x ∈ X0
    · obtain ⟨n, hn⟩ := hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩
  let g : X → Y := fun x => r (h (γ (Nat.find (hp x)) x))
  have hg : Measurable g :=
    Measurable.find (f := fun n x => r (h (γ n x))) (p := fun n x => γ n x ∈ A ∨ x ∉ X0)
      (fun n => hr.comp (hh.comp (hE.meas n)))
      (fun n => (hE.meas n hA).union hX0.compl) hp
  have hgf : ∀ x ∈ X0, F (g x) (f x) := fun x hx => by
    have h1 : γ (Nat.find (hp x)) x ∈ A := (Nat.find_spec (hp x)).resolve_right (not_not.2 hx)
    change F (r (h (γ (Nat.find (hp x)) x))) (f x)
    rw [hrA _ h1]
    exact hF.symm ((hf _ _).1 ((hE.enum _ _).2 ⟨_, rfl⟩))
  refine ⟨X0, hX0, mem_of_superset hAl fun x hx => ?_, ?_, g, hg, hgf, fun x hx y hy => ?_⟩
  · obtain ⟨n, hn⟩ := (hE.enum x x).1 (hE.equiv.refl x)
    exact ⟨n, hn ▸ hx⟩
  · rintro x y hxy ⟨n, hn⟩
    obtain ⟨k, hk⟩ := (hE.enum y (γ n x)).1
      (hE.equiv.trans (hE.equiv.symm hxy) ((hE.enum _ _).2 ⟨n, rfl⟩))
    exact ⟨k, hk ▸ hn⟩
  · rw [hf]
    exact ⟨fun h => hF.trans (hgf x hx) (hF.trans h (hF.symm (hgf y hy))),
      fun h => hF.trans (hF.symm (hgf x hx)) (hF.trans h (hgf y hy))⟩

end OMA_Helpers

open Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_514517.main := by
  intro X Y _ _ _ _ _ _ γ E F f hE hF hf
  refine ⟨fun m hm => OMA_Helpers.large _ ?_ γ E F f hE hF hf hm,
    fun hm => OMA_Helpers.large _ ?_ γ E F f hE hF hf hm⟩
  · intro s hs
    obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hs)
    exact ⟨tᶜ, Set.compl_subset_comm.1 h1, h2.compl, by rw [mem_ae_iff, compl_compl]; exact h3⟩
  · intro s hs
    obtain ⟨t, h1, h2, h3⟩ := mem_residual.1 hs
    exact ⟨t, h1, h2.measurableSet, mem_residual.2 ⟨t, subset_rfl, h2, h3⟩⟩
