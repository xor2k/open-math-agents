import OMAStatements.S_mo_180654
import Mathlib

namespace OMA.S_mo_180654

lemma mem_inj {X : Type*} [TopologicalSpace X] : Function.Injective (membership (X := X)) := by
  intro s t h
  apply TopologicalSpace.Closeds.ext
  ext x
  have := congrFun h x
  simpa [membership] using this

lemma mem_inf {X : Type*} [TopologicalSpace X] (s t : TopologicalSpace.Closeds X) (x : X) :
    membership (s ⊓ t) x = (membership s x && membership t x) := by
  unfold membership
  by_cases h1 : x ∈ (s : Set X) <;> by_cases h2 : x ∈ (t : Set X) <;> simp [h1, h2]

lemma mem_sup {X : Type*} [TopologicalSpace X] (s t : TopologicalSpace.Closeds X) (x : X) :
    membership (s ⊔ t) x = (membership s x || membership t x) := by
  unfold membership
  by_cases h1 : x ∈ (s : Set X) <;> by_cases h2 : x ∈ (t : Set X) <;> simp [h1, h2]

end OMA.S_mo_180654

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _ τ
  letI : TopologicalSpace (TopologicalSpace.Closeds X) := τ
  have hind : Topology.IsInducing (OMA.S_mo_180654.membership (X := X)) := ⟨rfl⟩
  have key : ∀ (op : Bool → Bool → Bool) (F : TopologicalSpace.Closeds X → TopologicalSpace.Closeds X → TopologicalSpace.Closeds X),
      (∀ s t x, OMA.S_mo_180654.membership (F s t) x = op (OMA.S_mo_180654.membership s x) (OMA.S_mo_180654.membership t x)) →
      Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X => F st.1 st.2) := by
    intro op F hF
    rw [hind.continuous_iff]
    rw [continuous_pi_iff]
    intro x
    have h1 : Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x)) := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_apply x).comp (hind.continuous.comp continuous_fst)
      · exact (continuous_apply x).comp (hind.continuous.comp continuous_snd)
    have h2 : Continuous (fun p : Bool × Bool => op p.1 p.2) := continuous_of_discreteTopology
    have := h2.comp h1
    simpa [Function.comp_def, hF] using this
  refine ⟨?_, key _ _ OMA.S_mo_180654.mem_inf, key _ _ OMA.S_mo_180654.mem_sup, ?_⟩
  · exact (Topology.IsEmbedding.mk hind OMA.S_mo_180654.mem_inj).t2Space
  · intro hT1
    constructor
    · intro h
      apply discreteTopology_iff_isOpen_singleton.2
      intro x
      have hc : IsClosed ({x} : Set X) := isClosed_singleton
      have := h ⟨_, hc⟩
      simpa [isClosed_compl_iff] using this
    · intro hD s
      exact isClosed_discrete _
