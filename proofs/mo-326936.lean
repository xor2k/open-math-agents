import OMAStatements.S_mo_326936
import Mathlib
namespace H326
theorem gen (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (M : ℕ) (hM : ∀ x, w x + ∑ u ∈ G.neighborFinset x, w u ≤ M) (s : Finset V) :
    ∃ c : V → Finset ℕ, (∀ v ∈ s, (c v).card = w v) ∧
      (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Disjoint (c u) (c v)) ∧ (∀ v, c v ⊆ Finset.range M) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, h1, h2, h3⟩ := ih
    set B := (s.filter (G.Adj a)).biUnion c
    have hB : B.card ≤ ∑ u ∈ G.neighborFinset a, w u := by
      calc B.card ≤ ∑ u ∈ s.filter (G.Adj a), (c u).card := Finset.card_biUnion_le
        _ = ∑ u ∈ s.filter (G.Adj a), w u := by
          apply Finset.sum_congr rfl; intro u hu; exact h1 u (Finset.mem_filter.1 hu).1
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro u hu; simpa using (Finset.mem_filter.1 hu).2
    have hA : w a ≤ (Finset.range M \ B).card := by
      have := Finset.le_card_sdiff B (Finset.range M)
      have := hM a
      simp at *; omega
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hA
    refine ⟨Function.update c a T, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simpa using hTc
      · have : v ≠ a := fun h => ha (h ▸ hv)
        simp [this, h1 v hv]
    · have key : ∀ u ∈ s, G.Adj a u → Disjoint T (c u) := by
        intro u hu hau
        rw [Finset.disjoint_left]; intro x hx hx'
        have := hT hx
        rw [Finset.mem_sdiff] at this
        exact this.2 (Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨hu, hau⟩, hx'⟩)
      intro u hu v hv huv
      rcases Finset.mem_insert.1 hu with rfl | hu' <;> rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact absurd huv (G.irrefl)
      · have : v ≠ u := fun h => ha (h ▸ hv')
        simpa [this] using key v hv' huv
      · have : u ≠ v := fun h => ha (h ▸ hu')
        simpa [this] using (key u hu' huv.symm).symm
      · have e1 : u ≠ a := fun h => ha (h ▸ hu')
        have e2 : v ≠ a := fun h => ha (h ▸ hv')
        simp [e1, e2, h2 u hu' v hv' huv]
    · intro v
      by_cases h : v = a
      · subst h; simp; exact hT.trans Finset.sdiff_subset
      · simp [h, h3 v]
end H326

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  intro V _ _ G _ w
  obtain ⟨c, h1, h2, h3⟩ := H326.gen V G w _ (fun x => Finset.le_sup (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (Finset.mem_univ x)) Finset.univ
  exact ⟨c, fun v => h1 v (Finset.mem_univ v), fun u v h => h2 u (Finset.mem_univ u) v (Finset.mem_univ v) h, h3⟩
