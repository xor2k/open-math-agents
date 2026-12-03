import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3
import Mathlib

/-! Greedy extraction. Pick any point `v` of `W` and discard every point sharing one of the
three values `f i v`. Each of the three fibres through `v` has at most four points, one of
which is `v`, so at most `1 + 3 * 3 = 10` points are discarded. Induction on `W.card` on the
remaining points, then adding `v`, gives the required subset. -/

namespace Erdos101Greedy

open Classical

theorem greedy {α : Type*} (f : Fin 3 → α → ℝ) (W0 : Finset α)
    (hf0 : ∀ i x, (W0.filter (fun v => f i v = x)).card ≤ 4) :
    ∀ (n : ℕ) (W : Finset α), W ⊆ W0 → W.card ≤ n →
    ∃ T ⊆ W, W.card ≤ 10 * T.card ∧ ∀ i, Set.InjOn (f i) (T : Set α) := by
  have hf : ∀ W : Finset α, W ⊆ W0 → ∀ i x, (W.filter (fun v => f i v = x)).card ≤ 4 :=
    fun W hW i x => (Finset.card_le_card (Finset.filter_subset_filter _ hW)).trans (hf0 i x)
  intro n
  induction n with
  | zero =>
    intro W hW0 hW
    refine ⟨∅, Finset.empty_subset _, by simp_all, fun i => by simp⟩
  | succ n ih =>
    intro W hW0 hW
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, fun i => by simp⟩
    let R := W.filter (fun w => ∃ i, f i w = f i v)
    have hvR : v ∈ R := Finset.mem_filter.mpr ⟨hv, ⟨0, rfl⟩⟩
    have hRsub : R ⊆ insert v ((W.filter (fun w => f 0 w = f 0 v)).erase v ∪
        (W.filter (fun w => f 1 w = f 1 v)).erase v ∪
        (W.filter (fun w => f 2 w = f 2 v)).erase v) := by
      intro w hw
      obtain ⟨hwW, i, hi⟩ := Finset.mem_filter.mp hw
      by_cases hwv : w = v
      · simp [hwv]
      · apply Finset.mem_insert_of_mem
        have hi3 : f 0 w = f 0 v ∨ f 1 w = f 1 v ∨ f 2 w = f 2 v := by
          match i, hi with
          | 0, h => exact Or.inl h
          | 1, h => exact Or.inr (Or.inl h)
          | 2, h => exact Or.inr (Or.inr h)
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
        rcases hi3 with h | h | h
        · exact Or.inl (Or.inl ⟨hwv, hwW, h⟩)
        · exact Or.inl (Or.inr ⟨hwv, hwW, h⟩)
        · exact Or.inr ⟨hwv, hwW, h⟩
    have hcard_e : ∀ i : Fin 3, ((W.filter (fun w => f i w = f i v)).erase v).card ≤ 3 := by
      intro i
      have hm : v ∈ W.filter (fun w => f i w = f i v) := Finset.mem_filter.mpr ⟨hv, rfl⟩
      rw [Finset.card_erase_of_mem hm]
      have := hf W hW0 i (f i v)
      omega
    have hRcard : R.card ≤ 10 := by
      refine (Finset.card_le_card hRsub).trans ?_
      refine (Finset.card_insert_le _ _).trans ?_
      have h1 := Finset.card_union_le ((W.filter (fun w => f 0 w = f 0 v)).erase v ∪
        (W.filter (fun w => f 1 w = f 1 v)).erase v) ((W.filter (fun w => f 2 w = f 2 v)).erase v)
      have h2 := Finset.card_union_le ((W.filter (fun w => f 0 w = f 0 v)).erase v)
        ((W.filter (fun w => f 1 w = f 1 v)).erase v)
      have := hcard_e 0
      have := hcard_e 1
      have := hcard_e 2
      omega
    have hRW : R ⊆ W := Finset.filter_subset _ _
    have hsplit : (W \ R).card + R.card = W.card := Finset.card_sdiff_add_card_eq_card hRW
    have hRpos : 1 ≤ R.card := Finset.card_pos.mpr ⟨v, hvR⟩
    obtain ⟨T', hT'sub, hT'card, hT'inj⟩ := ih (W \ R) (Finset.sdiff_subset.trans hW0) (by omega)
    have hvT' : v ∉ T' := fun h => (Finset.mem_sdiff.mp (hT'sub h)).2 hvR
    refine ⟨insert v T', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact (Finset.mem_sdiff.mp (hT'sub hx)).1
    · rw [Finset.card_insert_of_notMem hvT']
      omega
    · have hnot : ∀ y ∈ T', ∀ i, f i y ≠ f i v := by
        intro y hy i h
        have hy' := Finset.mem_sdiff.mp (hT'sub hy)
        exact hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, i, h⟩)
      intro i x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hxy.symm (hnot y hy i)
      · exact absurd hxy (hnot x hx i)
      · exact hT'inj i hx hy hxy

end Erdos101Greedy

open Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H1
  intro W f hf
  exact Erdos101Greedy.greedy f W (fun i x => by convert hf i x) W.card W subset_rfl le_rfl
