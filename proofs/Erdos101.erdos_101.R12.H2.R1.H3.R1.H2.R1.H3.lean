import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H3 := by
  classical
  unfold H3
  intro α β _ L W B t ht hsurplus hblocks
  have nonempty_of_surplus (S : Finset α) (T : Finset β)
      (h : t * (S.card : ℝ) < (T.card : ℝ)) : T.Nonempty := by
    have hpos : (0 : ℝ) < (T.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg ht (Nat.cast_nonneg _)) h
    apply Finset.card_pos.mp
    exact_mod_cast hpos
  suffices core : ∀ n : ℕ, ∀ (S : Finset α) (T : Finset β),
      S.card ≤ n →
      t * (S.card : ℝ) < (T.card : ℝ) →
      (∀ p ∈ T, B p ⊆ S) →
      ∃ (U : Finset α) (V : Finset β), U ⊆ S ∧ V ⊆ T ∧ V.Nonempty ∧
        (∀ p ∈ V, B p ⊆ U) ∧
        ∀ a ∈ U, t ≤ ((V.filter (fun p => a ∈ B p)).card : ℝ) by
    exact core L.card L W le_rfl hsurplus hblocks
  intro n
  induction n with
  | zero =>
      intro S T hcard hsur hsub
      have hzero : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      exact ⟨∅, T, by simp, by simp, nonempty_of_surplus ∅ T hsur, hsub, by simp⟩
  | succ n ih =>
      intro S T hcard hsur hsub
      by_cases hdegree : ∀ a ∈ S, t ≤ ((T.filter (fun p => a ∈ B p)).card : ℝ)
      · exact ⟨S, T, by simp, by simp, nonempty_of_surplus S T hsur, hsub, hdegree⟩
      · have hlow : ∃ a ∈ S, ((T.filter (fun p => a ∈ B p)).card : ℝ) < t := by
          by_contra hnone
          apply hdegree
          intro a ha
          exact le_of_not_gt (fun h => hnone ⟨a, ha, h⟩)
        obtain ⟨a, ha, hlow⟩ := hlow
        let S' := S.erase a
        let T' := T.filter (fun p => a ∉ B p)
        have herase : S'.card + 1 = S.card := by
          have hcount := Finset.card_erase_of_mem ha
          have hpos := Finset.card_pos.mpr ⟨a, ha⟩
          change (S.erase a).card + 1 = S.card
          omega
        have hsplit : (T.filter (fun p => a ∈ B p)).card + T'.card = T.card := by
          change (T.filter (fun p => a ∈ B p)).card +
            (T.filter (fun p => a ∉ B p)).card = T.card
          first
          | exact Finset.filter_card_add_filter_neg_card_eq_card
              (s := T) (p := fun p => a ∈ B p)
          | exact Finset.filter_card_add_filter_neg_card_eq_card _ _
          | exact?
        have herase_real : (S'.card : ℝ) + 1 = (S.card : ℝ) := by
          exact_mod_cast herase
        have hsplit_real :
            ((T.filter (fun p => a ∈ B p)).card : ℝ) + (T'.card : ℝ) =
              (T.card : ℝ) := by
          exact_mod_cast hsplit
        have hsur' : t * (S'.card : ℝ) < (T'.card : ℝ) := by
          rw [← herase_real, mul_add, mul_one] at hsur
          linarith only [hsur, hsplit_real, hlow]
        have hsub' : ∀ p ∈ T', B p ⊆ S' := by
          intro p hp b hb
          have hp' : p ∈ T ∧ a ∉ B p := Finset.mem_filter.mp hp
          refine Finset.mem_erase.mpr ⟨?_, hsub p hp'.1 hb⟩
          intro h
          exact hp'.2 (h ▸ hb)
        have hcard' : S'.card ≤ n := by omega
        obtain ⟨U, V, hU, hV, hne, hBU, hmin⟩ := ih S' T' hcard' hsur' hsub'
        refine ⟨U, V, ?_, ?_, hne, hBU, hmin⟩
        · intro b hb
          exact (Finset.mem_erase.mp (hU hb)).2
        · intro p hp
          exact (Finset.mem_filter.mp (hV hp)).1
