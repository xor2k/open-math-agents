import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2.H1 := by
  classical
  intro T F k hT hbound
  have hF : F.Nonempty := by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hbound
    exact (not_le_of_gt (pow_pos hT 2)) hbound
  generalize hn : T.card = n
  have hbudget : T.card * n ≤ k * F.card := by
    rw [← hn]
    simpa only [pow_two] using hbound
  clear hT hbound hn
  revert F
  induction T using Finset.eraseInduction with
  | H S ih =>
    intro E hE hs
    by_cases hbad : ∃ p ∈ S, k * (E.filter (fun L => p ∈ L)).card < n
    · obtain ⟨p, hp, hsmall⟩ := hbad
      let E' := E.filter (fun L => p ∉ L)
      have hsplit : (E.filter (fun L => p ∈ L)).card + E'.card = E.card :=
        Finset.card_filter_add_card_filter_not (s := E) (fun L => p ∈ L)
      have herase : (S.erase p).card + 1 = S.card :=
        Finset.card_erase_add_one hp
      have hs' : (S.erase p).card * n < k * E'.card := by
        rw [← herase, add_mul, one_mul, ← hsplit, mul_add] at hs
        omega
      have hE' : E'.Nonempty := by
        apply Finset.card_pos.mp
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, mul_zero] at hs'
        omega
      obtain ⟨G, hGE', hG, hdegree⟩ := ih p hp E' hE' hs'.le
      have hsub : E' ⊆ E := Finset.filter_subset _ _
      refine ⟨G, fun _ hL => hsub (hGE' hL), hG, ?_⟩
      intro q hq hpos
      by_cases hqp : q = p
      · subst q
        obtain ⟨L, hL⟩ := Finset.card_pos.mp hpos
        have hL' : L ∈ E.filter (fun M => p ∉ M) :=
          hGE' (Finset.mem_filter.mp hL).1
        exact ((Finset.mem_filter.mp hL').2 (Finset.mem_filter.mp hL).2).elim
      · exact hdegree q (Finset.mem_erase.mpr ⟨hqp, hq⟩) hpos
    · refine ⟨E, fun _ hL => hL, hE, ?_⟩
      intro p hp _
      exact le_of_not_gt (fun h => hbad ⟨p, hp, h⟩)
