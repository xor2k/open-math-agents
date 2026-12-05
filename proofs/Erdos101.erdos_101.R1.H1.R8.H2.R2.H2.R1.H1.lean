import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
open EuclideanGeometry
open scoped BigOperators

open Classical in
lemma erdos101_prune_finite_incidence (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    ∀ (B : Fin 4 → Finset ℝ²) (E : Finset (ℝ × ℝ)),
      (∑ i, (B i).card) ≤ m →
      (∀ e ∈ E, ∀ i, ∃ p ∈ B i, p 1 = e.1 * p 0 + e.2) →
      ∃ (C : Fin 4 → Finset ℝ²) (F : Finset (ℝ × ℝ)),
        F ⊆ E ∧ (∀ i, C i ⊆ B i) ∧
        (E.card : ℝ) ≤ (F.card : ℝ) + t * (m : ℝ) ∧
        (∀ e ∈ F, ∀ i, ∃ p ∈ C i, p 1 = e.1 * p 0 + e.2) ∧
        ∀ i, ∀ p ∈ C i, t ≤ ((F.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ) := by
  induction m with
  | zero =>
      intro B E hm hcover
      refine ⟨B, E, Finset.Subset.rfl, fun _ => Finset.Subset.rfl, ?_, hcover, ?_⟩
      · simp
      · intro i p hp
        have hi : (B i).card ≤ ∑ j : Fin 4, (B j).card :=
          Finset.single_le_sum (f := fun j : Fin 4 => (B j).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hpos : 0 < (B i).card := Finset.card_pos.mpr ⟨p, hp⟩
        omega
  | succ m ih =>
      intro B E hm hcover
      by_cases hgood : ∀ i, ∀ p ∈ B i,
          t ≤ ((E.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ)
      · exact ⟨B, E, Finset.Subset.rfl, fun _ => Finset.Subset.rfl,
          le_add_of_nonneg_right (mul_nonneg ht (Nat.cast_nonneg _)), hcover, hgood⟩
      · have hbad : ∃ i, ∃ p ∈ B i,
            ((E.filter fun e => p 1 = e.1 * p 0 + e.2).card : ℝ) < t := by
          by_contra hn
          apply hgood
          intro i p hp
          exact le_of_not_gt (fun h => hn ⟨i, p, hp, h⟩)
        obtain ⟨i, p, hp, hsmall⟩ := hbad
        let B' : Fin 4 → Finset ℝ² := Function.update B i ((B i).erase p)
        let D := E.filter fun e => p 1 = e.1 * p 0 + e.2
        let E' := E \ D
        have hBi : B' i = (B i).erase p := by simp [B']
        have hBj (j : Fin 4) (hj : j ≠ i) : B' j = B j := by simp [B', hj]
        have hBsub (j : Fin 4) : B' j ⊆ B j := by
          by_cases hj : j = i
          · subst j
            rw [hBi]
            exact Finset.erase_subset p (B i)
          · exact Finset.subset_of_eq (hBj j hj)
        have hsmaller : (∑ j, (B' j).card) < ∑ j, (B j).card := by
          refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card (hBsub j)) ?_
          refine ⟨i, Finset.mem_univ i, ?_⟩
          simpa only [hBi] using (Finset.card_erase_lt_of_mem hp)
        have hm' : (∑ j, (B' j).card) ≤ m :=
          Nat.le_of_lt_succ (lt_of_lt_of_le hsmaller hm)
        have hD : D ⊆ E := Finset.filter_subset _ _
        have hEsub : E' ⊆ E := Finset.sdiff_subset
        have hcover' : ∀ e ∈ E', ∀ j, ∃ q ∈ B' j, q 1 = e.1 * q 0 + e.2 := by
          intro e he j
          change e ∈ E \ D at he
          obtain ⟨heE, heD⟩ := Finset.mem_sdiff.mp he
          obtain ⟨q, hq, hline⟩ := hcover e heE j
          refine ⟨q, ?_, hline⟩
          by_cases hj : j = i
          · subst j
            have hqp : q ≠ p := by
              intro h
              subst q
              apply heD
              change e ∈ E.filter (fun a => p 1 = a.1 * p 0 + a.2)
              exact Finset.mem_filter.mpr ⟨heE, hline⟩
            rw [hBi]
            exact Finset.mem_erase.mpr ⟨hqp, hq⟩
          · simpa only [hBj j hj] using hq
        obtain ⟨C, F, hF, hC, hloss, hFcover, hdegree⟩ := ih B' E' hm' hcover'
        refine ⟨C, F, hF.trans hEsub, fun j => (hC j).trans (hBsub j),
          ?_, hFcover, hdegree⟩
        have hcardNat : E'.card + D.card = E.card :=
          Finset.card_sdiff_add_card_eq_card hD
        have hcard : (E'.card : ℝ) + (D.card : ℝ) = (E.card : ℝ) := by
          exact_mod_cast hcardNat
        have hsmall' : (D.card : ℝ) < t := hsmall
        rw [Nat.cast_succ, mul_add, mul_one]
        linarith only [hcard, hsmall', hloss]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H1 := by
  intro ε n B E hε hn hB hsize hcover
  have ht : 0 ≤ ε / 8 * (n : ℝ) := by positivity
  have hBsum : (∑ i, (B i).card) ≤ 4 * n := by
    calc
      (∑ i, (B i).card) ≤ ∑ _i : Fin 4, n :=
        Finset.sum_le_sum (fun i _ => hB i)
      _ = 4 * n := by simp
  obtain ⟨C, F, hF, hC, hloss, hFcover, hdegree⟩ :=
    erdos101_prune_finite_incidence (ε / 8 * (n : ℝ)) ht (4 * n) B E hBsum hcover
  refine ⟨C, F, hF, hC, ?_, hFcover, hdegree⟩
  have hbudget : (ε / 8 * (n : ℝ)) * ((4 * n : ℕ) : ℝ) = ε / 2 * (n : ℝ)^2 := by
    push_cast
    ring
  have htotal : ε * (n : ℝ)^2 = 2 * (ε / 2 * (n : ℝ)^2) := by ring
  rw [hbudget] at hloss
  rw [htotal] at hsize
  linarith only [hsize, hloss]
