import OMAStatements.S_arxiv_2304_13299
import Mathlib

open scoped BigOperators
open Multiset

namespace OMA.Proof

open OMA.S_arxiv_2304_13299

section
variable {V : Type}

private lemma uncross_step [DecidableEq V] {A B : Finset V} (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) (hdisj : ¬ Disjoint A B) :
    (A ∪ B).Nonempty ∧ (A ∩ B).Nonempty ∧
    ((A ∪ B).card - 1) + ((A ∩ B).card - 1) = (A.card - 1) + (B.card - 1) ∧
    (∀ i j : V, (if i ∈ A ∧ j ∈ A then 1 else 0) + (if i ∈ B ∧ j ∈ B then 1 else 0) ≤
      (if i ∈ A ∪ B ∧ j ∈ A ∪ B then 1 else 0) + (if i ∈ A ∩ B ∧ j ∈ A ∩ B then 1 else 0)) ∧
    A.card ^ 2 + B.card ^ 2 < (A ∪ B).card ^ 2 + (A ∩ B).card ^ 2 := by
  have hinter : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
  have hunion : (A ∪ B).Nonempty := hinter.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have h1 : 1 ≤ (A ∩ B).card := hinter.card_pos
  have h2 : 1 ≤ A.card := (hinter.mono Finset.inter_subset_left).card_pos
  have h3 : 1 ≤ B.card := (hinter.mono Finset.inter_subset_right).card_pos
  have h4 : 1 ≤ (A ∪ B).card := hunion.card_pos
  have hcost : ((A ∪ B).card - 1) + ((A ∩ B).card - 1) = (A.card - 1) + (B.card - 1) := by omega
  have hcov : ∀ i j : V, (if i ∈ A ∧ j ∈ A then 1 else 0) + (if i ∈ B ∧ j ∈ B then 1 else 0) ≤
      (if i ∈ A ∪ B ∧ j ∈ A ∪ B then 1 else 0) + (if i ∈ A ∩ B ∧ j ∈ A ∩ B then 1 else 0) := by
    intro i j
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;> by_cases hiB : i ∈ B <;> by_cases hjB : j ∈ B <;>
      simp [hiA, hjA, hiB, hjB]
  have hltA : (A ∩ B).card < A.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro h
    apply hAB
    rw [← h]
    exact Finset.inter_subset_right
  have hltB : (A ∩ B).card < B.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro h
    apply hBA
    rw [← h]
    exact Finset.inter_subset_left
  have hsq : A.card ^ 2 + B.card ^ 2 < (A ∪ B).card ^ 2 + (A ∩ B).card ^ 2 := by
    nlinarith
  exact ⟨hunion, hinter, hcost, hcov, hsq⟩

private def pot (D : Clusters V) : ℕ :=
  (D.map fun X => X.card ^ 2).sum

private lemma pot_le [Fintype V] (D : Clusters V) : pot D ≤ D.card * (Fintype.card V) ^ 2 := by
  induction D using Multiset.induction_on with
  | empty => simp [pot]
  | cons X D ih =>
    simp only [pot, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    have hX : X.card ^ 2 ≤ (Fintype.card V) ^ 2 :=
      Nat.pow_le_pow_left (Finset.card_le_univ X) 2
    have hpot : (Multiset.map (fun X : Finset V => X.card ^ 2) D).sum = pot D := rfl
    omega

private lemma clusterCost_cons (X : Finset V) (D : Clusters V) :
    clusterCost (X ::ₘ D) = (X.card - 1) + clusterCost D := by
  simp [clusterCost]

private lemma coverCount_cons [DecidableEq V] (X : Finset V) (D : Clusters V) (i j : V) :
    coverCount (X ::ₘ D) i j = (if i ∈ X ∧ j ∈ X then 1 else 0) + coverCount D i j := by
  simp only [coverCount, Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private lemma uncross_exists_aux [Fintype V] [DecidableEq V] :
    ∀ k (D : Clusters V),
      D.card * (Fintype.card V) ^ 2 - pot D ≤ k →
      (∀ X ∈ D, X.Nonempty) →
      ∃ D' : Clusters V,
        laminar D' ∧
        (∀ X ∈ D', X.Nonempty) ∧
        clusterCost D' = clusterCost D ∧
        (∀ i j : V, coverCount D i j ≤ coverCount D' i j) := by
  intro k
  induction k with
  | zero =>
    intro D hk hne
    have hpot : pot D = D.card * (Fintype.card V) ^ 2 := by
      have := pot_le D
      omega
    by_cases hlam : laminar D
    · exact ⟨D, hlam, hne, rfl, fun _ _ => le_rfl⟩
    · exfalso
      simp only [laminar, not_forall, not_or] at hlam
      rcases hlam with ⟨A, hA, B, hB, hAB, hBA, hdisj⟩
      have hne_AB : A ≠ B := fun h => hAB (h ▸ Finset.Subset.rfl)
      have hD1 : D = A ::ₘ D.erase A := (Multiset.cons_erase hA).symm
      have hB' : B ∈ D.erase A := (Multiset.mem_erase_of_ne hne_AB.symm).mpr hB
      have hD2 : D.erase A = B ::ₘ (D.erase A).erase B := (Multiset.cons_erase hB').symm
      set D0 := (D.erase A).erase B
      have hD : D = A ::ₘ B ::ₘ D0 := by rw [hD1, hD2]
      let D' : Clusters V := (A ∪ B) ::ₘ (A ∩ B) ::ₘ D0
      have hcard : D'.card = D.card := by simp [D', hD]
      have hstep := uncross_step hAB hBA hdisj
      have hsq : pot D < pot D' := by
        simp only [pot, D', hD, Multiset.map_cons, Multiset.sum_cons]
        linarith [hstep.2.2.2.2]
      have hle := pot_le D'
      rw [hcard] at hle
      omega
  | succ k ih =>
    intro D hk hne
    by_cases hlam : laminar D
    · exact ⟨D, hlam, hne, rfl, fun _ _ => le_rfl⟩
    · simp only [laminar, not_forall, not_or] at hlam
      rcases hlam with ⟨A, hA, B, hB, hAB, hBA, hdisj⟩
      have hne_AB : A ≠ B := fun h => hAB (h ▸ Finset.Subset.rfl)
      have hD1 : D = A ::ₘ D.erase A := (Multiset.cons_erase hA).symm
      have hB' : B ∈ D.erase A := (Multiset.mem_erase_of_ne hne_AB.symm).mpr hB
      have hD2 : D.erase A = B ::ₘ (D.erase A).erase B := (Multiset.cons_erase hB').symm
      set D0 := (D.erase A).erase B
      have hD : D = A ::ₘ B ::ₘ D0 := by rw [hD1, hD2]
      let D' : Clusters V := (A ∪ B) ::ₘ (A ∩ B) ::ₘ D0
      have hcard : D'.card = D.card := by simp [D', hD]
      have hstep := uncross_step hAB hBA hdisj
      have hsq : pot D < pot D' := by
        simp only [pot, D', hD, Multiset.map_cons, Multiset.sum_cons]
        linarith [hstep.2.2.2.2]
      have hle := pot_le D'
      rw [hcard] at hle
      have hk' : D'.card * (Fintype.card V) ^ 2 - pot D' ≤ k := by
        rw [hcard]
        omega
      have hne' : ∀ X ∈ D', X.Nonempty := by
        intro X hX
        simp only [D', Multiset.mem_cons] at hX
        rcases hX with rfl | rfl | hX0
        · exact hstep.1
        · exact hstep.2.1
        · apply hne
          rw [hD]
          simp [hX0]
      rcases ih D' hk' hne' with ⟨D'', hlam'', hne'', hcost'', hcov''⟩
      refine ⟨D'', hlam'', hne'', ?_, ?_⟩
      · rw [hcost'']
        simp only [D', hD, clusterCost_cons]
        omega
      · intro i j
        refine le_trans ?_ (hcov'' i j)
        simp only [D', hD, coverCount_cons]
        have := hstep.2.2.2.1 i j
        omega

private lemma uncross_exists [Fintype V] [DecidableEq V] (D : Clusters V) (hne : ∀ X ∈ D, X.Nonempty) :
    ∃ D' : Clusters V,
      laminar D' ∧
      (∀ X ∈ D', X.Nonempty) ∧
      clusterCost D' = clusterCost D ∧
      (∀ i j : V, coverCount D i j ≤ coverCount D' i j) :=
  uncross_exists_aux (D.card * (Fintype.card V) ^ 2 - pot D) D le_rfl hne

end

end OMA.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main := by
  intro V _ _ G
  unfold OMA.S_arxiv_2304_13299.logCanonicalThreshold OMA.S_arxiv_2304_13299.packingOptimum
  congr 1
  ext s
  constructor
  · rintro ⟨m, a, D, hm, hcov, _, rfl⟩
    exact ⟨m, a, D, hm, hcov, rfl⟩
  · rintro ⟨m, a, D, hm, ⟨hne, hcover⟩, rfl⟩
    rcases OMA.Proof.uncross_exists D hne with ⟨D', hlam', hne', hcost', hcov'⟩
    refine ⟨m, a, D', hm, ⟨hne', ?_⟩, hlam', ?_⟩
    · intro i j hij
      exact le_trans (hcover i j hij) (by linarith [hcov' i j])
    · simp [OMA.S_arxiv_2304_13299.price, hcost']
