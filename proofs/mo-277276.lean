import OMAStatements.S_mo_277276

open OMA.S_mo_277276
open Finset
open scoped BigOperators

namespace OMA.Mo277276

lemma hood_sdiff_erase {l r : ℕ} (N : Fin l → Finset (Fin r))
    (S : Finset (Fin l)) {v : Fin l} (hv : v ∈ S) :
    hood N S \ hood N (S.erase v) = exclusive N S v := by
  ext y
  simp only [hood, exclusive, mem_sdiff, mem_filter, mem_biUnion, mem_erase]
  constructor
  · rintro ⟨⟨w, hw, hy⟩, h⟩
    have hwv : w = v := by
      by_contra hne
      exact h ⟨w, ⟨hne, hw⟩, hy⟩
    subst w
    refine ⟨hy, ?_⟩
    intro w hw hne hyw
    exact h ⟨w, ⟨hne, hw⟩, hyw⟩
  · rintro ⟨hy, h⟩
    refine ⟨⟨v, hv, hy⟩, ?_⟩
    rintro ⟨w, ⟨hne, hw⟩, hyw⟩
    exact h w hw hne hyw

lemma move_card_iff {l r : ℕ} (N : Fin l → Finset (Fin r))
    (S : Finset (Fin l)) {v : Fin l} (hv : v ∈ S) (u : Fin l) :
    (hood N ((insert u S).erase v)).card = (hood N S).card ↔
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card := by
  have hnew :
      hood N ((insert u S).erase v) = added N v u ∪ hood N (S.erase v) := by
    by_cases huv : u = v
    · subst u
      simp [added]
    · rw [Finset.erase_insert_of_ne huv]
      simp only [hood, Finset.biUnion_insert, added, if_neg huv]
  have hsub : hood N (S.erase v) ⊆ hood N S :=
    Finset.biUnion_subset_biUnion_of_subset_left N (Finset.erase_subset v S)
  have hgain :
      (added N v u ∪ hood N (S.erase v)) \ hood N S = added N v u \ hood N S := by
    simp [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hsub]
  have hloss :
      hood N S \ (added N v u ∪ hood N (S.erase v)) = exclusive N S v \ added N v u := by
    rw [← hood_sdiff_erase N S hv]
    ext y
    simp only [mem_sdiff, mem_union]
    tauto
  rw [hnew, ← hgain, ← hloss]
  exact Finset.card_sdiff_eq_card_sdiff_iff.symm

lemma count_moves (l r : ℕ) (N : Fin l → Finset (Fin r)) (S U : Finset (Fin l)) :
    (moves N S U).card = ∑ v ∈ S, ((boundary N S ∩ U).filter fun u =>
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card).card := by
  calc
    (moves N S U).card = ∑ p ∈ moves N S U, (1 : ℕ) := Finset.card_eq_sum_ones _
    _ = ∑ v ∈ S, ∑ u ∈ ((boundary N S ∩ U).filter fun u =>
          (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card),
          (1 : ℕ) := by
      refine Finset.sum_finset_product _ _ _ (f := fun _ => (1 : ℕ)) ?_
      intro p
      simp only [moves, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨hv, hu⟩, h⟩
        exact ⟨hv, hu, (move_card_iff N S hv p.2).mp h⟩
      · rintro ⟨hv, hu, h⟩
        exact ⟨⟨hv, hu⟩, (move_card_iff N S hv p.2).mpr h⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (Finset.card_eq_sum_ones _).symm

lemma regular_bound (l r dl dr : ℕ) (N : Fin l → Finset (Fin r))
    (S : Finset (Fin l)) (h : regular N dl dr) :
    S.card * dl ≤ (hood N S).card * dr := by
  unfold regular at h
  obtain ⟨hleft, hright⟩ := h
  calc
    S.card * dl = ∑ v ∈ S, (N v).card :=
      (Finset.sum_const_nat (s := S) (fun v _ => hleft v)).symm
    _ = ∑ v ∈ S, ∑ y ∈ N v, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact Finset.card_eq_sum_ones _
    _ = ∑ y ∈ hood N S, ∑ v ∈ S.filter (fun v => y ∈ N v), (1 : ℕ) := by
      refine Finset.sum_comm' (f := fun _ _ => (1 : ℕ)) ?_
      intro v y
      simp only [mem_filter]
      constructor
      · rintro ⟨hv, hy⟩
        refine ⟨⟨hv, hy⟩, ?_⟩
        change y ∈ S.biUnion N
        exact mem_biUnion.mpr ⟨v, hv, hy⟩
      · exact And.left
    _ = ∑ y ∈ hood N S, (S.filter fun v => y ∈ N v).card := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (Finset.card_eq_sum_ones _).symm
    _ ≤ ∑ y ∈ hood N S, dr := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← hright y]
      exact Finset.card_le_card
        (Finset.filter_subset_filter (fun v => y ∈ N v) (Finset.subset_univ S))
    _ = _ := Finset.sum_const_nat fun _ _ => rfl

def exampleGraph (v : Fin 10) : Finset (Fin 5) :=
  match v.val with
  | 0 => {0, 1}
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {0, 3}
  | 4 => {1, 2}
  | 5 => {1, 4}
  | 6 => {2, 3}
  | 7 => {2, 4}
  | _ => {3, 4}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma example_regular : regular exampleGraph 2 4 := by
  unfold regular
  decide +kernel

end OMA.Mo277276

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  refine ⟨OMA.Mo277276.count_moves, OMA.Mo277276.regular_bound, ?_⟩
  refine ⟨OMA.Mo277276.exampleGraph, {4, 6, 7}, {4, 6, 9}, {4, 5, 7},
    OMA.Mo277276.example_regular, ?_⟩
  decide +kernel
