import OMAStatements.S_mo_466169
import Mathlib

namespace OMA.P466169
open OMA.S_mo_466169

lemma erase_cases {m : ℕ} (A B : Finset (Fin (m+1))) (hne : A ≠ B)
    (h : A.erase 0 = B.erase 0) :
    dirEdge A B ∨ dirEdge B A := by
  by_cases hA : (0 : Fin (m+1)) ∈ A <;> by_cases hB : (0 : Fin (m+1)) ∈ B
  · exfalso; apply hne
    rw [← Finset.insert_erase hA, ← Finset.insert_erase hB, h]
  · right
    refine ⟨0, hB, ?_⟩
    rw [← Finset.insert_erase hA, h, Finset.erase_eq_of_notMem hB]
  · left
    refine ⟨0, hA, ?_⟩
    rw [← Finset.insert_erase hB, ← h, Finset.erase_eq_of_notMem hA]
  · exfalso; apply hne
    rw [← Finset.erase_eq_of_notMem hA, h, Finset.erase_eq_of_notMem hB]

lemma ge_one {n : ℕ} (S : Finset (Finset (Fin n))) (u v : Finset (Fin n)) (hu : u ∈ S) (hv : v ∈ S)
    (h : dirEdge u v) : 1 ≤ min (maxInDeg S) (maxOutDeg S) := by
  apply le_min
  · have h1 : inDeg S v ≤ maxInDeg S := Finset.le_sup (f := inDeg S) hv
    have h2 : 0 < inDeg S v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, h⟩⟩
    omega
  · have h1 : outDeg S u ≤ maxOutDeg S := Finset.le_sup (f := outDeg S) hu
    have h2 : 0 < outDeg S u := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
    omega

lemma part1 {m : ℕ} (S : Finset (Finset (Fin (m+1)))) (hS : 2 ^ (m + 1 - 1) < S.card) :
    1 ≤ min (maxInDeg S) (maxOutDeg S) := by
  have hc : (Finset.univ.erase (0 : Fin (m+1))).powerset.card = 2 ^ m := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hlt : (Finset.univ.erase (0 : Fin (m+1))).powerset.card < S.card := by
    rw [hc]; simpa using hS
  obtain ⟨A, hA, B, hB, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun A : Finset (Fin (m+1)) => A.erase 0) (by
      intro A _
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.erase_subset_erase _ (Finset.subset_univ _))
  rcases erase_cases A B hne heq with h | h
  · exact ge_one S A B hA hB h
  · exact ge_one S B A hB hA h

def flip0 {m : ℕ} (A : Finset (Fin (m+1))) : Finset (Fin (m+1)) :=
  if (0 : Fin (m+1)) ∈ A then A.erase 0 else insert 0 A

lemma flip0_inv {m : ℕ} (A : Finset (Fin (m+1))) : flip0 (flip0 A) = A := by
  unfold flip0
  by_cases h : (0 : Fin (m+1)) ∈ A
  · simp [h]
  · simp [h]

lemma flip0_card {m : ℕ} (A : Finset (Fin (m+1))) :
    (flip0 A).card = A.card + 1 ∨ A.card = (flip0 A).card + 1 := by
  unfold flip0
  by_cases h : (0 : Fin (m+1)) ∈ A
  · right; rw [if_pos h, Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨0, h⟩
    omega
  · left; rw [if_neg h, Finset.card_insert_of_notMem h]

lemma part2 {m : ℕ} : ∃ S : Finset (Finset (Fin (m+1))), S.card = 2 ^ (m + 1 - 1) + 1 ∧
    min (maxInDeg S) (maxOutDeg S) = 1 := by
  classical
  set n := m + 1 with hn
  set P : Finset (Finset (Fin n)) := Finset.univ.filter (fun A => A.card % 2 ≠ n % 2) with hP
  have hcP : P.card = 2 ^ m := by
    have h1 : P.card = (Finset.univ.filter (fun A : Finset (Fin n) => ¬ (A.card % 2 ≠ n % 2))).card := by
      apply Finset.card_nbij' flip0 flip0
      · intro A hA
        simp only [hP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA ⊢
        rcases flip0_card A with h | h <;> omega
      · intro A hA
        simp only [hP, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hA ⊢
        rcases flip0_card A with h | h <;> omega
      · intro A _; exact flip0_inv A
      · intro A _; exact flip0_inv A
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
      (fun A : Finset (Fin n) => A.card % 2 ≠ n % 2)
    rw [← hP, ← h1, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h2
    have h3 : 2 ^ n = 2 * 2 ^ m := by rw [hn, pow_succ]; ring
    omega
  have hu : (Finset.univ : Finset (Fin n)) ∉ P := by
    simp [hP]
  refine ⟨insert Finset.univ P, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hu, hcP]; simp [hn]
  · have hcard : 2 ^ (m + 1 - 1) < (insert Finset.univ P).card := by
      rw [Finset.card_insert_of_notMem hu, hcP]; simp [hn]
    have hge := part1 _ hcard
    have hle : maxOutDeg (insert Finset.univ P) ≤ 1 := by
      apply Finset.sup_le
      intro v hv
      show (Finset.filter (fun w => dirEdge v w) (insert Finset.univ P)).card ≤ 1
      calc _ ≤ ({Finset.univ} : Finset (Finset (Fin n))).card := by
            apply Finset.card_le_card
            intro w hw
            rw [Finset.mem_filter] at hw
            obtain ⟨hw1, i, hi, rfl⟩ := hw
            rw [Finset.mem_singleton]
            rcases Finset.mem_insert.mp hw1 with h | h
            · exact h
            · exfalso
              rcases Finset.mem_insert.mp hv with hv' | hv'
              · subst hv'; exact hi (Finset.mem_univ _)
              · simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at h hv'
                rw [Finset.card_insert_of_notMem hi] at h
                omega
        _ = 1 := Finset.card_singleton _
    have : min (maxInDeg (insert Finset.univ P)) (maxOutDeg (insert Finset.univ P)) ≤ 1 :=
      le_trans (min_le_right _ _) hle
    omega

end OMA.P466169

theorem OMA.solution : type_of% @OMA.S_mo_466169.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨fun S hS => OMA.P466169.part1 S hS, OMA.P466169.part2⟩
