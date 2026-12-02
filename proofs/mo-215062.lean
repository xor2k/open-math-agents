import OMAStatements.S_mo_215062
import Mathlib

namespace OMA.S_mo_215062.Sol

open Finset

theorem key (T S N k : ℕ) (U : Finset (Fin T)) :
    ((Fintype.piFinset (fun _ : Fin k => powersetCard N (univ : Finset (Fin T ⊕ Fin S)))).filter
      (fun x => ∀ j ∈ U, ∀ t, Sum.inl j ∉ x t)).card
      = ((T - U.card + S).choose N) ^ k := by
  have h : ((Fintype.piFinset (fun _ : Fin k => powersetCard N (univ : Finset (Fin T ⊕ Fin S)))).filter
      (fun x => ∀ j ∈ U, ∀ t, Sum.inl j ∉ x t))
      = Fintype.piFinset (fun _ : Fin k => powersetCard N ((univ : Finset (Fin T ⊕ Fin S)) \ U.map ⟨Sum.inl, Sum.inl_injective⟩)) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, mem_powersetCard, subset_univ, true_and, subset_sdiff,
      disjoint_left, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩ t
      refine ⟨?_, h1 t⟩
      intro a ha hU
      obtain ⟨j, hj, rfl⟩ := hU
      exact h2 j hj t ha
    · intro h
      refine ⟨fun t => (h t).2, fun j hj t ha => ?_⟩
      exact (h t).1 ha ⟨j, hj, rfl⟩
  rw [h, Fintype.card_piFinset]
  simp only [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_map, card_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_sum]
  have : T + S - U.card = T - U.card + S := by
    have := Finset.card_le_univ U
    simp at this
    omega
  rw [this]

theorem sol : ∀ T S N k : ℕ, (Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // OMA.S_mo_215062.Good T S N k x} : ℤ) =
      ∑ i ∈ Finset.range (T + 1),
        (-1 : ℤ) ^ i * (T.choose i : ℤ) * ((T - i + S).choose N : ℤ) ^ k := by
  intro T S N k
  set F := Fintype.piFinset (fun _ : Fin k => powersetCard N (univ : Finset (Fin T ⊕ Fin S))) with hF
  have h1 : Nat.card {x : Fin k → Finset (Fin T ⊕ Fin S) // OMA.S_mo_215062.Good T S N k x}
      = (F.filter (fun x => ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t)).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro x
    simp [OMA.S_mo_215062.Good, hF, Fintype.mem_piFinset, mem_powersetCard]
  rw [h1, Finset.card_filter]
  have h2 : ∀ x : Fin k → Finset (Fin T ⊕ Fin S),
      (if ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t then (1:ℤ) else 0) =
      ∑ U ∈ (univ : Finset (Fin T)).powerset,
        (-1:ℤ) ^ U.card * (if ∀ j ∈ U, ∀ t, Sum.inl j ∉ x t then 1 else 0) := by
    intro x
    classical
    set Bad : Finset (Fin T) := univ.filter (fun j => ∀ t, Sum.inl j ∉ x t) with hB
    have : ∀ U : Finset (Fin T), (if ∀ j ∈ U, ∀ t, Sum.inl j ∉ x t then (1:ℤ) else 0)
        = if U ⊆ Bad then 1 else 0 := by
      intro U
      simp [hB, subset_iff]
    simp_rw [this]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have : (univ : Finset (Fin T)).powerset.filter (fun U => U ⊆ Bad) = Bad.powerset := by
      ext U; simp
    rw [this, Finset.sum_powerset_neg_one_pow_card]
    simp [hB, Finset.filter_eq_empty_iff]
  push_cast
  have h3 : ∀ x : Fin k → Finset (Fin T ⊕ Fin S), ((if ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t then 1 else 0 : ℕ) : ℤ) =
      (if ∀ j : Fin T, ∃ t, Sum.inl j ∈ x t then (1:ℤ) else 0) := by
    intro x; split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h4 : ∀ U ∈ (univ : Finset (Fin T)).powerset,
      ∑ x ∈ F, (-1:ℤ) ^ U.card * (if ∀ j ∈ U, ∀ t, Sum.inl j ∉ x t then 1 else 0)
      = (-1:ℤ) ^ U.card * (((T - U.card + S).choose N : ℤ)) ^ k := by
    intro U _
    rw [← Finset.mul_sum, Finset.sum_boole]
    rw [key]; push_cast; rfl
  rw [Finset.sum_congr rfl h4]
  rw [Finset.sum_powerset_apply_card (fun m => (-1:ℤ) ^ m * (((T - m + S).choose N : ℤ)) ^ k)]
  apply Finset.sum_congr (by simp)
  intro i _
  simp [nsmul_eq_mul]
  ring
end OMA.S_mo_215062.Sol

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := OMA.S_mo_215062.Sol.sol
