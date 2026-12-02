import OMAStatements.S_mo_90430
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Set

open Function

/- adapted from `periodicPts_nonempty` in proofs/oeis-a216971.lean -/
private lemma finite_periodicPts_nonempty {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    (periodicPts f).Nonempty := by
  inhabit α
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => f^[k] default)
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨f^[i] default, j - i, by omega, ?_⟩
  change f^[j - i] (f^[i] default) = f^[i] default
  rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]

/-- The cyclic indices form a permutation submatrix and contain the indices of every
permutation submatrix. -/
theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  classical
  intro n L hn h01 hsum
  have hexists (i : Fin n) : ∃ j, L i j = 1 := by
    have hpos : 0 < ∑ j, L i j := by rw [hsum]; exact Nat.zero_lt_one
    obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => Nat.zero_le (L i j))).mp hpos
    exact ⟨j, (h01 i j).resolve_left (Nat.ne_of_gt hj)⟩
  choose f hf using hexists
  have hrow (i j : Fin n) : L i j = if j = f i then 1 else 0 := by
    by_cases hj : j = f i
    · simpa [hj] using hf i
    have hzero : ∑ k ∈ Finset.univ.erase (f i), L i k = 0 := by
      have h := Finset.sum_erase_add (s := Finset.univ) (L i) (Finset.mem_univ (f i))
      rw [hf i, hsum i] at h
      omega
    rw [if_neg hj]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (L i k))).mp hzero j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  let S : Finset (Fin n) := Finset.univ.filter (· ∈ periodicPts f)
  have hmem (i : Fin n) : i ∈ S ↔ i ∈ periodicPts f := by simp [S]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := finite_periodicPts_nonempty f
  have hS : (S : Set (Fin n)) = periodicPts f := Set.ext hmem
  have hbij : Set.BijOn f (S : Set (Fin n)) (S : Set (Fin n)) := by
    rw [hS]
    exact bijOn_periodicPts f
  let σ : Equiv.Perm S := hbij.equiv f
  refine ⟨S.card, Finset.card_pos.mpr ⟨x, (hmem x).mpr hx⟩, ?_, S, ⟨rfl, ?_⟩, ?_⟩
  · simpa using Finset.card_le_univ S
  · refine ⟨σ, fun i j => ?_⟩
    rw [hrow]
    simp only [← Subtype.coe_inj]
    rfl
  · rintro T ⟨hcard, τ, hτ⟩
    apply Finset.eq_of_subset_of_card_le _ hcard.ge
    intro i hi
    have hsemi : Semiconj (Subtype.val : T → Fin n) τ f := by
      intro a
      have h : L a (τ a) = 1 := by simpa using hτ a (τ a)
      by_contra hne
      rw [hrow, if_neg hne] at h
      exact Nat.zero_ne_one h
    obtain ⟨k, hk, hperiod⟩ := mem_periodicPts.mp (τ.injective.mem_periodicPts ⟨i, hi⟩)
    apply (hmem i).mpr
    refine mk_mem_periodicPts hk ?_
    exact ((hsemi.iterate_right k ⟨i, hi⟩).symm.trans (congrArg Subtype.val hperiod.eq))
