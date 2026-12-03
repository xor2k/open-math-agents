import OMAStatements.S_mo_341331
import Mathlib

open Polynomial

private lemma card_filter_le_two (n : ℕ) (x : ℝ) :
    ((Finset.Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ x ∧ x ≤ k + 1)).card ≤ 2 := by
  set T := (Finset.Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ x ∧ x ≤ k + 1)
  by_cases hT : T.Nonempty
  · have hsub : T ⊆ Finset.Icc (T.min' hT) (T.min' hT + 1) := by
      intro k hk
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le T k hk, ?_⟩
      have hk_mem := (Finset.mem_filter.mp hk).2
      have hm_mem := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
      have hreal : (k : ℝ) ≤ (T.min' hT : ℝ) + 1 := by linarith
      exact_mod_cast hreal
    calc T.card
        ≤ (Finset.Icc (T.min' hT) (T.min' hT + 1)).card := Finset.card_le_card hsub
      _ = 2 := by simp [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  constructor
  · intro p hp n
    let S : Finset ℕ :=
      p.roots.toFinset.biUnion (fun x => (Finset.Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ x ∧ x ≤ k + 1))
    have hsub : OMA.S_mo_341331.hits p n ⊆ (S : Set ℕ) := by
      intro k hk
      rcases hk with ⟨hk1, hkn, x, hx, hpx⟩
      simp only [Finset.mem_coe, S, Finset.mem_biUnion, Multiset.mem_toFinset, mem_roots',
        ne_eq, IsRoot.def, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨x, ⟨hp, hpx⟩, ⟨hk1, hkn⟩, hx.1, hx.2⟩
    calc (OMA.S_mo_341331.hits p n).ncard
        ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet S)
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ ∑ x ∈ p.roots.toFinset,
            ((Finset.Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ x ∧ x ≤ k + 1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ p.roots.toFinset, 2 := Finset.sum_le_sum (fun x _ => card_filter_le_two n x)
      _ = p.roots.toFinset.card * 2 := by simp
      _ = 2 * p.roots.toFinset.card := Nat.mul_comm _ _
      _ ≤ 2 * p.natDegree := by
          gcongr
          calc p.roots.toFinset.card
              ≤ p.roots.card := Multiset.toFinset_card_le p.roots
            _ ≤ p.natDegree := Polynomial.card_roots' p
  · intro h
    let p : ℝ[X] := X - C 2
    have hp : p ≠ 0 := by
      intro h0
      have := congr_arg (eval 0) h0
      simp [p] at this
    have hdeg : p.natDegree ≤ 1 := by
      simp [p]
    have h1 : 1 ∈ OMA.S_mo_341331.hits p 2 := by
      refine ⟨le_rfl, by norm_num, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp [p]
    have h2 : 2 ∈ OMA.S_mo_341331.hits p 2 := by
      refine ⟨by norm_num, le_rfl, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp [p]
    have hfin : (OMA.S_mo_341331.hits p 2).Finite := by
      refine (Finset.Icc 1 2).finite_toSet.subset ?_
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hk.1, hk.2.1⟩
    have hcard : 2 ≤ (OMA.S_mo_341331.hits p 2).ncard := by
      have hsub : ({1, 2} : Set ℕ) ⊆ OMA.S_mo_341331.hits p 2 := by
        intro k hk
        rcases hk with rfl | rfl <;> assumption
      calc 2 = ({1, 2} : Set ℕ).ncard := by
            rw [Set.ncard_pair (by norm_num)]
        _ ≤ (OMA.S_mo_341331.hits p 2).ncard := Set.ncard_le_ncard hsub hfin
    have hle := h p hp 2
    omega
