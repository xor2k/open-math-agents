import OMAStatements.S_mo_72411
import Mathlib

namespace OMA.P72411
open Finset

theorem ramsey {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k i j : ℕ, i + j = k → ∀ s : Finset V, (i + j).choose i ≤ s.card →
      (∃ t ⊆ s, G.IsNClique (i + 1) t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique (j + 1) t) := by
  intro k
  induction k with
  | zero =>
    intro i j hij s hs
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp at hs
    obtain ⟨v, hv⟩ := hs
    exact Or.inl ⟨{v}, by simpa using hv, by simp⟩
  | succ k ih =>
    intro i j hij s hs
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp at hs
      obtain ⟨v, hv⟩ := hs
      exact Or.inl ⟨{v}, by simpa using hv, by simp⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at hs
      obtain ⟨v, hv⟩ := hs
      exact Or.inr ⟨{v}, by simpa using hv, by simp⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hpas : (i + 1 + (j + 1)).choose (i + 1) =
        (i + (j + 1)).choose i + ((i + 1) + j).choose (i + 1) := by
      rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by omega, Nat.choose_succ_succ]
      congr 2; omega
    have hpos : 0 < (i + (j + 1)).choose i := Nat.choose_pos (by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    set N := (s.erase v).filter (fun w => G.Adj v w)
    set M := (s.erase v).filter (fun w => ¬ G.Adj v w)
    have hNM : N.card + M.card = s.card - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    by_cases hN : (i + (j + 1)).choose i ≤ N.card
    · rcases ih i (j + 1) (by omega) N hN with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
      · left
        refine ⟨insert v t, ?_, hc.insert ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (ht hx))
        · intro b hb
          exact (Finset.mem_filter.mp (ht hb)).2
      · right
        exact ⟨t, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (ht hx)), hc⟩
    · have hM : ((i + 1) + j).choose (i + 1) ≤ M.card := by omega
      rcases ih (i + 1) j (by omega) M hM with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
      · left
        exact ⟨t, fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (ht hx)), hc⟩
      · right
        refine ⟨insert v t, ?_, hc.insert ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (ht hx))
        · intro b hb
          have hb' := Finset.mem_filter.mp (ht hb)
          rw [SimpleGraph.compl_adj]
          refine ⟨?_, hb'.2⟩
          intro h; subst h
          simp at hb'

theorem count_zero (i j n : ℕ) (hn : (i + j).choose i ≤ n) : OMA.S_mo_72411.count i j n = 0 := by
  unfold OMA.S_mo_72411.count
  convert Set.ncard_empty (SimpleGraph (Fin n))
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h1, -, h2⟩
  classical
  rcases ramsey G _ i j rfl Finset.univ (by simpa using hn) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · exact h1 t ht
  · exact h2 t ht

theorem count_le (i j m : ℕ) : OMA.S_mo_72411.count i j m ≤ 2 ^ m.choose 2 := by
  classical
  unfold OMA.S_mo_72411.count
  refine (Set.ncard_le_card _).trans ?_
  have hinj : Function.Injective (fun G : SimpleGraph (Fin m) =>
      (fun e : (⊤ : SimpleGraph (Fin m)).edgeSet => decide (e.1 ∈ G.edgeSet) :
        SimpleGraph.TopEdgeLabeling (Fin m) Bool)) := by
    intro G H h
    apply SimpleGraph.edgeSet_injective
    ext e
    by_cases he : e.IsDiag
    · constructor
      · intro h'; exact absurd he (G.not_isDiag_of_mem_edgeSet h')
      · intro h'; exact absurd he (H.not_isDiag_of_mem_edgeSet h')
    · have hm : e ∈ (⊤ : SimpleGraph (Fin m)).edgeSet := by
        rw [SimpleGraph.edgeSet_top]; exact he
      have := congrFun h ⟨e, hm⟩
      simpa using this
  have := Nat.card_le_card_of_injective (β := SimpleGraph.TopEdgeLabeling (Fin m) Bool) _ hinj
  rw [Nat.card_eq_fintype_card (α := SimpleGraph.TopEdgeLabeling (Fin m) Bool),
    SimpleGraph.card_topEdgeLabeling] at this
  simpa using this

theorem sol : ∀ i j : ℕ,
    let R := (i + j).choose i
    (∀ n ≥ R, OMA.S_mo_72411.count i j n = 0) ∧
      (∑' n : ℕ, OMA.S_mo_72411.count i j (n + 1)) ≤
        ∑ n ∈ Finset.range (R - 1), 2 ^ (n + 1).choose 2 := by
  intro i j R
  have hR : 0 < R := Nat.choose_pos (by omega)
  refine ⟨fun n hn => count_zero i j n hn, ?_⟩
  rw [tsum_eq_sum (s := Finset.range (R - 1))]
  · exact Finset.sum_le_sum fun n _ => count_le i j (n + 1)
  · intro n hn
    simp at hn
    exact count_zero i j (n + 1) (by omega)

end OMA.P72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := OMA.P72411.sol
