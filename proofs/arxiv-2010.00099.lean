import OMAStatements.S_arxiv_2010_00099
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D instV instD δ split iterate graded coradical
  have inclusion : ∀ k, graded k ⊆ coradical k := by
    intro k a ha i
    by_cases hki : k < i.val
    · rw [ha i hki, map_zero]
    · funext w
      exfalso
      have hsum : (∑ j : Fin (k + 1), 1) ≤ ∑ j, w.val j :=
        Finset.sum_le_sum (fun j _ => Nat.succ_le_of_lt (w.property.1 j))
      simp [w.property.2] at hsum
      exact hki hsum
  refine ⟨inclusion, ?_⟩
  intro injective k
  refine Set.Subset.antisymm (inclusion k) ?_
  intro a ha i hki
  have vanish (l : ℕ) (hkl : k ≤ l) : δ l i (a i) = 0 := by
    induction l, hkl using Nat.le_induction with
    | base => exact ha i
    | succ l _ ih => rw [iterate l i, AddMonoidHom.comp_apply, ih, map_zero]
  have hi : 0 < i.val := (Nat.zero_le k).trans_lt hki
  apply injective i hi
  rw [map_zero]
  exact vanish (i.val - 1) (Nat.le_sub_one_of_lt hki)
