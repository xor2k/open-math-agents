import OMAStatements.S_mo_182619
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finite.Sigma

namespace OMA.S_mo_182619_helper

open OMA.S_mo_182619

private lemma finite_allocation {n d : ℕ} : ∀ p (U : Finset (Fin n)), Finite (Allocation d p U)
  | 0, _ => by dsimp [Allocation]; infer_instance
  | p + 1, U => by
    dsimp [Allocation]
    have : ∀ A : U.powerset, Finite (Allocation d p (U \ A.val)) :=
      fun A => finite_allocation p (U \ A.val)
    infer_instance

private lemma finite_forest {n d : ℕ} : ∀ h p (U : Finset (Fin n)), Finite (Forest d h p U)
  | 0, _, _ => by dsimp [Forest]; infer_instance
  | h + 1, p, U => by
    dsimp [Forest]
    have : ∀ A : U.powerset, Finite (Allocation d p A.val) :=
      fun A => finite_allocation p A.val
    have : ∀ A : U.powerset, Finite (Forest d h A.val.card (U \ A.val)) :=
      fun A => finite_forest h A.val.card (U \ A.val)
    infer_instance

private lemma card_allocation {n d : ℕ} : ∀ p (U : Finset (Fin n)),
    Nat.card (Allocation d p U) = distributions d p U.card
  | 0, U => by
    dsimp [Allocation, distributions]
    by_cases hU : U = ∅
    · simp [hU]
    · have hcard : U.card ≠ 0 := by simpa [Finset.card_eq_zero] using hU
      simp [hU, hcard]
  | p + 1, U => by
    dsimp [Allocation, distributions]
    have : ∀ A : U.powerset, Finite (Allocation d p (U \ A.val)) :=
      fun A => finite_allocation p (U \ A.val)
    rw [Nat.card_sigma]
    simp_rw [Nat.card_prod, Nat.card_fin]
    have ih : ∀ A : U.powerset, Nat.card (Allocation d p (U \ A.val)) =
        distributions d p (U.card - A.val.card) := fun A => by
      rw [card_allocation p (U \ A.val), Finset.card_sdiff_of_subset (Finset.mem_powerset.mp A.2)]
    simp_rw [ih]
    rw [Finset.sum_coe_sort U.powerset
      (fun A => (if A.card ≤ d then 1 else 0) * distributions d p (U.card - A.card))]
    exact Finset.sum_powerset_apply_card
      (fun j => (if j ≤ d then 1 else 0) * distributions d p (U.card - j))

private lemma card_forest {n d : ℕ} : ∀ h p (U : Finset (Fin n)),
    Nat.card (Forest d h p U) = forests d h p U.card
  | 0, _, U => by
    dsimp [Forest, forests]
    by_cases hU : U = ∅
    · simp [hU]
    · have hcard : U.card ≠ 0 := by simpa [Finset.card_eq_zero] using hU
      simp [hU, hcard]
  | h + 1, p, U => by
    dsimp [Forest, forests]
    have : ∀ A : U.powerset, Finite (Allocation d p A.val) :=
      fun A => finite_allocation p A.val
    have : ∀ A : U.powerset, Finite (Forest d h A.val.card (U \ A.val)) :=
      fun A => finite_forest h A.val.card (U \ A.val)
    rw [Nat.card_sigma]
    simp_rw [Nat.card_prod, card_allocation]
    have ih : ∀ A : U.powerset, Nat.card (Forest d h A.val.card (U \ A.val)) =
        forests d h A.val.card (U.card - A.val.card) := fun A => by
      rw [card_forest h A.val.card (U \ A.val),
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp A.2)]
    simp_rw [ih]
    rw [Finset.sum_coe_sort U.powerset
      (fun A => distributions d p A.card * forests d h A.card (U.card - A.card))]
    exact Finset.sum_powerset_apply_card
      (fun j => distributions d p j * forests d h j (U.card - j))

private lemma card_tree (d h n : ℕ) :
    Nat.card (S_mo_182619.Tree d h n) = n * forests d h 1 (n - 1) := by
  dsimp [S_mo_182619.Tree]
  have : ∀ r : Fin n, Finite (Forest d h 1 (Finset.univ.erase r)) :=
    fun r => finite_forest h 1 (Finset.univ.erase r)
  rw [Nat.card_sigma]
  have hterm : ∀ r : Fin n, Nat.card (Forest d h 1 (Finset.univ.erase r)) = forests d h 1 (n - 1) := by
    intro r
    rw [card_forest h 1 (Finset.univ.erase r), Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

end OMA.S_mo_182619_helper

theorem OMA.solution : type_of% @OMA.S_mo_182619.main := by
  intro d h v
  refine Finset.sum_congr rfl fun n _ => ?_
  exact OMA.S_mo_182619_helper.card_tree d h n
