import OMAStatements.S_mo_423042
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace OMA.JM423042

open OMA.S_mo_423042

private noncomputable def atom (R : Type) [CommRing R] {ι : Type}
    (σ : Equiv.Perm ι) : MonoidAlgebra R (Equiv.Perm ι) :=
  MonoidAlgebra.single σ 1

variable (R : Type) [CommRing R]

private theorem atom_mul {ι : Type} (σ τ : Equiv.Perm ι) :
    atom R σ * atom R τ = atom R (σ * τ) := by
  simp [atom, MonoidAlgebra.single_mul_single]

private theorem move_swap {ι : Type} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    atom R σ * atom R (Equiv.swap i j) =
      atom R (Equiv.swap (σ i) (σ j)) * atom R σ := by
  rw [atom_mul, atom_mul, Equiv.mul_swap_eq_swap_mul]

private noncomputable def allSwaps {ι : Type} [DecidableEq ι] [Fintype ι] (j : ι) :
    MonoidAlgebra R (Equiv.Perm ι) :=
  ∑ i : ι, atom R (Equiv.swap i j)

private theorem allSwaps_comm {ι : Type} [DecidableEq ι] [Fintype ι]
    (σ : Equiv.Perm ι) {j : ι} (hj : σ j = j) :
    atom R σ * allSwaps R j = allSwaps R j * atom R σ := by
  simp only [allSwaps, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i : ι, atom R (Equiv.swap (σ i) j) * atom R σ := by
      exact Finset.sum_congr rfl fun i _ => by rw [move_swap, hj]
    _ = _ := Equiv.sum_comp σ (fun i => atom R (Equiv.swap i j) * atom R σ)

private theorem jm_relations (m : ℕ) :
    let a : Fin (m + 2) := Fin.castSucc (Fin.last m)
    let b : Fin (m + 2) := Fin.last (m + 1)
    (∀ σ : Equiv.Perm (Fin (m + 2)), σ a = a → σ b = b →
      atom R σ * jmX1 R m = jmX1 R m * atom R σ ∧
      atom R σ * jmX2 R m = jmX2 R m * atom R σ ∧
      atom R σ * jmS R m = jmS R m * atom R σ) ∧
    jmS R m * jmS R m = 1 ∧
    jmS R m * jmX2 R m - jmX1 R m * jmS R m = 1 ∧
    jmX1 R m * jmX2 R m = jmX2 R m * jmX1 R m := by
  let a : Fin (m + 2) := Fin.castSucc (Fin.last m)
  let b : Fin (m + 2) := Fin.last (m + 1)
  let s := jmS R m
  let c (i : Fin m) : Fin (m + 2) := i.castSucc.castSucc
  have hcA (i : Fin m) : c i ≠ a := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = m at hv
    omega
  have hcB (i : Fin m) : c i ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = m + 1 at hv
    omega
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change m = m + 1 at hv
    omega
  have hs : s = atom R (Equiv.swap a b) := rfl
  have hx1 : jmX1 R m = ∑ i : Fin m, atom R (Equiv.swap (c i) a) := rfl
  have hx2 : jmX2 R m = (∑ i : Fin m, atom R (Equiv.swap (c i) b)) + s := by
    change (∑ i : Fin (m + 1), atom R (Equiv.swap i.castSucc b)) = _
    rw [Fin.sum_univ_castSucc]
    rfl
  have hAllA : allSwaps R a = jmX1 R m + 1 + s := by
    rw [allSwaps, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hx1, hs]
    change (∑ i : Fin m, atom R (Equiv.swap (c i) a)) +
      atom R (Equiv.swap a a) + atom R (Equiv.swap b a) = _
    rw [Equiv.swap_self, Equiv.swap_comm b a]
    rfl
  have hAllB : allSwaps R b = jmX2 R m + 1 := by
    rw [allSwaps, Fin.sum_univ_castSucc]
    change jmX2 R m + atom R (Equiv.swap b b) = _
    rw [Equiv.swap_self]
    rfl
  have hX2 (σ : Equiv.Perm (Fin (m + 2))) (h : σ b = b) :
      atom R σ * jmX2 R m = jmX2 R m * atom R σ := by
    have hh := allSwaps_comm R σ h
    rw [hAllB, mul_add, add_mul, mul_one, one_mul] at hh
    exact add_right_cancel hh
  have hss : s * s = 1 := by
    rw [hs, atom_mul, Equiv.swap_mul_self]
    rfl
  refine ⟨?_, hss, ?_, ?_⟩
  · intro σ hA hB
    change σ a = a at hA
    change σ b = b at hB
    have hsComm : atom R σ * s = s * atom R σ := by
      rw [hs, move_swap, hA, hB]
    refine ⟨?_, hX2 σ hB, hsComm⟩
    have hh := allSwaps_comm R σ hA
    rw [hAllA] at hh
    simp only [mul_add, add_mul, mul_one, one_mul, hsComm] at hh
    exact add_right_cancel (add_right_cancel hh)
  · apply sub_eq_iff_eq_add.mpr
    rw [hx2, hx1, mul_add, hss, Finset.mul_sum, Finset.sum_mul, add_comm (1 : MonoidAlgebra R _)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change s * atom R (Equiv.swap (c i) b) = atom R (Equiv.swap (c i) a) * s
    rw [hs, move_swap, Equiv.swap_apply_of_ne_of_ne (hcA i) (hcB i),
      Equiv.swap_apply_right]
  · rw [hx1, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      hX2 (Equiv.swap (c i) a) (Equiv.swap_apply_of_ne_of_ne (hcB i).symm hab.symm)

end OMA.JM423042

theorem OMA.solution : type_of% @OMA.S_mo_423042.main :=
  OMA.JM423042.jm_relations
