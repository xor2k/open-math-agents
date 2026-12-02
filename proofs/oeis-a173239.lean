import OMAStatements.S_oeis_a173239
import Mathlib

open Finset OMA.S_oeis_a173239

namespace Aux173239

/-- partitions of m with at least j parts equal to k, in bijection with partitions of m - j k -/
def shiftEquiv (k j m : ℕ) (hk : 1 ≤ k) (hjm : j * k ≤ m) :
    {π : Nat.Partition m // j ≤ π.parts.count k} ≃ Nat.Partition (m - j * k) where
  toFun π := ⟨π.1.parts - Multiset.replicate j k, by
      intro i hi
      exact π.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi), by
      have hle : Multiset.replicate j k ≤ π.1.parts := Multiset.le_count_iff_replicate_le.mp π.2
      have h1 := π.1.parts_sum
      have h2 : (π.1.parts - Multiset.replicate j k).sum + (Multiset.replicate j k).sum = π.1.parts.sum := by
        rw [← Multiset.sum_add, tsub_add_cancel_of_le hle]
      simp at h2
      omega⟩
  invFun σ := ⟨⟨σ.parts + Multiset.replicate j k, by
      intro i hi
      rcases Multiset.mem_add.mp hi with h | h
      · exact σ.parts_pos h
      · rw [Multiset.eq_of_mem_replicate h]; omega, by
      have := σ.parts_sum
      simp [Multiset.sum_add]
      omega⟩, by
      simp [Multiset.count_add, Multiset.count_replicate]⟩
  left_inv π := by
    apply Subtype.ext; apply Nat.Partition.ext
    have hle : Multiset.replicate j k ≤ π.1.parts := Multiset.le_count_iff_replicate_le.mp π.2
    show π.1.parts - Multiset.replicate j k + Multiset.replicate j k = π.1.parts
    exact tsub_add_cancel_of_le hle
  right_inv σ := by
    apply Nat.Partition.ext
    show σ.parts + Multiset.replicate j k - Multiset.replicate j k = σ.parts
    simp


lemma count_mul_le (k m : ℕ) (π : Nat.Partition m) : π.parts.count k * k ≤ m := by
  have hle : Multiset.replicate (π.parts.count k) k ≤ π.parts :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have h := π.parts_sum
  rw [ht] at h
  simp [Multiset.sum_add] at h
  omega

lemma card_filter (k j m : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Nat.Partition m)).filter (fun π => j ≤ π.parts.count k)).card
      = if j * k ≤ m then p (m - j * k) else 0 := by
  split_ifs with h
  · classical
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (shiftEquiv k j m hk h))
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hj
    have := count_mul_le k m π
    exact h (le_trans (Nat.mul_le_mul_right k hj) this)

theorem main (k n : ℕ) (hk : 1 ≤ k) : rowSum k n = numParts k (n + k) := by
  have h1 : ∀ π : Nat.Partition (n + k), π.parts.count k =
      ∑ j ∈ Finset.range (n + k), if j + 1 ≤ π.parts.count k then 1 else 0 := by
    intro π
    rw [Finset.sum_boole]
    have : π.parts.count k ≤ n + k := by
      have := count_mul_le k (n + k) π
      nlinarith
    have e : (Finset.range (n + k)).filter (fun j => j + 1 ≤ π.parts.count k) = Finset.range (π.parts.count k) := by
      ext j; simp; omega
    rw [e]; simp
  unfold numParts
  rw [Finset.sum_congr rfl (fun π _ => h1 π), Finset.sum_comm]
  simp_rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [card_filter k _ _ hk]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + k)).filter (fun j => (j + 1) * k ≤ n + k) = Finset.range (n / k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have : j * k ≤ n ↔ j ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).symm
    have h3 : (j + 1) * k = j * k + k := by ring
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h
      have : j ≤ n := le_trans (by omega : j ≤ n / k) (Nat.div_le_self _ _)
      omega
  rw [e]
  unfold rowSum T
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  have h3 : (j + 1) * k = j * k + k := by ring
  rw [h3, Nat.mul_comm k j]
  omega
end Aux173239

theorem OMA.solution : type_of% @OMA.S_oeis_a173239.main := by
  intro k n hk
  exact Aux173239.main k n hk
