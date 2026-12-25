import OMAStatements.S_mo_404382
import Mathlib

open OMA.S_mo_404382

theorem OMA.solution : type_of% @OMA.S_mo_404382.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d b
    constructor
    · unfold bEven bOdd
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (d + 1) => Even k.val) b
    · unfold bEven bOdd
      have h1 : (∑ k : Fin (d + 1), (-1 : ℤ) ^ k.val * (b k : ℤ)) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => Even k.val), (-1 : ℤ) ^ k.val * (b k : ℤ)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ Even k.val), (-1 : ℤ) ^ k.val * (b k : ℤ)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      rw [h1]
      have hev : (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => Even k.val),
          (-1 : ℤ) ^ k.val * (b k : ℤ)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => Even k.val), (b k : ℤ) :=
        Finset.sum_congr rfl fun k hk => by
          rw [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
      have hodd : (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ Even k.val),
          (-1 : ℤ) ^ k.val * (b k : ℤ)) =
          -(∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ Even k.val), (b k : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have ho : Odd k.val := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
        rw [ho.neg_one_pow]; ring
      rw [hev, hodd]; push_cast; ring
  · intro g hg
    dsimp only
    have hev : bEven (![1, 2 * g, 1] : Fin 3 → ℕ) = 2 := by
      unfold bEven
      have hset : Finset.univ.filter (fun k : Fin 3 => Even k.val) = {0, 2} := by decide
      rw [hset, Finset.sum_pair (by decide)]; simp
    have hodd : bOdd (![1, 2 * g, 1] : Fin 3 → ℕ) = 2 * g := by
      unfold bOdd
      have hset : Finset.univ.filter (fun k : Fin 3 => ¬ Even k.val) = {1} := by decide
      rw [hset, Finset.sum_singleton]; simp
    rw [hev, hodd]
    exact ⟨rfl, rfl, by omega, by omega⟩
  · intro d h
    have hterm : ∀ p : Fin (d + 1), h p p ≤ ∑ q : Fin (d + 1), h p q := fun p =>
      Finset.single_le_sum (f := fun q => h p q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    refine ⟨Finset.sum_le_sum fun p _ => hterm p, ?_⟩
    rintro ⟨p0, q0, hne, hpos⟩
    refine Finset.sum_lt_sum (fun p _ => hterm p) ⟨p0, Finset.mem_univ p0, ?_⟩
    have hpair : h p0 p0 + h p0 q0 ≤ ∑ q : Fin (d + 1), h p0 q := by
      have hsub : ({p0, q0} : Finset (Fin (d + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => h p0 q) hsub
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hne] at this
      exact this
    omega
