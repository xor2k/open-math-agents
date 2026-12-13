import OMAStatements.S_mo_355946
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Combination

open scoped BigOperators

namespace OMA.BarycenterContraction

open OMA.S_mo_355946 (arithMean)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}

private theorem mean_eq_sum (x : Fin n → E) :
    arithMean x = ∑ i : Fin n, (n : ℝ)⁻¹ • x i := by
  rw [arithMean, Finset.smul_sum]

private theorem weights_sum (hn : 1 ≤ n) :
    (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  simp [nsmul_eq_mul, hn']

private theorem mean_mem (hn : 1 ≤ n) (x : Fin n → E) :
    arithMean x ∈ convexHull ℝ (Set.range x) := by
  rw [mean_eq_sum]
  exact (convex_convexHull ℝ (Set.range x)).sum_mem
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg n)) (weights_sum hn)
    (fun i _ => subset_convexHull ℝ (Set.range x) ⟨i, rfl⟩)

private theorem mean_affine (hn : 1 ≤ n) (x : Fin n → E) (T : E →ᵃ[ℝ] E) :
    arithMean (T ∘ x) = T (arithMean x) := by
  have as_combination (y : Fin n → E) :
      Finset.univ.affineCombination ℝ y (fun _ => (n : ℝ)⁻¹) = arithMean y := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (weights_sum hn), mean_eq_sum]
  rw [← as_combination (T ∘ x), ← as_combination x]
  symm
  exact Finset.univ.map_affineCombination x _ (weights_sum hn) T

private theorem half_lineMap (a b : E) :
    AffineMap.lineMap a b (1 / 2 : ℝ) = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
  rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

end OMA.BarycenterContraction

open OMA.BarycenterContraction
open OMA.S_mo_355946 (arithMean)

theorem OMA.solution : type_of% @OMA.S_mo_355946.main := by
  intro E S _ _ n hn f hf hperm haff
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x s
    exact (convex_convexHull ℝ (Set.range x)) (hf x s) (mean_mem hn x)
      (by norm_num) (by norm_num) (by norm_num)
  · intro x σ s
    rw [hperm x σ s]
    have hmean : arithMean (x ∘ σ) = arithMean x := by
      unfold arithMean
      rw [show (∑ i : Fin n, (x ∘ σ) i) = ∑ i : Fin n, x i from Equiv.sum_comp σ x]
    rw [hmean]
  · intro x T s
    rw [haff x T s, mean_affine hn x T, ← half_lineMap, ← half_lineMap,
      AffineMap.apply_lineMap]
