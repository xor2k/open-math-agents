import OMAStatements.S_mo_402083
import Mathlib

open OMA.S_mo_402083

theorem OMA.solution : type_of% @OMA.S_mo_402083.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Mod-invariance of orbit sum and nonlinear composition g o f_gamma
    intro G A X _ _ _ _ l f g heq h x
    congr 1
    have hsum : (∑ a : A, f (l a (h • x))) = ∑ a : A, f (l (h • a) (h • x)) :=
      (Equiv.sum_comp (MulAction.toPerm h) (fun a : A => f (l a (h • x)))).symm
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ => by rw [heq h a x]
  · -- (2) Orbit-stabilizer theorem
    intro G A _ _ _ a
    rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G a)]
    exact Subgroup.index_mul_card (MulAction.stabilizer G a)
  · -- (3) Positivity of Mirzakhani symmetry factor
    intro M s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · -- (4) Jensen lower bound for convex g applied to average
    intro s g n hn x hconv hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (n : ℝ)⁻¹ :=
      fun _ _ => inv_nonneg.mpr hn_pos.le
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hn_pos.ne']
    have hj := hconv.map_sum_le hw_nn hw_sum (fun i _ => hx i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    simpa only [div_eq_inv_mul] using hj
  · -- (5) Second-moment diagonal + off-diagonal decomposition
    intro n f
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ i : Fin n,
        f i * (∑ j : Fin n, f j) =
          (f i) ^ 2 + ∑ j ∈ Finset.univ.erase i, f i * f j := fun i => by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
