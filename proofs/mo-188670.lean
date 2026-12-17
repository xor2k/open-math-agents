import OMAStatements.S_mo_188670
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

open OMA.S_mo_188670
open Module LinearMap

namespace OMA.Jones

private lemma eigen_le {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) (a : K) (ha : a ≠ 0) :
    finrank K (ker (g.comp f - a • LinearMap.id)) ≤
      finrank K (ker (f.comp g - a • LinearMap.id)) := by
  let E := ker (g.comp f - a • LinearMap.id)
  let F := ker (f.comp g - a • LinearMap.id)
  have eig (x : E) : g (f x.val) = a • x.val := by
    exact sub_eq_zero.mp (show g (f x.val) - a • x.val = 0 from x.property)
  let T : E →ₗ[K] F :=
    { toFun := fun x => ⟨f x.val, by
        change f (g (f x.val)) - a • f x.val = 0
        rw [eig, map_smul, sub_self]⟩
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul f c x.val) }
  apply LinearMap.finrank_le_finrank_of_injective (f := T)
  intro x y h
  have he : f x.val = f y.val := congrArg Subtype.val h
  apply Subtype.ext
  apply smul_right_injective _ ha
  exact (eig x).symm.trans ((congrArg g he).trans (eig y))

private lemma telescope (c k b : ℕ → ℤ) (h : ∀ i, c i = b i + k i) (m : ℕ) :
    intSum (fun i => (-1 : ℤ) ^ i * c i) (m + 1) =
      intSum (fun i => (-1 : ℤ) ^ i * (k i - if i = 0 then 0 else b (i - 1))) (m + 1) +
        (-1 : ℤ) ^ m * b m := by
  induction m with
  | zero => simp [intSum, h, add_comm]
  | succ m ih =>
    conv_rhs =>
      lhs
      rw [intSum]
    rw [intSum, ih, h (m + 1), if_neg (Nat.succ_ne_zero m),
      Nat.add_sub_cancel, pow_succ]
    ring

private lemma sum_range (f : ℕ → ℤ) (m : ℕ) :
    intSum f m = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [intSum]
  | succ m ih => rw [intSum, ih, Finset.sum_range_succ]

private lemma pairs (f : ℕ → ℤ) (m : ℕ) :
    intSum f (2 * m) = intSum (fun i => f (2 * i) + f (2 * i + 1)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [intSum, ih, add_assoc]

private lemma height (n s : ℕ) : popcount n s < n + 1 := by
  induction n generalizing s with
  | zero => simp [popcount]
  | succ n ih =>
    rw [popcount]
    have := ih (s / 2)
    omega

end OMA.Jones

open OMA.Jones

theorem OMA.solution : type_of% @OMA.S_mo_188670.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V W _ _ _ _ _ _ f g
    constructor
    · intro a ha
      exact le_antisymm (eigen_le f g a ha) (eigen_le g f a ha)
    · intro hr
      have hf := finrank_range_add_finrank_ker f
      have hg := finrank_range_add_finrank_ker g
      omega
  · intro K _ n C _ _ _ d hd
    have H := telescope (fun i => (finrank K (C i) : ℤ))
      (fun i => (finrank K (ker (d i)) : ℤ))
      (fun i => (finrank K (range (d i)) : ℤ))
      (by
        intro i
        have hi := finrank_range_add_finrank_ker (d i)
        omega) n
    have hz : finrank K (range (d n)) = 0 := by
      rw [hd, range_zero, finrank_bot]
    rw [H, hz]
    simp
  · intro n circles M q
    unfold khovanovGradDim kauffmanBracket
    simp only [sum_range, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.sum_ite_eq, Finset.mem_range, if_pos (height n s), mul_assoc]
  · intro n circles M q
    unfold kauffmanBracket
    rw [pow_succ' (2 : ℕ) n, pairs]
    simp only [sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have he : popcount (n + 1) (2 * s) = popcount n s := by
      rw [popcount, show 2 * s % 2 = 0 by omega, show 2 * s / 2 = s by omega, zero_add]
    have ho : popcount (n + 1) (2 * s + 1) = popcount n s + 1 := by
      rw [popcount, show (2 * s + 1) % 2 = 1 by omega,
        show (2 * s + 1) / 2 = s by omega, add_comm]
    rw [he, ho, Nat.add_right_comm (popcount n s) 1, pow_succ (-1 : ℤ), pow_succ q]
    ring
