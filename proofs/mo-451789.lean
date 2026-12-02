import OMAStatements.S_mo_451789
import Mathlib

open OMA.S_mo_451789
namespace OMAH
variable {R : Type} [Ring R]
abbrev L (x : R) : Module.End ℤ R := LinearMap.mulLeft ℤ x
abbrev Rr (x : R) : Module.End ℤ R := LinearMap.mulRight ℤ x
lemma comm (x : R) : Commute (L x) (Rr x) := LinearMap.commute_mulLeft_right x x
lemma ad_eq (x : R) : ad x = ⇑(L x - Rr x) := by
  funext y; simp [ad]
lemma iter (x : R) (m : ℕ) : (ad x)^[m] = ⇑((L x - Rr x) ^ m) := by
  rw [ad_eq, Module.End.coe_pow]
lemma charEnd (p : ℕ) [CharP R p] : CharP (Module.End ℤ R) p :=
  charP_of_injective_ringHom (f := (Algebra.lmul ℤ R).toRingHom)
    (fun a b h => by simpa using congrArg (fun f => f 1) h) p
lemma part1 (x y : R) (m : ℕ) : (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  rw [iter, sub_eq_neg_add, ((comm x).neg_right.symm).add_pow]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow, LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  simp [Module.End.mul_apply, mul_assoc]
  rw [← mul_assoc (x ^ (m - i)), ← (Nat.cast_commute (m.choose i) (x ^ (m - i))).eq, mul_assoc]
  rcases Nat.even_or_odd i with he | ho
  · simp [he.neg_one_pow]
  · simp [ho.neg_one_pow]
lemma part2 (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) : (ad x)^[p] y = ad (x ^ p) y := by
  have := charEnd (R := R) p
  rw [iter, sub_pow_char_of_commute p (comm x), LinearMap.pow_mulLeft, LinearMap.pow_mulRight, ad_eq]
lemma part3 (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) (k : ℕ) :
    (ad x)^[p ^ k] y = ad (x ^ (p ^ k)) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Function.iterate_mul]
    have : (ad x)^[p ^ k] = ad (x ^ (p ^ k)) := funext ih
    rw [this, part2, ← pow_mul]

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_451789.main :=
  ⟨fun R _ x y m => OMAH.part1 x y m, fun R _ p _ _ x y => OMAH.part2 p x y,
   fun R _ p _ _ x y k => OMAH.part3 p x y k⟩
