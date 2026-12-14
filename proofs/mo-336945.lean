import OMAStatements.S_mo_336945
import Mathlib

open OMA.S_mo_336945
noncomputable section
namespace QuadProof

variable (K : DiffField)

local instance fld : Field K.F := by
  classical
  letI : Add K.F := ⟨K.add⟩
  letI : Mul K.F := ⟨K.mul⟩
  letI : Neg K.F := ⟨K.neg⟩
  letI : Zero K.F := ⟨K.zero⟩
  letI : One K.F := ⟨K.one⟩
  letI : Inv K.F := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  exact Field.ofMinimalAxioms K.F K.add_assoc K.zero_add
    (fun x => (K.add_comm _ _).trans (K.add_neg x))
    K.mul_assoc K.mul_comm K.one_mul
    (fun x h => by
      change K.mul x (if x = K.zero then K.zero else K.inv x) = K.one
      change x ≠ K.zero at h
      rw [if_neg h, K.mul_inv x h])
    (if_pos rfl) K.mul_add ⟨_, _, K.one_ne_zero⟩

lemma az (x y : K.F) : K.add x y = x + y := rfl
lemma mz (x y : K.F) : K.mul x y = x * y := rfl
lemma nz (x : K.F) : K.neg x = -x := rfl
lemma oz : K.one = 1 := rfl
lemma zz : K.zero = 0 := rfl
lemma tz : twoF K = 2 := by simp [twoF, az, oz, one_add_one_eq_two]
lemma fz : fourF K = 2 * 2 := by rw [fourF, mz, tz]
lemma ht : (2 : K.F) ≠ 0 := by rw [← tz]; exact K.two_ne_zero
local instance nt : NeZero (2 : K.F) := ⟨ht K⟩
lemma iz {x : K.F} (h : x ≠ 0) : K.inv x = x⁻¹ :=
  eq_inv_of_mul_eq_one_right (K.mul_inv x h)
lemma da (x y : K.F) : K.D (x + y) = K.D x + K.D y := K.D_add x y
lemma dm (x y : K.F) : K.D (x * y) = K.D x * y + x * K.D y := K.D_mul x y
lemma dz : K.D 0 = 0 := by simpa using (da K 0 0).symm
lemma do' : K.D 1 = 0 := by simpa using (dm K 1 1).symm
lemma dn (x : K.F) : K.D (-x) = -K.D x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← da, neg_add_cancel, dz]
lemma dt : K.D 2 = 0 := by rw [← one_add_one_eq_two, da, do', add_zero]
lemma di (x : K.F) (h : x ≠ 0) : K.D x⁻¹ = -(K.D x) / x ^ 2 := by
  have e := dm K x x⁻¹
  rw [mul_inv_cancel₀ h, do'] at e
  apply mul_left_cancel₀ h
  calc
    _ = -(K.D x * x⁻¹) := eq_neg_of_add_eq_zero_right e.symm
    _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
lemma normal (a b r : K.F) (h : r ≠ 0) :
    IsODE2Sol K a b r ↔ IsRiccatiSol K (normalFormR K a b)
      (K.add (divF K (K.D r) r) (divF K a (twoF K))) := by
  have t := ht K
  simp only [IsODE2Sol, IsRiccatiSol, normalFormR, divF, subF, az, mz, nz, zz,
    fz, tz, iz K h, iz K t, iz K (mul_ne_zero t t), da, dm, di K _ h, di K _ t, dt]
  have e : ∀ u v : K.F, u = v ↔ (u - v) * r = 0 := by
    intro u v
    simp [mul_eq_zero, h, sub_eq_zero]
  conv_rhs => rw [e]
  apply iff_of_eq
  congr 1
  field_simp
  ring

lemma product (R z w : K.F) (h : IsODE2Sol K K.zero (K.neg R) z)
    (j : IsODE2Sol K K.zero (K.neg R) w) : IsSym2Sol K R (K.mul z w) := by
  simp only [IsODE2Sol, az, mz, nz, zz, zero_mul, add_zero, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero] at h j
  simp only [IsSym2Sol, subF, az, mz, nz, zz, fz, tz, dm, da, h, j]
  ring

lemma constancy (R P : K.F) (h : IsSym2Sol K R P) :
    K.D (wronskianSq K R P) = K.zero := by
  simp only [IsSym2Sol, wronskianSq, subF, az, mz, nz, zz, fz, tz, da, dm, dn, dt] at *
  linear_combination -2 * P * h

set_option maxHeartbeats 1000000 in
lemma root (R P W : K.F) (p : P ≠ 0) (w : W * W = wronskianSq K R P)
    (d : K.D W = 0) :
    IsRiccatiSol K R (divF K (K.add (K.D P) W) (K.mul (twoF K) P)) := by
  have t := ht K
  simp only [wronskianSq, IsRiccatiSol, subF, divF, az, mz, nz, fz, tz,
    iz K (mul_ne_zero t p), dm, da, di K _ (mul_ne_zero t p), dt, d] at *
  field_simp
  linear_combination w

variable (g : K.F) (hg : g ≠ 0) (ns : ∀ s : K.F, s * s ≠ g)

include ns in
lemma norm_ne (p q : K.F) (h : (p,q) ≠ ((0,0) : K.F × K.F)) :
    p*p - g*(q*q) ≠ 0 := by
  intro e
  by_cases z : q = 0
  · simp [z] at e
    exact h (by simp [e,z])
  apply ns (p/q)
  field_simp
  linear_combination e

set_option maxHeartbeats 2000000 in
def extField : DiffField where
  F := K.F × K.F
  zero := (0,0)
  one := (1,0)
  add := qAdd K
  neg := qNeg K
  mul := qMul K g
  inv := fun u => (u.1 / (u.1*u.1 - g*(u.2*u.2)), -u.2 / (u.1*u.1 - g*(u.2*u.2)))
  D := qDeriv K g
  add_assoc := by intros; ext <;> simp [qAdd, az, add_assoc]
  add_comm := by intros; ext <;> simp [qAdd, az, add_comm]
  zero_add := by intros; simp [qAdd, az]
  add_neg := by intros; simp [qAdd, qNeg, az, nz]
  mul_assoc := by intros; ext <;> simp only [qMul, az, mz] <;> ring
  mul_comm := by intros; ext <;> simp only [qMul, az, mz] <;> ring
  one_mul := by intros; simp [qMul, az, mz]
  mul_add := by intros; ext <;> simp only [qMul, qAdd, az, mz] <;> ring
  mul_inv := by
    rintro ⟨p,q⟩ h
    have e := norm_ne K g ns p q h
    ext <;> simp only [qMul, az, mz]
    · convert div_self e using 1
      ring
    · ring
  one_ne_zero := by simp
  two_ne_zero := by simp [qAdd, az, one_add_one_eq_two, ht]
  D_add := by intros; ext <;> simp only [qDeriv, qAdd, az, mz, da]; ring
  D_mul := by
    intro u v
    have t := ht K
    ext <;> simp only [qDeriv, qMul, qAdd, divF, tz, az, mz, da, dm,
      iz K (mul_ne_zero t hg)] <;> field_simp <;> ring

include hg in
set_option maxHeartbeats 1500000 in
lemma uniqueD (d : K.F × K.F → K.F × K.F)
    (a : ∀ u v, d (qAdd K u v) = qAdd K (d u) (d v))
    (m : ∀ u v, d (qMul K g u v) = qAdd K (qMul K g (d u) v) (qMul K g u (d v)))
    (c : ∀ x, d (x, K.zero) = (K.D x, K.zero)) (u : K.F × K.F) :
    d u = qDeriv K g u := by
  let y : K.F × K.F := (0,1)
  have yy : qMul K g y y = (g, K.zero) := by simp [qMul, y, az, mz, zz]
  have e := m y y
  rw [yy, c] at e
  have t := ht K
  have dy : d y = (0, K.D g / (2*g)) := by
    generalize d y = v at e ⊢
    simp [qMul, qAdd, y, az, mz, zz] at e
    ext
    · apply mul_left_cancel₀ t
      rw [mul_zero, two_mul]
      exact e.2.symm
    · apply (eq_div_iff (mul_ne_zero t hg)).2
      linear_combination -e.1
  obtain ⟨p,q⟩ := u
  have r : (p,q) = qAdd K (p,K.zero) (qMul K g (q,K.zero) y) := by
    simp [qAdd, qMul, y, az, mz, zz]
  conv_lhs => rw [r, a, m, c, c, dy]
  simp [qDeriv, qMul, qAdd, y, divF, tz, az, mz, zz, iz K (mul_ne_zero t hg),
    div_eq_mul_inv]
  ring

open Polynomial
abbrev A := RatFunc ℚ
abbrev i := algebraMap ℚ[X] A

def diff (x : A) : A :=
  (i (derivative x.num) - x * i (derivative x.denom)) / i x.denom

lemma rep (x : A) : i x.num = x * i x.denom :=
  (div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)).mp x.num_div_denom

lemma rule (x : A) (p q : ℚ[X]) (h : i p = x * i q) :
    diff x * i q = i (derivative p) - x * i (derivative q) := by
  have n := rep x
  have e : x.num * q = p * x.denom := by
    apply RatFunc.algebraMap_injective ℚ
    change i _ = i _
    rw [map_mul, map_mul, n, h]
    ring
  have j := congrArg (fun v => i (derivative v)) e
  simp only [derivative_mul, map_add, map_mul, n, h] at j
  unfold diff
  rw [div_mul_eq_mul_div, div_eq_iff (RatFunc.algebraMap_ne_zero x.denom_ne_zero)]
  linear_combination j

lemma dr (x : A) :
    i (derivative x.num) = diff x * i x.denom + x * i (derivative x.denom) :=
  (eq_sub_iff_add_eq.mp (rule x _ _ (rep x))).symm

set_option maxHeartbeats 1000000 in
lemma dadd (x y : A) : diff (x+y) = diff x + diff y := by
  have e := rule (x+y) (x.num*y.denom + y.num*x.denom) (x.denom*y.denom) (by
    simp only [map_add, map_mul, rep x, rep y]
    ring)
  simp only [derivative_mul, map_add, map_mul, dr x, dr y, rep x, rep y] at e
  apply mul_right_cancel₀ (mul_ne_zero (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
    (RatFunc.algebraMap_ne_zero y.denom_ne_zero))
  linear_combination e

set_option maxHeartbeats 1000000 in
lemma dmul (x y : A) : diff (x*y) = diff x * y + x * diff y := by
  have e := rule (x*y) (x.num*y.num) (x.denom*y.denom) (by
    simp only [map_mul, rep x, rep y]
    ring)
  simp only [derivative_mul, map_add, map_mul, dr x, dr y, rep x, rep y] at e
  apply mul_right_cancel₀ (mul_ne_zero (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
    (RatFunc.algebraMap_ne_zero y.denom_ne_zero))
  linear_combination e

def base : DiffField where
  F := A
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := (·⁻¹)
  D := diff
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_add := mul_add
  mul_inv := fun _ h => mul_inv_cancel₀ h
  one_ne_zero := one_ne_zero
  two_ne_zero := by norm_num
  D_add := dadd
  D_mul := dmul

lemma dx : diff RatFunc.X = 1 := by
  have e := rule RatFunc.X X 1 (by rw [map_one, mul_one]; rfl)
  simpa using e

lemma nonsq (s : A) : s*s ≠ RatFunc.X := by
  intro h
  have hs : s ≠ 0 := by
    intro z
    subst s
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  have e := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul hs hs, RatFunc.intDegree_X] at e
  omega

set_option maxHeartbeats 6000000 in
lemma exampleField (x : K.F) (hx : x ≠ 0) (dx' : K.D x = 1)
    (n : ∀ s : K.F, s*s ≠ x) :
    ∃ (L : DiffField) (hF : L.F = (K.F × K.F)),
        let cast := fun u : K.F × K.F => hF ▸ u
        (∀ u v, cast (qMul K x u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K x u) = L.D (cast u)) ∧
        let invX := K.inv x
        let x2 := K.mul x x
        let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul (twoF K) x2)))
        let w1 : K.F × K.F := (K.zero, invX)
        let sixteen := K.mul (fourF K) (fourF K)
        let three := K.add (twoF K) K.one
        let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
        let P2 : K.F × K.F := (K.zero, K.one)
        let wp : K.F × K.F := (divF K K.one (K.mul (fourF K) x), invX)
        let wm : K.F × K.F := (divF K K.one (K.mul (fourF K) x), K.neg invX)
        R1.2 ≠ K.zero ∧
        w1.2 ≠ K.zero ∧
        IsRiccatiSol L (cast R1) (cast w1) ∧
        P2.2 ≠ K.zero ∧
        IsSym2Sol L (cast R2) (cast P2) ∧
        wronskianSq L (cast R2) (cast P2) = cast (fourF K, K.zero) ∧
        cast (fourF K, K.zero) ≠ L.zero ∧
        wp ≠ wm ∧
        IsRiccatiSol L (cast R2) (cast wp) ∧
        IsRiccatiSol L (cast R2) (cast wm) := by
  refine ⟨extField K x hx n, rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  have t := ht K
  have f := mul_ne_zero t t
  have xx := mul_ne_zero hx hx
  have ne : x⁻¹ ≠ -x⁻¹ := by
    intro e
    apply mul_ne_zero t (inv_ne_zero hx)
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact e
  have ii (u : K.F) (h : u ≠ 0) : K.D u⁻¹ = -K.D u * (u⁻¹ * u⁻¹) := by
    rw [di K u h, div_eq_mul_inv, sq, mul_inv_rev]
  dsimp only
  simp only [IsRiccatiSol, IsSym2Sol, wronskianSq, subF, divF, fourF, twoF,
    extField, qDeriv, qAdd, qNeg, qMul, Prod.mk.injEq]
  simp only [az, mz, nz, oz, zz,
    one_add_one_eq_two, iz K hx, iz K (mul_ne_zero t xx), iz K (mul_ne_zero f hx),
    iz K (mul_ne_zero t hx), iz K (mul_ne_zero (mul_ne_zero f f) xx),
    mul_inv_rev, da, dm, dn, dt, dz, do', ii x hx, ii 2 t, dx']
  simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one, neg_zero,
    Ne, Prod.mk.injEq, true_and, and_true]
  repeat' apply And.intro
  all_goals try exact ne
  all_goals try exact one_ne_zero
  all_goals try exact f
  all_goals try exact inv_ne_zero hx
  all_goals try exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hx)
    (inv_ne_zero hx)) (inv_ne_zero t))
  all_goals try field_simp
  all_goals ring

lemma negSq (w : K.F) : K.mul (K.neg w) (K.neg w) = K.mul w w := neg_mul_neg w w

lemma negD (w : K.F) (h : K.D w = K.zero) : K.D (K.neg w) = K.zero := by
  rw [nz, dn, h, zz, neg_zero]

end QuadProof
open QuadProof

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_336945.main := by
  refine ⟨normal, ?_, ?_, ?_⟩
  · intro L R
    refine ⟨product L R, ?_⟩
    intro P h
    refine ⟨constancy L R P h, ?_⟩
    intro W p w d
    exact ⟨root L R P W p w d,
      root L R P (L.neg W) p ((negSq L W).trans w) (negD L W d)⟩
  · intro K g h n
    refine ⟨extField K g h n, rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ => rfl, ?_⟩, uniqueD K g h⟩
    intro a b r
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  · exact ⟨base, (RatFunc.X : A), RatFunc.X_ne_zero, dx, nonsq,
      exampleField base RatFunc.X RatFunc.X_ne_zero dx nonsq⟩
