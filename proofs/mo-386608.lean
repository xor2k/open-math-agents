import OMAStatements.S_mo_386608
import Mathlib

open OMA.S_mo_386608

namespace CyclicProof

abbrev D (L : Type) := L × L × L

section Basic
variable {L : Type} [NonUnitalCommRing L] {s : L → L} {p : L}
  (ha : ∀ a b, s (a + b) = s a + s b)
  (hm : ∀ a b, s (a * b) = s a * s b)
  (hs : ∀ a, s (s (s a)) = a) (hp : s p = p)

include ha in
lemma sZero : s 0 = 0 := by
  have h := ha 0 0
  simpa using h

include ha in
lemma sNeg (a : L) : s (-a) = -s a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ha, neg_add_cancel, sZero ha]

abbrev M := @cycMul L (· + ·) (· * ·)
abbrev T := @cycTrd L (· + ·)
abbrev N := @cycNrd L (· + ·) Neg.neg (· * ·)
abbrev J := @cycAdj L (· + ·) Neg.neg (· * ·)
abbrev B := @cycBracket L (· + ·) Neg.neg (· * ·)
abbrev K := @killingForm L (· + ·) (· * ·)
abbrev W := @altTrilinear L (· + ·) Neg.neg (· * ·)
abbrev C := @cycScale L (· * ·)

include ha hm hs hp in
set_option maxHeartbeats 1500000 in
lemma assocD (x y z : D L) : M s p (M s p x y) z = M s p x (M s p y z) := by
  simp only [M, cycMul, ha, hm, hs, hp, mul_add, add_mul]
  apply Prod.ext
  · dsimp
    ac_rfl
  · apply Prod.ext <;> dsimp <;> ac_rfl

include ha hm hs hp in
lemma cyclic (x y : D L) : T s (M s p x y) = T s (M s p y x) := by
  simp only [T, M, cycTrd, cycMul, ha, hm, hs, hp]
  ac_rfl

include ha hs in
lemma trFix (x : D L) : s (T s x) = T s x := by
  simp only [T, cycTrd, ha, hs]
  ac_rfl

end Basic

abbrev makeNU {L : Type} [Add L] [Zero L] [Neg L] [Mul L]
    (a : ∀ a b c : L, a + b + c = a + (b + c)) (d : ∀ a b : L, a + b = b + a)
    (b : ∀ a : L, 0 + a = a) (c : ∀ a : L, -a + a = 0)
    (e : ∀ a b c : L, a * b * c = a * (b * c)) (f : ∀ a b : L, a * b = b * a)
    (g : ∀ a b c : L, a * (b + c) = a * b + a * c) : NonUnitalCommRing L :=
  letI := AddGroup.ofLeftAxioms a b c
  have h (x : L) : x * 0 = 0 := by simpa using g x 0 0
  { add_comm := d
    mul_assoc := e
    mul_comm := f
    left_distrib := g
    right_distrib := fun x y z => by rw [f, g, f z x, f z y]
    mul_zero := h
    zero_mul := fun x => (f 0 x).trans (h x) }

section Unital
variable {L : Type} [CommRing L] {s : L → L} {p : L}
  (ha : ∀ a b, s (a + b) = s a + s b)
  (hm : ∀ a b, s (a * b) = s a * s b)
  (hs : ∀ a, s (s (s a)) = a) (hp : s p = p)

abbrev A (s : L → L) (p : L) (x : D L) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of (cycMat (· * ·) s p x)

lemma det3 (U : Matrix (Fin 3) (Fin 3) L) :
    matDet3 (· + ·) Neg.neg (· * ·) U = U.det := by
  rw [Matrix.det_fin_three]
  change U 0 0 * (U 1 1 * U 2 2) + U 0 1 * (U 1 2 * U 2 0) +
    U 0 2 * (U 1 0 * U 2 1) + -(U 0 0 * (U 1 2 * U 2 1) +
    U 0 1 * (U 1 0 * U 2 2) + U 0 2 * (U 1 1 * U 2 0)) = _
  ring

lemma detN (x : D L) :
    N s p x = matDet3 (· + ·) Neg.neg (· * ·) (A s p x) := by
  simp only [N, cycNrd, fieldNorm, matDet3, A, Matrix.of_apply, cycMat]
  ring

lemma matProd (U V : Matrix (Fin 3) (Fin 3) L) (i j : Fin 3) :
    (U * V) i j = matMul3 (· + ·) (· * ·) U V i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  rfl

include ha hm hs hp
set_option maxHeartbeats 800000 in
lemma rep (x y : D L) : A s p (M s p x y) = A s p x * A s p y := by
  ext i j
  rw [matProd]
  fin_cases i <;> fin_cases j <;>
    simp [A, M, matMul3, cycMul, cycMat, ha, hm, hs, hp] <;> ring

lemma normMul (x y : D L) : N s p (M s p x y) = N s p x * N s p y := by
  simp only [detN, det3, rep ha hm hs hp, Matrix.det_mul]

lemma normFix (x : D L) : s (N s p x) = N s p x := by
  simp only [N, cycNrd, fieldNorm, ha, hm, hs, hp, sNeg ha]
  ring

set_option maxHeartbeats 800000 in
lemma adj (x : D L) :
    M s p x (J s p x) = cycEmbed 0 (N s p x) ∧
    M s p (J s p x) x = cycEmbed 0 (N s p x) := by
  simp only [M, J, N, cycMul, cycAdj, cycNrd, fieldNorm, cycEmbed,
    ha, hm, hs, hp, sNeg ha, Prod.mk.injEq]
  constructor <;> refine ⟨?_, ?_, ?_⟩ <;> ring
end Unital

lemma units {L : Type} [CommRing L] {s : L → L} {p : L}
    (ha : ∀ a b, s (a + b) = s a + s b) (h1 : s 1 = 1) :
    (∀ x, M s p (cycOne 0 1) x = x ∧ M s p x (cycOne 0 1) = x) ∧
    M s p (M s p (cycGen 0 1) (cycGen 0 1)) (cycGen 0 1) = cycEmbed 0 p ∧
    ∀ l, M s p (cycGen 0 1) (cycEmbed 0 l) = M s p (cycEmbed 0 (s l)) (cycGen 0 1) := by
  simp [M, cycMul, cycOne, cycGen, cycEmbed, sZero ha, h1]

section Lie
variable {L : Type} [NonUnitalCommRing L] {s : L → L} {p : L}
  (ha : ∀ a b, s (a + b) = s a + s b)
  (hm : ∀ a b, s (a * b) = s a * s b)
  (hs : ∀ a, s (s (s a)) = a) (hp : s p = p)

lemma br (x y : D L) : B s p x y = M s p x y - M s p y x := by
  rw [sub_eq_add_neg]
  rfl

lemma subM (x y z : D L) : M s p (x - y) z = M s p x z - M s p y z := by
  simp only [M, cycMul, Prod.fst_sub, Prod.snd_sub, sub_mul, mul_sub]
  apply Prod.ext
  · dsimp
    abel
  · apply Prod.ext <;> dsimp <;> abel

include ha in
lemma subT (x y : D L) : T s (x - y) = T s x - T s y := by
  simp only [T, cycTrd, Prod.fst_sub]
  simp only [sub_eq_add_neg, ha, sNeg ha]
  abel

include ha in
lemma mSub (x y z : D L) : M s p x (y - z) = M s p x y - M s p x z := by
  have h (a b : L) : s (a - b) = s a - s b := by
    rw [sub_eq_add_neg, ha, sNeg ha, sub_eq_add_neg]
  simp only [M, cycMul, Prod.fst_sub, Prod.snd_sub, h, mul_sub]
  apply Prod.ext
  · dsimp
    abel
  · apply Prod.ext <;> dsimp <;> abel

include hm in
lemma mScale (c : L) (x y : D L) (hc : s c = c) : M s p x (C c y) = C c (M s p x y) := by
  simp only [M, C, cycMul, cycScale, hm, hc, mul_add, Prod.mk.injEq]
  exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

lemma skew (x y : D L) : B s p x y = - B s p y x := by rw [br, br, neg_sub]

include ha hm hs hp
lemma jac (x y z : D L) :
    B s p x (B s p y z) + B s p y (B s p z x) + B s p z (B s p x y) = 0 := by
  simp only [br, subM, mSub ha, assocD ha hm hs hp]
  abel

lemma kSym (x y : D L) : K s p x y = K s p y x := by
  change scaleSix (· + ·) (T s (M s p x y)) = scaleSix (· + ·) (T s (M s p y x))
  rw [cyclic ha hm hs hp]

lemma kInv (x y z : D L) : K s p (B s p x y) z = K s p x (B s p y z) := by
  change scaleSix (· + ·) (T s (M s p (B s p x y) z)) =
    scaleSix (· + ·) (T s (M s p x (B s p y z)))
  rw [br, br, subM, mSub ha, subT ha, subT ha, assocD ha hm hs hp,
    assocD ha hm hs hp y, cyclic ha hm hs hp y, assocD ha hm hs hp]

lemma rotateW (x y z : D L) : W s p x y z = W s p y z x :=
  (kInv ha hm hs hp x y z).trans (kSym ha hm hs hp _ _)

omit hm hp in
lemma kFix (x y : D L) : s (K s p x y) = K s p x y := by
  change s (scaleSix (· + ·) (T s (M s p x y))) = scaleSix (· + ·) (T s (M s p x y))
  simp only [scaleSix, ha, trFix ha hs]

omit hm hs hp in
lemma skewW (x y z : D L) : W s p y x z = - W s p x y z := by
  change scaleSix (· + ·) (T s (M s p (B s p y x) z)) =
    -scaleSix (· + ·) (T s (M s p (B s p x y) z))
  rw [br, br, subM, subM, subT ha, subT ha]
  simp only [scaleSix, neg_add, neg_sub]

omit hm hs hp in
lemma diagW (x y : D L) : W s p x x y = 0 := by
  change scaleSix (· + ·) (T s (M s p (B s p x x) y)) = 0
  rw [br, subM, subT ha, sub_self]
  simp [scaleSix]

omit ha hs hp in
lemma scaleW (c : L) (x y z : D L) (hc : s c = c) :
    W s p x y (C c z) = c * W s p x y z := by
  change scaleSix (· + ·) (T s (M s p (B s p x y) (C c z))) =
    c * scaleSix (· + ·) (T s (M s p (B s p x y) z))
  rw [mScale hm c _ _ hc]
  simp only [scaleSix, T, C, cycScale, cycTrd, hm, hc, mul_add]

end Lie

section Val
variable {L : Type} [CommRing L] {v : L → ℤ}
  (vn : ∀ a, a ≠ 0 → v (-a) = v a)
  (va : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → min (v a) (v b) ≤ v (a+b))

def High (v : L → ℤ) (t : ℤ) (x : L) := x = 0 ∨ t < v x

include va in
lemma plusH {t : ℤ} {x y : L} (hx : High v t x) (hy : High v t y) : High v t (x+y) := by
  by_cases a : x = 0
  · simpa [a] using hy
  by_cases b : y = 0
  · simpa [b] using hx
  refine or_iff_not_imp_left.mpr fun h => ?_
  exact lt_of_lt_of_le (lt_min (hx.resolve_left a) (hy.resolve_left b)) (va x y a b h)

include vn va in
lemma isolate {x y z u : L} (hx : x ≠ 0) (hy : High v (v x) y) (hz : High v (v x) z)
    (hu : High v (v x) u) (h : x+y+z = u) : False := by
  have negH {a : L} (ha : High v (v x) a) : High v (v x) (-a) := by
    by_cases h0 : a = 0
    · exact Or.inl (by simp [h0])
    exact Or.inr ((vn a h0).symm ▸ ha.resolve_left h0)
  have he : u + -(y+z) = x := by rw [← h]; abel
  have hh := plusH va hu (negH (plusH va hy hz))
  rw [he] at hh
  exact lt_irrefl _ (hh.resolve_left hx)

lemma pick {x y z : L} (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hxy : x ≠ 0 → y ≠ 0 → v x ≠ v y) (hxz : x ≠ 0 → z ≠ 0 → v x ≠ v z)
    (hyz : y ≠ 0 → z ≠ 0 → v y ≠ v z) :
    (x ≠ 0 ∧ High v (v x) y ∧ High v (v x) z) ∨
    (y ≠ 0 ∧ High v (v y) x ∧ High v (v y) z) ∨
    (z ≠ 0 ∧ High v (v z) x ∧ High v (v z) y) := by
  unfold High
  grind

include vn va in
lemma balance {x y z u : L} (h : x+y+z = u)
    (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h1 : x ≠ 0 → v x % 3 = 0) (h2 : y ≠ 0 → v y % 3 = 1)
    (h3 : z ≠ 0 → v z % 3 = 2)
    (hu : u ≠ 0 → x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ v x + v y + v z ≤ 3 * v u) :
    False := by
  rcases pick (v := v) hx (by intro a b; specialize h1 a; specialize h2 b; omega)
      (by intro a b; specialize h1 a; specialize h3 b; omega)
      (by intro a b; specialize h2 a; specialize h3 b; omega) with
    ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · apply isolate (u := u) vn va a b c _ h
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨_,i,j,k⟩ := hu hn
    have := b.resolve_left i
    have := c.resolve_left j
    omega
  · apply isolate (u := u) vn va a b c _ (by rw [add_comm y x]; exact h)
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨i,_,j,k⟩ := hu hn
    have := b.resolve_left i
    have := c.resolve_left j
    omega
  · apply isolate (u := u) vn va a b c _ (by rw [add_assoc, add_comm z]; exact h)
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨i,j,_,k⟩ := hu hn
    have := b.resolve_left i
    have := c.resolve_left j
    omega
end Val

section Division
variable {L : Type} [CommRing L] {s inv : L → L} {p : L} {v : L → ℤ}
  (hi : ∀ a, a ≠ 0 → a * inv a = 1)
  (ha : ∀ a b, s (a + b) = s a + s b)
  (hm : ∀ a b, s (a * b) = s a * s b)
  (hs : ∀ a, s (s (s a)) = a) (hp : s p = p)
  (vm : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
  (vn : ∀ a, a ≠ 0 → v (-a) = v a)
  (va : ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → min (v a) (v b) ≤ v (a+b))
  (vs : ∀ a, a ≠ 0 → v (s a) = v a)
  (pn : p ≠ 0) (vp : v p % 3 = 1)

include hi ha hs vm vn va vs pn vp in
set_option maxHeartbeats 1000000 in
lemma nonzero (x : D L) (hx : x ≠ cycZero 0) : N s p x ≠ 0 := by
  have nz {a b : L} (i : a ≠ 0) (j : b ≠ 0) : a*b ≠ 0 := by
    intro h
    apply i
    calc
      a = a * (b * inv b) := by rw [hi b j, mul_one]
      _ = 0 := by rw [← mul_assoc, h, zero_mul]
  have sn {a : L} (i : a ≠ 0) : s a ≠ 0 := by
    intro h
    apply i
    rw [← hs a, h, sZero ha, sZero ha]
  let F := fieldNorm (· * ·) s
  have fn {a : L} (i : a ≠ 0) : F a ≠ 0 := nz i (nz (sn i) (sn (sn i)))
  have fv {a : L} (i : a ≠ 0) : v (F a) = 3*v a := by
    unfold F fieldNorm
    rw [vm _ _ i (nz (sn i) (sn (sn i))), vm _ _ (sn i) (sn (sn i)),
      vs _ (sn i), vs _ i]
    omega
  have fz : F 0 = 0 := zero_mul _
  rcases x with ⟨a,b,c⟩
  let r := a * (s b * s (s c)) + s a * (s (s b) * c) + s (s a) * (b * s c)
  intro h
  change F a + p * F b + p * p * F c + -(p*r) = 0 at h
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  apply balance vn va h
  · by_cases i : a = 0
    · by_cases j : b = 0
      · have k : c ≠ 0 := fun k => hx (by rw [i,j,k]; rfl)
        exact Or.inr (Or.inr (nz (nz pn pn) (fn k)))
      · exact Or.inr (Or.inl (nz pn (fn j)))
    · exact Or.inl (fn i)
  · intro hn
    have i : a ≠ 0 := fun he => hn (by rw [he, fz])
    rw [fv i]
    omega
  · intro hn
    have j : b ≠ 0 := by
      intro he
      exact hn (by rw [he, fz, mul_zero])
    rw [vm _ _ pn (fn j), fv j]
    omega
  · intro hn
    have k : c ≠ 0 := by
      intro he
      exact hn (by rw [he, fz, mul_zero])
    rw [vm _ _ (nz pn pn) (fn k), vm _ _ pn pn, fv k]
    omega
  · intro hn
    have hr : r ≠ 0 := fun he => hn (by rw [he, mul_zero])
    have i : a ≠ 0 := by
      intro he
      exact hr (by simp [r, he, sZero ha])
    have j : b ≠ 0 := by
      intro he
      exact hr (by simp [r, he, sZero ha])
    have k : c ≠ 0 := by
      intro he
      exact hr (by simp [r, he, sZero ha])
    refine ⟨fn i, nz pn (fn j), nz (nz pn pn) (fn k), ?_⟩
    have hh : High v (v a + v b + v c - 1) r := by
      unfold r
      refine plusH va (plusH va (Or.inr ?_) (Or.inr ?_)) (Or.inr ?_)
      · rw [vm _ _ i (nz (sn j) (sn (sn k))), vm _ _ (sn j) (sn (sn k)),
          vs _ (sn k), vs _ k, vs _ j]
        omega
      · rw [vm _ _ (sn i) (nz (sn (sn j)) k), vm _ _ (sn (sn j)) k,
          vs _ (sn j), vs _ j, vs _ i]
        omega
      · rw [vm _ _ (sn (sn i)) (nz j (sn k)), vm _ _ j (sn k),
          vs _ (sn i), vs _ i, vs _ k]
        omega
    have := hh.resolve_left hr
    rw [vm _ _ pn (fn j), vm _ _ (nz pn pn) (fn k), vm _ _ pn pn,
      vm _ _ pn hr, fv i, fv j, fv k]
    omega

lemma scaleM (c : L) (x y : D L) : M s p (C c x) y = C c (M s p x y) := by
  simp only [M, C, cycMul, cycScale, mul_add, Prod.mk.injEq]
  exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

include hi ha hm hs hp in
lemma inverse (x : D L) (h : N s p x ≠ 0) :
    M s p x (C (inv (N s p x)) (J s p x)) = cycOne 0 1 ∧
    M s p (C (inv (N s p x)) (J s p x)) x = cycOne 0 1 := by
  have h1 : s 1 = 1 := by
    have hh := hm 1 (s (s 1))
    rw [one_mul, hs, mul_one] at hh
    exact hh.symm
  have hn := hi _ h
  have hf : s (inv (N s p x)) = inv (N s p x) := by
    have he := congrArg s hn
    rw [hm, normFix ha hm hs hp, h1] at he
    calc
      _ = s (inv (N s p x)) * (N s p x * inv (N s p x)) := by rw [hn, mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm _ (N s p x), he, one_mul]
  have he : C (inv (N s p x)) (cycEmbed 0 (N s p x)) = cycOne 0 1 := by
    simp only [C, cycScale, cycEmbed, cycOne, zero_mul, mul_comm (inv (N s p x)), hn]
  obtain ⟨hl,hr⟩ := adj ha hm hs hp x
  rw [mScale hm _ _ _ hf, scaleM, hl, hr, he]
  exact ⟨rfl,rfl⟩
end Division

abbrev O := ℤ × ℤ × ℤ
abbrev z7 : O := (0,0,0)
abbrev p7 : O := (2,0,0)
abbrev n7 (a b c : O) := cycNrd addO7 negO7 mulO7 sigmaO7 p7 (a,b,c)
abbrev f7 (a : O) := (fieldNorm mulO7 sigmaO7 a).1

lemma double7 (x : O) : mulO7 p7 x = (2*x.1, 2*x.2.1, 2*x.2.2) := by
  simp [mulO7]

lemma halves (x : ℤ) : ∃ a : ℤ, x = 2*a ∨ x = 2*a+1 := by
  exact ⟨x / 2, by omega⟩

set_option maxHeartbeats 1500000 in
lemma even7 (x : O) (h : 2 ∣ f7 x) : ∃ a, x = mulO7 p7 a := by
  rcases x with ⟨i,j,k⟩
  simp only [f7, fieldNorm, mulO7, sigmaO7] at h
  ring_nf at h
  obtain ⟨a, ha⟩ := halves i
  obtain ⟨b, hb⟩ := halves j
  obtain ⟨c, hc⟩ := halves k
  refine ⟨(a,b,c), ?_⟩
  rw [double7]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · rfl
  all_goals ring_nf at h
  all_goals omega

lemma first7 (a b c : O) (h : n7 a b c = z7) : ∃ u, a = mulO7 p7 u := by
  apply even7
  have t := congrArg Prod.fst h
  have four (x : O) : mulO7 (mulO7 p7 p7) x = (4*x.1,4*x.2.1,4*x.2.2) := by
    simp [mulO7]
  simp only [n7, cycNrd, addO7, negO7, four] at t
  simp only [double7] at t
  unfold f7
  omega

lemma sigMul (a b : O) : sigmaO7 (mulO7 a b) = mulO7 (sigmaO7 a) (sigmaO7 b) := by
  simp only [sigmaO7, mulO7, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma roll {L : Type} [CommRing L] (s : L → L) (p : L)
    (hm : ∀ a b, s (a * b) = s a * s b) (hp : s p = p) (a b c : L) :
    N s p (p*a,b,c) = p * N s p (b,c,a) := by
  simp only [N, cycNrd, fieldNorm, hm, hp]
  ring

set_option maxHeartbeats 1000000 in
lemma roll7 (a b c : O) : n7 (mulO7 p7 a) b c = mulO7 p7 (n7 b c a) := by
  let _ : Add O := ⟨addO7⟩
  let _ : Mul O := ⟨mulO7⟩
  let _ : Neg O := ⟨negO7⟩
  let _ : Zero O := ⟨z7⟩
  let _ : One O := ⟨(1,0,0)⟩
  have ma (a b c : O) : mulO7 (mulO7 a b) c = mulO7 a (mulO7 b c) := by
    simp only [mulO7, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have mc (a b : O) : mulO7 a b = mulO7 b a := by
    simp only [mulO7, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  have md (a b c : O) : mulO7 a (addO7 b c) = addO7 (mulO7 a b) (mulO7 a c) := by
    simp only [mulO7, addO7, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  let _ : CommRing O := CommRing.ofMinimalAxioms
    (by change ∀ x y z, addO7 (addO7 x y) z = addO7 x (addO7 y z)
        simp [addO7, add_assoc])
    (by change ∀ x, addO7 z7 x = x
        simp [addO7])
    (by change ∀ x, addO7 (negO7 x) x = z7
        simp [addO7, negO7, z7])
    ma mc
    (by change ∀ x, mulO7 (1,0,0) x = x
        simp [mulO7]) md
  exact roll sigmaO7 p7 sigMul (by decide) a b c

def wt (a : O) := a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs

lemma wtZero (x : O) (h : wt x = 0) : x = z7 := by
  rcases x with ⟨i,j,k⟩
  simp [wt] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

lemma cancel7 (x : O) (h : mulO7 p7 x = z7) : x = z7 := by
  rw [double7] at h
  simp only [z7, Prod.mk.injEq] at h
  exact Prod.ext (by change x.1 = 0; omega)
    (Prod.ext (by change x.2.1 = 0; omega) (by change x.2.2 = 0; omega))

lemma descend (a b c : O) (h : n7 a b c = z7) : a = z7 ∧ b = z7 ∧ c = z7 := by
  by_cases hz : wt a = 0 ∧ wt b = 0 ∧ wt c = 0
  · exact ⟨wtZero a hz.1, wtZero b hz.2.1, wtZero c hz.2.2⟩
  obtain ⟨u, rfl⟩ := first7 a b c h
  rw [roll7] at h
  obtain ⟨rfl, rfl, rfl⟩ := descend b c u (cancel7 _ h)
  exact ⟨by decide, rfl, rfl⟩
termination_by 3 * wt a + 4 * wt b + 5 * wt c
decreasing_by
  have hw : wt (mulO7 p7 u) = 2 * wt u := by
    simp [wt, double7, Int.natAbs_mul, mul_add]
  rw [show a = mulO7 p7 u by assumption]
  omega

end CyclicProof

open CyclicProof
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_386608.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L o i add mul neg s p a _ b c e f g d h1 ha hm hs hp
    let _ := @CommRing.ofMinimalAxioms L ⟨add⟩ ⟨mul⟩ ⟨neg⟩ ⟨o⟩ ⟨i⟩ a b c e f g d
    obtain ⟨hu, he, hl⟩ := units (p := p) (s := s) ha h1
    refine ⟨assocD ha hm hs hp, hu, he, hl, ?_, ?_, fun _ => rfl,
      trFix ha hs, cyclic ha hm hs hp, detN, normFix ha hm hs hp,
      normMul ha hm hs hp, adj ha hm hs hp⟩
    · intro x y j k
      exact (congrArg (fun U : Matrix (Fin 3) (Fin 3) L => U j k)
        (rep ha hm hs hp x y)).trans (matProd _ _ j k)
    · intro x y h
      exact Prod.ext (h 0 0) (Prod.ext (h 0 1) (h 0 2))
  · intro L o i add mul neg inv s p v a _ b c e f g d hi _ ha hm hs hp vm vn va vs pn vp x hx
    let _ := @CommRing.ofMinimalAxioms L ⟨add⟩ ⟨mul⟩ ⟨neg⟩ ⟨o⟩ ⟨i⟩ a b c e f g d
    have h := nonzero hi ha hs vm vn va vs pn vp x hx
    exact ⟨h, inverse hi ha hm hs hp x h⟩
  · intro L o add mul neg s p a d b c e f g ha hm hs hp
    let _ := @makeNU L ⟨add⟩ ⟨o⟩ ⟨neg⟩ ⟨mul⟩ a d b c e f g
    have rot := rotateW ha hm hs hp
    refine ⟨?_, ?_, skew, jac ha hm hs hp, kFix ha hs, kSym ha hm hs hp,
      kInv ha hm hs hp, fun x y z => kFix ha hs _ z, diagW ha, ?_, ?_, ?_, ?_⟩
    · intro x y
      change T s (B s p x y) = 0
      rw [br, subT ha, cyclic ha hm hs hp, sub_self]
    · intro x
      change B s p x x = 0
      rw [br, sub_self]
    · exact fun x y => (rot x y x).trans ((rot y x x).trans (diagW ha x y))
    · exact fun x y => (rot y x x).trans (diagW ha x y)
    · intro x y z
      refine ⟨skewW ha x y z, ?_⟩
      change W s p x z y = - W s p x y z
      rw [rot x z y, skewW ha y z x, ← rot x y z]
    · intro r x y z hr
      refine ⟨?_, ?_, scaleW hm r x y z hr⟩
      · change W s p (C r x) y z = r * W s p x y z
        rw [rot, scaleW hm r y z x hr, ← rot x y z]
      · change W s p x (C r y) z = r * W s p x y z
        rw [← rot z x, scaleW hm r z x y hr, rot z x y]
  · refine ⟨?_, sigMul, by decide, by decide, ?_, ?_⟩
    · intro a
      simp only [sigmaO7]
      exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))
    · rintro ⟨a,b,c⟩ h
      obtain ⟨rfl,rfl,rfl⟩ := descend a b c h
      rfl
    · decide +kernel
