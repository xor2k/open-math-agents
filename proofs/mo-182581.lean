import OMAStatements.S_mo_182581
import Mathlib

namespace OMA.S_mo_182581.Proof

private lemma prodAppend (a b : List SimpleRefl) :
    demazureProd (a ++ b) = demazureMul (demazureProd a) (demazureProd b) := by
  induction a with
  | nil => rfl
  | cons s l ih =>
    rw [List.cons_append, demazureProd, ih, demazureProd]
    cases s <;> cases demazureProd l <;> cases demazureProd b <;> rfl

private lemma reduced (l : List SimpleRefl) :
    (wordProd l).len ≤ l.length ∧
    (l.length = (wordProd l).len → demazureProd l = wordProd l) := by
  induction l with
  | nil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons s l ih =>
    have h : (s.toWeyl.mul (wordProd l)).len ≤ (wordProd l).len + 1 := by
      cases s <;> cases wordProd l <;> decide
    rw [List.length_cons, wordProd, demazureProd]
    have := ih.1
    refine ⟨by omega, fun e => ?_⟩
    rw [ih.2 (by omega)]
    exact if_pos (by omega)

private lemma collapse {A : Type} (F : SimpleRefl → A → A) (W : WeylS3 → A → A)
    (hw : ∀ w a, W w a = match w with
      | .e => a
      | .s1 => F .s1 a
      | .s2 => F .s2 a
      | .s12 => F .s1 (F .s2 a)
      | .s21 => F .s2 (F .s1 a)
      | .w0 => F .s1 (F .s2 (F .s1 a)))
    (ii : ∀ s a, F s (F s a) = F s a)
    (br : ∀ a, F .s1 (F .s2 (F .s1 a)) = F .s2 (F .s1 (F .s2 a)))
    (s : SimpleRefl) (w : WeylS3) (a : A) :
    F s (W w a) = W (demazureLeftStep s w) a := by
  rw [hw, hw]
  cases s <;> cases w <;> first | rfl | apply ii | exact (br a).symm | skip
  change F .s2 (F .s1 (F .s2 (F .s1 a))) = F .s1 (F .s2 (F .s1 a))
  rw [br a, ii]

private structure Ops (A : Type) [AddCommGroup A] where
  X : A →+ A
  Y : A →+ A
  Z : A →+ A
  S : A →+ A
  T : A →+ A
  D : A → A
  E : A → A
  yx : ∀ p, Y (X p) = X (Y p)
  zx : ∀ p, Z (X p) = X (Z p)
  zy : ∀ p, Z (Y p) = Y (Z p)
  sx : ∀ p, S (X p) = Y (S p)
  sy : ∀ p, S (Y p) = X (S p)
  sz : ∀ p, S (Z p) = Z (S p)
  tx : ∀ p, T (X p) = X (T p)
  ty : ∀ p, T (Y p) = Z (T p)
  tz : ∀ p, T (Z p) = Y (T p)
  ss : ∀ p, S (S p) = p
  tt : ∀ p, T (T p) = p
  sts : ∀ p, S (T (S p)) = T (S (T p))
  xy : Function.Injective (X - Y)
  yz : Function.Injective (Y - Z)
  d : ∀ p, X (D p) - Y (D p) = X p - Y (S p)
  e : ∀ p, Y (E p) - Z (E p) = Y p - Z (T p)

namespace Ops
variable {A : Type} [AddCommGroup A] (o : Ops A)

private lemma sd (p : A) : o.S (o.D p) = o.D p := by
  have h := congrArg o.S (o.d p)
  simp only [map_sub, o.sx, o.sy, o.ss] at h
  apply o.xy
  simp only [AddMonoidHom.sub_apply, o.d]
  linear_combination (norm := abel) -h

private lemma te (p : A) : o.T (o.E p) = o.E p := by
  have h := congrArg o.T (o.e p)
  simp only [map_sub, o.ty, o.tz, o.tt] at h
  apply o.yz
  simp only [AddMonoidHom.sub_apply, o.e]
  linear_combination (norm := abel) -h

private lemma dd (p : A) : o.D (o.D p) = o.D p := by
  apply o.xy
  simp only [AddMonoidHom.sub_apply]
  rw [o.d, o.sd]

private lemma ee (p : A) : o.E (o.E p) = o.E p := by
  apply o.yz
  simp only [AddMonoidHom.sub_apply]
  rw [o.e, o.te]

private lemma xz : Function.Injective (o.X - o.Z) := by
  intro p q h
  have e := congrArg o.T h
  simp only [AddMonoidHom.sub_apply, map_sub, o.tx, o.tz] at e
  simpa only [o.tt] using congrArg o.T (o.xy (a₁ := o.T p) (a₂ := o.T q) e)

set_option maxHeartbeats 2000000 in
private lemma braid (p : A) :
    o.D (o.E (o.D p)) = o.E (o.D (o.E p)) := by
  apply o.xy
  apply o.xz
  apply o.yz
  have l := congrArg (o.Y - o.Z) (congrArg (o.X - o.Z) (o.d (o.E (o.D p))))
  have r := congrArg (o.X - o.Y) (congrArg (o.X - o.Z) (o.e (o.D (o.E p))))
  have l₁ := congrArg o.X (congrArg (o.X - o.Z) (o.e (o.D p)))
  have l₂ := congrArg o.Y (congrArg (o.Y - o.Z) (congrArg o.S (o.e (o.D p))))
  have r₁ := congrArg o.Y (congrArg (o.X - o.Z) (o.d (o.E p)))
  have r₂ := congrArg o.Z (congrArg (o.X - o.Y) (congrArg o.T (o.d (o.E p))))
  have a := congrArg o.X (congrArg o.Y (o.d p))
  have b := congrArg o.X (congrArg o.Z (congrArg o.T (o.d p)))
  have c := congrArg o.Y (congrArg o.Z (congrArg o.S (congrArg o.T (o.d p))))
  have f := congrArg o.X (congrArg o.X (o.e p))
  have g := congrArg o.Y (congrArg o.Y (congrArg o.S (o.e p)))
  have h := congrArg o.Z (congrArg o.Z (congrArg o.T (congrArg o.S (o.e p))))
  simp only [AddMonoidHom.sub_apply, map_sub, o.yx, o.zx, o.zy, o.sx, o.sy, o.sz,
    o.tx, o.ty, o.tz, o.sd, o.te, o.sts] at *
  linear_combination (norm := abel) l - r + l₁ - l₂ - r₁ + r₂ + a - b + c - f + g - h

end Ops

private lemma srSucc (n : Nat) (f : Nat → Int) :
    sumRange (n+1) f = sumRange n f + f n := rfl

private lemma srAdd (m n : Nat) (f : Nat → Int) :
    sumRange (m+n) f = sumRange m f + sumRange n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [Nat.add_succ, srSucc, ih, srSucc, add_assoc]

private def pair (p : Nat → Nat → Int) (a b : Nat) :=
  let f := fun r => p r (a + b - r)
  sumInterval (Nat.max a b) (a+b) f - sumRange (Nat.min a b) f

private lemma pairSum (p : Nat → Nat → Int) (a b : Nat) :
    pair p a b =
    let f := fun r => p r (a+b-r)
    sumRange (a+b+1) f - sumRange a f - sumRange b f := by
  unfold pair sumInterval
  dsimp only
  rw [show Nat.max a b = max a b from rfl, show Nat.min a b = min a b from rfl]
  have h := srAdd (max a b) (a+b+1-max a b) (fun r => p r (a+b-r))
  rw [Nat.add_sub_of_le (by omega)] at h
  rw [h]
  rcases le_total a b with e | e
  · rw [Nat.max_eq_right e, Nat.min_eq_left e]; abel
  · rw [Nat.max_eq_left e, Nat.min_eq_right e]; abel

private lemma pairZero (p : Nat → Nat → Int) (a : Nat) : pair p a 0 = p a 0 := by
  rw [pairSum]
  simp [sumRange]

private lemma zeroPair (p : Nat → Nat → Int) (b : Nat) : pair p 0 b = p b 0 := by
  rw [pairSum]
  simp [sumRange]

private lemma pairDiff (p : Nat → Nat → Int) (a b : Nat) :
    pair p a (b+1) - pair p (a+1) b = p a (b+1) - p b (a+1) := by
  rw [pairSum, pairSum]
  simp only [Nat.succ_add, Nat.add_succ, srSucc b, srSucc a,
    show a + b + 1 - a = b+1 by omega, show a + b + 1 - b = a+1 by omega]
  abel

private lemma divided (p : Series3) :
    mulSub12 (demazureOp .s1 p) = subSeries (mulT1 p) (mulT2 (reflAct .s1 p)) ∧
    mulSub23 (demazureOp .s2 p) = subSeries (mulT2 p) (mulT3 (reflAct .s2 p)) := by
  constructor
  · funext a b c
    let f := fun i j => p i j c
    cases a <;> cases b
    · rfl
    · exact congrArg (fun z => (0 : Int) - z) (zeroPair f _)
    · exact congrArg (fun z => z - (0 : Int)) (pairZero f _)
    · exact pairDiff f _ _
  · funext a b c
    cases b <;> cases c
    · rfl
    · exact congrArg (fun z => (0 : Int) - z) (zeroPair (p a) _)
    · exact congrArg (fun z => z - (0 : Int)) (pairZero (p a) _)
    · exact pairDiff (p a) _ _

private lemma inj12 : Function.Injective mulSub12 := by
  intro p q h
  funext a b c
  induction b generalizing a with
  | zero => exact sub_left_inj.mp (show p a 0 c - 0 = q a 0 c - 0 from
      congrFun (congrFun (congrFun h (a+1)) 0) c)
  | succ b ih =>
    have e : p a (b+1) c - p (a+1) b c = q a (b+1) c - q (a+1) b c :=
      congrFun (congrFun (congrFun h (a+1)) (b+1)) c
    rw [ih] at e
    exact sub_left_inj.mp e

private lemma inj23 : Function.Injective mulSub23 := by
  intro p q h
  funext a b c
  induction c generalizing b with
  | zero => exact sub_left_inj.mp (show p a b 0 - 0 = q a b 0 - 0 from
      congrFun (congrFun (congrFun h a) (b+1)) 0)
  | succ c ih =>
    have e : p a b (c+1) - p a (b+1) c = q a b (c+1) - q a (b+1) c :=
      congrFun (congrFun (congrFun h a) (b+1)) (c+1)
    rw [ih] at e
    exact sub_left_inj.mp e

private def seriesOps : Ops Series3 where
  X := ⟨⟨mulT1, by funext a b c; cases a <;> rfl⟩,
    by intros; funext a b c; cases a <;> rfl⟩
  Y := ⟨⟨mulT2, by funext a b c; cases b <;> rfl⟩,
    by intros; funext a b c; cases b <;> rfl⟩
  Z := ⟨⟨mulT3, by funext a b c; cases c <;> rfl⟩,
    by intros; funext a b c; cases c <;> rfl⟩
  S := ⟨⟨reflAct .s1, rfl⟩, by intros; rfl⟩
  T := ⟨⟨reflAct .s2, rfl⟩, by intros; rfl⟩
  D := demazureOp .s1
  E := demazureOp .s2
  yx := by intro; funext a b c; cases a <;> cases b <;> rfl
  zx := by intro; funext a b c; cases a <;> cases c <;> rfl
  zy := by intro; funext a b c; cases b <;> cases c <;> rfl
  sx := by intro; rfl
  sy := by intro; rfl
  sz := by intro; rfl
  tx := by intro; rfl
  ty := by intro; rfl
  tz := by intro; rfl
  ss := by intro; rfl
  tt := by intro; rfl
  sts := by intro; rfl
  xy := inj12
  yz := inj23
  d := fun p => (divided p).1
  e := fun p => (divided p).2

private lemma idem (s : SimpleRefl) (p : Series3) :
    demazureOp s (demazureOp s p) = demazureOp s p := by
  cases s
  · exact seriesOps.dd p
  · exact seriesOps.ee p

private lemma wordEq (l : List SimpleRefl) (p : Series3) :
    demazureWord l p = demazureWeyl (demazureProd l) p := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [demazureWord, ih, demazureProd]
    exact collapse demazureOp demazureWeyl (by intro w a; cases w <;> rfl)
      idem seriesOps.braid s _ p

open Finset

private lemma sr (n : Nat) (f : Nat → Int) :
    sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [srSucc, ih, sum_range_succ]

private lemma shiftSum (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i ≤ n → f i = g i) (z : f (n+1) = 0) :
    (∑ i ∈ range (n+1+1), f i) = ∑ i ∈ range (n+1), g i := by
  rw [sum_range_succ, z, add_zero]
  exact sum_congr rfl fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

private lemma shift1 (g p : Series3) : mulSeries g (mulT1 p) = mulT1 (mulSeries g p) := by
  funext a b c
  cases a with
  | zero => simp [mulSeries, mulT1, sr]
  | succ a =>
    simp only [mulSeries, sr, mulT1]
    apply shiftSum
    · intro i hi
      rw [Nat.succ_sub hi]
    · simp

private lemma shift2 (g p : Series3) : mulSeries g (mulT2 p) = mulT2 (mulSeries g p) := by
  funext a b c
  cases b with
  | zero => simp [mulSeries, mulT2, sr]
  | succ b =>
    simp only [mulSeries, sr, mulT2]
    refine sum_congr rfl fun i _ => shiftSum _ _ _ ?_ ?_
    · intro j hj
      rw [Nat.succ_sub hj]
    · simp

private lemma shift3 (g p : Series3) : mulSeries g (mulT3 p) = mulT3 (mulSeries g p) := by
  funext a b c
  cases c with
  | zero => simp [mulSeries, mulT3, sr]
  | succ c =>
    simp only [mulSeries, sr, mulT3]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => shiftSum _ _ _ ?_ ?_
    · intro k hk
      rw [Nat.succ_sub hk]
    · simp

private lemma mulSub (g p q : Series3) :
    mulSeries g (subSeries p q) = subSeries (mulSeries g p) (mulSeries g q) := by
  funext a b c
  simp only [mulSeries, sr, subSeries, mul_sub, sum_sub_distrib]

private lemma reflMul (s : SimpleRefl) (g p : Series3) :
    reflAct s (mulSeries g p) = mulSeries (reflAct s g) (reflAct s p) := by
  funext a b c
  cases s <;> simp only [reflAct, mulSeries, sr]
  · rw [sum_comm]
  · exact sum_congr rfl fun _ _ => sum_comm

private lemma projection (s : SimpleRefl) (g p : Series3) (h : reflAct s g = g) :
    demazureOp s (mulSeries g p) = mulSeries g (demazureOp s p) := by
  cases s
  · apply inj12
    rw [(divided _).1, reflMul, h, ← shift1, ← shift2, ← mulSub, ← (divided p).1]
    unfold mulSub12
    rw [mulSub, shift1, shift2]
  · apply inj23
    rw [(divided _).2, reflMul, h, ← shift2, ← shift3, ← mulSub, ← (divided p).2]
    unfold mulSub23
    rw [mulSub, shift2, shift3]

private lemma wordOne (l : List SimpleRefl) : demazureWord l oneSeries = oneSeries := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [demazureWord, ih]
    have h : reflAct s oneSeries = oneSeries := by
      funext a b c
      cases s <;> simp [oneSeries, reflAct, and_left_comm, and_comm]
    cases s
    · apply inj12
      rw [(divided _).1, h]
      rfl
    · apply inj23
      rw [(divided _).2, h]
      rfl

private lemma pairDeg (p : Nat → Nat → Int) (a b : Nat)
    (h : ∀ i j, i+j = a+b → p i j = 0) : pair p a b = 0 := by
  have z (n : Nat) (hn : n ≤ a+b+1) :
      sumRange n (fun r => p r (a+b-r)) = 0 := by
    rw [sr]
    refine sum_eq_zero fun i hi => h _ _ ?_
    have := mem_range.mp hi
    omega
  rw [pairSum]
  dsimp only
  rw [z _ le_rfl, z a (by omega), z b (by omega), sub_zero, sub_zero]

private lemma deg (s : SimpleRefl) {d : Nat} {p : Series3} (h : TotalDegLe d p) :
    TotalDegLe d (demazureOp s p) := by
  intro a b c e
  cases s
  · exact pairDeg (fun i j => p i j c) a b (fun i j hij => h i j c (by omega))
  · exact pairDeg (p a) b c (fun i j hij => h a i j (by omega))

private lemma rr (n : Nat) (f : Nat → Rat) :
    ratSumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ratSumRange]
  | succ n ih => rw [ratSumRange, ih, sum_range_succ]

private lemma rp (x : Rat) (n : Nat) : ratPow x n = x^n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => rw [ratPow, ih, pow_succ]

private lemma evSub (d : Nat) (p q : Series3) (x y z : Rat) :
    evalPolyAt d (subSeries p q) x y z = evalPolyAt d p x y z - evalPolyAt d q x y z := by
  simp only [evalPolyAt, rr, subSeries, Int.cast_sub, sub_mul, sum_sub_distrib]

private lemma evS (d : Nat) (p : Series3) (x y z : Rat) :
    evalPolyAt d (reflAct .s1 p) x y z = evalPolyAt d p y x z := by
  simp only [evalPolyAt, rr, reflAct]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

private lemma evT (d : Nat) (p : Series3) (x y z : Rat) :
    evalPolyAt d (reflAct .s2 p) x y z = evalPolyAt d p x z y := by
  simp only [evalPolyAt, rr, reflAct]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma evStep (d : Nat) (f g : Nat → Rat) (x : Rat)
    (hf : f 0 = 0) (hg : g (d+1) = 0) (he : ∀ i, f (i+1) = x * g i) :
    (∑ i ∈ range (d+1+1), f i) = x * ∑ i ∈ range (d+1+1), g i := by
  rw [sum_range_succ', sum_range_succ g, hf, hg, add_zero, add_zero, mul_sum]
  exact sum_congr rfl fun i _ => he i

private lemma evX {d : Nat} {p : Series3} (h : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d+1) (mulT1 p) x y z = x * evalPolyAt (d+1) p x y z := by
  simp only [evalPolyAt, rr, rp]
  apply evStep
  · simp [mulT1]
  · simp [show ∀ b c, p (d+1) b c = 0 from fun b c => h _ _ _ (by omega)]
  · intro i
    simp only [mulT1, pow_succ, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma evY {d : Nat} {p : Series3} (h : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d+1) (mulT2 p) x y z = y * evalPolyAt (d+1) p x y z := by
  simp only [evalPolyAt, rr, rp]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => evStep _ _ _ _ ?_ ?_ ?_
  · simp [mulT2]
  · simp [show ∀ c, p a (d+1) c = 0 from fun c => h _ _ _ (by omega)]
  · intro j
    simp only [mulT2, pow_succ, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private lemma evZ {d : Nat} {p : Series3} (h : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d+1) (mulT3 p) x y z = z * evalPolyAt (d+1) p x y z := by
  simp only [evalPolyAt, rr, rp]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => evStep _ _ _ _ ?_ ?_ ?_
  · simp [mulT3]
  · simp [h a b (d+1) (by omega)]
  · intro k
    simp only [mulT3, pow_succ]
    ring

private lemma evUp {d : Nat} {p : Series3} (h : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d+1) p x y z = evalPolyAt d p x y z := by
  simp only [evalPolyAt, rr]
  rw [sum_range_succ]
  have ha : ∀ b c, p (d+1) b c = 0 := fun b c => h _ _ _ (by omega)
  simp only [ha, Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_range_succ]
  have hb : ∀ c, p a (d+1) c = 0 := fun c => h _ _ _ (by omega)
  simp only [hb, Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_range_succ, h a b (d+1) (by omega)]
  simp

private lemma evDiv {d : Nat} {p : Series3} (h : TotalDegLe d p) (x y z : Rat) :
    (x-y) * evalPolyAt d (demazureOp .s1 p) x y z =
      x * evalPolyAt d p x y z - y * evalPolyAt d p y x z ∧
    (y-z) * evalPolyAt d (demazureOp .s2 p) x y z =
      y * evalPolyAt d p x y z - z * evalPolyAt d p x z y := by
  have hs : TotalDegLe d (reflAct .s1 p) := fun a b c e => h b a c (by omega)
  have ht : TotalDegLe d (reflAct .s2 p) := fun a b c e => h a c b (by omega)
  constructor
  · have e := congrArg (fun q => evalPolyAt (d+1) q x y z) (divided p).1
    simpa only [mulSub12, evSub, evX (deg .s1 h), evY (deg .s1 h), evX h,
      evY hs, evS, evUp h, evUp (deg .s1 h), sub_mul] using e
  · have e := congrArg (fun q => evalPolyAt (d+1) q x y z) (divided p).2
    simpa only [mulSub23, evSub, evY (deg .s2 h), evZ (deg .s2 h), evY h,
      evZ ht, evT, evUp h, evUp (deg .s2 h), sub_mul] using e

private abbrev Vec := WeylS3 → Rat
private abbrev Tor := Fin 3 → Rat

private lemma diagAct (p : Vec) : applyKernel diagKernel p = p := by
  funext u
  cases u <;> simp [applyKernel, diagKernel, sumS3]

private lemma diagRight (A : SteinbergKernel) : steinbergConv A diagKernel = A := by
  funext u v
  cases v <;> simp [steinbergConv, diagKernel, sumS3]

set_option maxHeartbeats 800000 in
private lemma comp (A B : SteinbergKernel) (p : Vec) :
    applyKernel (steinbergConv A B) p = applyKernel A (applyKernel B p) := by
  funext u
  simp only [applyKernel, steinbergConv, sumS3]
  ring

private lemma kext {A B : SteinbergKernel} (h : ∀ p, applyKernel A p = applyKernel B p) :
    A = B := by
  rw [← diagRight A, ← diagRight B]
  funext u v
  exact congrFun (h (fun w => diagKernel w v)) u

private lemma assoc (A B C : SteinbergKernel) :
    steinbergConv (steinbergConv A B) C = steinbergConv A (steinbergConv B C) := by
  apply kext
  intro p
  rw [comp, comp, comp, comp]

private def coord (t : Tor) (i : Fin 3) (u : WeylS3) := t (u.apply i)

private def left (t : Tor) (s : SimpleRefl) : Vec :=
  match s with
  | .s1 => coord t 0
  | .s2 => coord t 1

private def right (t : Tor) (s : SimpleRefl) : Vec :=
  match s with
  | .s1 => coord t 1
  | .s2 => coord t 2

private lemma different {t : Tor} (ht : DistinctTorus t) (s : SimpleRefl) (u : WeylS3) :
    left t s u ≠ right t s u := by
  obtain ⟨a,b,c⟩ := ht
  cases s <;> cases u <;> first | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

private def K (t : Tor) (s : SimpleRefl) : Vec → Vec :=
  applyKernel (minimalSchubertKernel t s)

private lemma row (t : Tor) (s : SimpleRefl) (p : Vec) (u : WeylS3) :
    K t s p u = (left t s u * p u - right t s u * p (u.mul s.toWeyl)) *
      (left t s u - right t s u)⁻¹ := by
  cases s <;> cases u <;>
    simp [K, applyKernel, sumS3, minimalSchubertKernel, SimpleRefl.toWeyl, WeylS3.mul,
      left, right, coord] <;> ring

private lemma rowDiv {t : Tor} (ht : DistinctTorus t)
    (s : SimpleRefl) (p : Vec) (u : WeylS3) :
    (left t s u - right t s u) * K t s p u =
      left t s u * p u - right t s u * p (u.mul s.toWeyl) := by
  rw [row, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr (different ht s u)), mul_one]

private def scale (t : Tor) (i : Fin 3) : Vec →+ Vec where
  toFun p u := coord t i u * p u
  map_zero' := by funext u; exact mul_zero _
  map_add' _ _ := by funext u; exact mul_add _ _ _

private def swap (s : SimpleRefl) : Vec →+ Vec where
  toFun p u := p (u.mul s.toWeyl)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma scaleComm (t : Tor) (i j : Fin 3) (p : Vec) :
    scale t i (scale t j p) = scale t j (scale t i p) := by
  funext u
  exact mul_left_comm (coord t i u) (coord t j u) (p u)

private lemma scaleInj (t : Tor) (i j : Fin 3)
    (h : ∀ u, coord t i u ≠ coord t j u) : Function.Injective (scale t i - scale t j) := by
  intro p q e
  funext u
  apply mul_left_cancel₀ (sub_ne_zero.mpr (h u))
  rw [sub_mul, sub_mul]
  exact congrFun e u

private def kernelOps (t : Tor) (ht : DistinctTorus t) : Ops Vec where
  X := scale t 0
  Y := scale t 1
  Z := scale t 2
  S := swap .s1
  T := swap .s2
  D := K t .s1
  E := K t .s2
  yx := scaleComm _ _ _
  zx := scaleComm _ _ _
  zy := scaleComm _ _ _
  sx := by intro; funext u; cases u <;> rfl
  sy := by intro; funext u; cases u <;> rfl
  sz := by intro; funext u; cases u <;> rfl
  tx := by intro; funext u; cases u <;> rfl
  ty := by intro; funext u; cases u <;> rfl
  tz := by intro; funext u; cases u <;> rfl
  ss := by intro; funext u; cases u <;> rfl
  tt := by intro; funext u; cases u <;> rfl
  sts := by intro; funext u; cases u <;> rfl
  xy := scaleInj _ _ _ (different ht .s1)
  yz := scaleInj _ _ _ (different ht .s2)
  d := by
    intro p
    funext u
    have e := rowDiv ht .s1 p u
    rw [sub_mul] at e
    exact e
  e := by
    intro p
    funext u
    have e := rowDiv ht .s2 p u
    rw [sub_mul] at e
    exact e

private lemma kIdem {t : Tor} (ht : DistinctTorus t) (s : SimpleRefl) (p : Vec) :
    K t s (K t s p) = K t s p := by
  cases s
  · exact (kernelOps t ht).dd p
  · exact (kernelOps t ht).ee p

private lemma kWord {t : Tor} (ht : DistinctTorus t) (l : List SimpleRefl) :
    bsConvKernel t l = schubertKernel t (demazureProd l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [bsConvKernel, ih, demazureProd]
    apply kext
    intro p
    rw [comp]
    refine collapse (K t) (fun w => applyKernel (schubertKernel t w)) ?_
      (kIdem ht) (kernelOps t ht).braid s (demazureProd l) p
    intro w a
    cases w <;> simp only [schubertKernel, comp, diagAct, K]

private lemma kOne {t : Tor} (ht : DistinctTorus t) (l : List SimpleRefl) :
    applyKernel (bsConvKernel t l) (fun _ => 1) = fun _ => 1 := by
  induction l with
  | nil => exact diagAct _
  | cons s l ih =>
    rw [bsConvKernel, comp, ih]
    funext u
    change K t s (fun _ => 1) u = 1
    rw [row, mul_one, mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr (different ht s u))]

private lemma mulAssoc (g u v : WeylS3) : (g.mul u).mul v = g.mul (u.mul v) := by
  cases g <;> cases u <;> cases v <;> rfl

private lemma mulEq (g u v : WeylS3) : g.mul u = g.mul v ↔ u = v := by
  cases g <;> cases u <;> cases v <;> decide

private lemma mulApply (g u : WeylS3) (i : Fin 3) :
    (g.mul u).apply i = g.apply (u.apply i) := by
  cases g <;> cases u <;> fin_cases i <;> rfl

private def EquivK (A : Tor → SteinbergKernel) : Prop :=
  ∀ (t : Tor) (g u v : WeylS3), A (fun i => t (g.apply i)) u v = A t (g.mul u) (g.mul v)

private lemma equivMin (s : SimpleRefl) : EquivK (fun t => minimalSchubertKernel t s) := by
  intro t g u v
  cases s <;> simp only [minimalSchubertKernel, mulAssoc, mulApply, mulEq]

private lemma permSum (g : WeylS3) (p : Vec) : sumS3 (fun u => p (g.mul u)) = sumS3 p := by
  cases g <;> simp only [sumS3, WeylS3.mul] <;> ac_rfl

private lemma equivComp {A B : Tor → SteinbergKernel} (ha : EquivK A) (hb : EquivK B) :
    EquivK (fun t => steinbergConv (A t) (B t)) := by
  intro t g u v
  simp only [steinbergConv, ha t g, hb t g]
  exact permSum g (fun w => A t (g.mul u) w * B t w (g.mul v))

private lemma equivSch (w : WeylS3) : EquivK (fun t => schubertKernel t w) := by
  cases w
  · intro t g u v
    simp only [schubertKernel, diagKernel, mulEq]
  · exact equivMin .s1
  · exact equivMin .s2
  · exact equivComp (equivMin .s1) (equivMin .s2)
  · exact equivComp (equivMin .s2) (equivMin .s1)
  · exact equivComp (equivMin .s1) (equivComp (equivMin .s2) (equivMin .s1))

private lemma invariant (w : WeylS3) :
    (∀ g v : WeylS3, bruhatLe (g.mul v) w = bruhatLe v w) ↔ w = .w0 := by
  constructor
  · intro h
    have := h .w0 .e
    cases w <;> first | rfl | contradiction
  · rintro rfl g v
    have h : ∀ a, bruhatLe a .w0 = true := by intro a; cases a <;> rfl
    rw [h, h]

private lemma support (t : Tor) (w v : WeylS3) (h : bruhatLe v w = false) :
    schubertKernel t w .e v = 0 := by
  cases w <;> cases v <;> try contradiction
  all_goals simp [schubertKernel, diagKernel, steinbergConv, sumS3, minimalSchubertKernel,
    WeylS3.mul, SimpleRefl.toWeyl]

set_option maxHeartbeats 1500000 in
private lemma concrete (w v : WeylS3) :
    schubertKernel concreteTorus w .e v ≠ 0 ↔ bruhatLe v w = true := by
  cases w <;> cases v <;> decide +kernel

private lemma orbitStep {d : Nat} {p : Series3} (h : TotalDegLe d p)
    {t : Tor} (ht : DistinctTorus t) (s : SimpleRefl) :
    K t s (evalPolyOrbit d p t) = evalPolyOrbit d (demazureOp s p) t := by
  funext u
  apply mul_left_cancel₀ (sub_ne_zero.mpr (different ht s u))
  rw [rowDiv ht]
  have e := evDiv h (coord t 0 u) (coord t 1 u) (coord t 2 u)
  cases s
  · cases u <;> exact e.1.symm
  · cases u <;> exact e.2.symm

private lemma orbitWord {d : Nat} {p : Series3} (h : TotalDegLe d p)
    {t : Tor} (ht : DistinctTorus t) (l : List SimpleRefl) :
    TotalDegLe d (demazureWord l p) ∧
    applyKernel (bsConvKernel t l) (evalPolyOrbit d p t) =
      evalPolyOrbit d (demazureWord l p) t := by
  induction l with
  | nil => exact ⟨h, diagAct _⟩
  | cons s l ih =>
    rw [demazureWord, bsConvKernel, comp, ih.2]
    exact ⟨deg s ih.1, orbitStep ih.1 ht s⟩

end OMA.S_mo_182581.Proof

open OMA.S_mo_182581 OMA.S_mo_182581.Proof

theorem OMA.solution : type_of% @OMA.S_mo_182581.main := by
  refine ⟨⟨prodAppend, ?_, ⟨rfl, rfl⟩, fun l => (reduced l).2⟩,
    ⟨divided, idem, seriesOps.braid, wordEq, projection, wordOne⟩,
    ⟨assoc, ?_, ?_, invariant⟩,
    ⟨fun t _ => support t, concrete, fun _ _ h _ ht l u => congrFun (orbitWord h ht l).2 u⟩⟩
  · intro s
    cases s <;> rfl
  · intro A
    refine ⟨?_, diagRight A⟩
    apply kext
    intro p
    rw [comp, diagAct]
  · intro t ht
    refine ⟨?_, ?_, kWord ht, fun l u => congrFun (kOne ht l) u,
      fun g u v w => equivSch w t g u v⟩
    · intro s
      apply kext
      intro p
      rw [comp]
      exact kIdem ht s p
    · apply kext
      intro p
      simp only [comp]
      exact (kernelOps t ht).braid p
