import OMAStatements.S_mo_108790
import Mathlib

open OMA.S_mo_108790

namespace HochProof

variable {K : CRing} {A : KAlg K} {V : KMod K} {n : ℕ}

lemma extE {f g : LinEnd K V} (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f
  cases g
  simp only [LinEnd.mk.injEq]
  exact funext h

local instance (K : CRing) : CommRing K.Carrier :=
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg_cancel a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

local instance (K : CRing) (V : KMod K) : Ring (LinEnd K V) :=
  letI : Zero (LinEnd K V) := ⟨linZero K V⟩
  letI : One (LinEnd K V) := ⟨linId K V⟩
  letI : Add (LinEnd K V) := ⟨linAdd K V⟩
  letI : Neg (LinEnd K V) := ⟨linNeg K V⟩
  letI : Mul (LinEnd K V) := ⟨linComp K V⟩
  Ring.ofMinimalAxioms
    (fun _ _ _ => extE fun _ => V.add_assoc _ _ _)
    (fun _ => extE fun _ => V.zero_add _)
    (fun _ => extE fun _ => (V.add_comm _ _).trans (V.add_neg_cancel _))
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f _ _ => extE fun _ => f.map_add _ _) (fun _ _ _ => rfl)

lemma lsum (f : Fin n → LinEnd K V) : linSum K V f = ∑ i, f i := by
  induction n with
  | zero => simp [linSum]; rfl
  | succ n ih => rw [linSum, ih, Fin.sum_univ_castSucc]; rfl

lemma scalar (ρ : AlgRep K A V) (c : K.Carrier) (v : V.Carrier) :
    (ρ.act (A.smul c A.one)).toFun v = V.smul c v := by
  rw [ρ.map_smul, ρ.map_one]; rfl

lemma center (ρ : AlgRep K A V) (c : K.Carrier) (T : LinEnd K V) :
    T * ρ.act (A.smul c A.one) = ρ.act (A.smul c A.one) * T := by
  apply extE
  intro v
  change T.toFun ((ρ.act _).toFun v) = (ρ.act _).toFun (T.toFun v)
  rw [scalar, scalar, T.map_smul]

abbrev Raw (A : KAlg K) (V : KMod K) (n : ℕ) :=
  (Fin n → A.Carrier) → LinEnd K V

def cut (f : Raw A V (n+1)) (x : A.Carrier) : Raw A V n :=
  fun a => f (Fin.cons x a)

def shift (f : Raw A V (n+1)) (x : A.Carrier) : Raw A V (n+1) :=
  fun a => cut f (A.mul x (a 0)) (tailVec a)

variable (ρ : AlgRep K A V)

def B : {n : ℕ} → Raw A V n → Raw A V (n+1)
  | 0, f => fun a => f Fin.elim0 * ρ.act (a 0)
  | _+1, f => fun a => shift f (a 0) (tailVec a) - B (cut f (a 0)) (tailVec a)

def L (f : Raw A V n) : Raw A V (n+1) :=
  fun a => ρ.act (a 0) * f (tailVec a)

def D (f : Raw A V n) : Raw A V (n+1) := L ρ f - B ρ f

lemma tailC {α : Type} (x : α) (a : Fin n → α) :
    tailVec (Fin.cons x a : Fin (n+1) → α) = a := by
  funext i
  simp [tailVec]

lemma cutB (f : Raw A V (n+1)) (x : A.Carrier) :
    cut (B ρ f) x = shift f x - B ρ (cut f x) := by
  funext a
  unfold cut
  simp only [B, Fin.cons_zero, tailC, Pi.sub_apply]
  rfl

lemma Bsub (f g : Raw A V n) : B ρ (f-g) = B ρ f - B ρ g := by
  induction n with
  | zero => funext a; simp [B, sub_mul]
  | succ n ih =>
    funext a
    have hc (x : A.Carrier) : cut (f-g) x = cut f x - cut g x := rfl
    simp only [Pi.sub_apply, B, hc, ih]
    unfold shift cut
    simp only [Pi.sub_apply]
    abel

lemma Bmul (T : LinEnd K V) (f : Raw A V n) :
    B ρ (fun a => T * f a) = fun a => T * B ρ f a := by
  induction n with
  | zero => funext a; simp [B, mul_assoc]
  | succ n ih =>
    funext a
    have hc (x : A.Carrier) : cut (fun a => T * f a) x = fun a => T * cut f x a := rfl
    simp only [B, hc, ih, mul_sub]
    rfl

lemma stepB (f : Raw A V (n+1)) (a : Fin (n+2) → A.Carrier) :
    B ρ f a = shift f (a 0) (tailVec a) - B ρ (cut f (a 0)) (tailVec a) := by
  rw [B]

lemma Bshift (f : Raw A V (n+1)) (x : A.Carrier) :
    B ρ (shift f x) = shift (B ρ f) x := by
  funext a
  have hc (y : A.Carrier) : cut (shift f x) y = cut f (A.mul x y) := by
    funext t
    simp [cut, shift, tailC]
  rw [stepB, hc, shift, shift, cutB, Pi.sub_apply, shift, hc, A.mul_assoc]

lemma BB (f : Raw A V n) : B ρ (B ρ f) = 0 := by
  induction n with
  | zero =>
    funext a
    simp only [B, shift, cut, Fin.cons_zero, ρ.map_mul, Pi.zero_apply]
    exact sub_eq_zero.mpr rfl
  | succ n ih =>
    funext a
    rw [stepB, cutB, Bsub, Bshift, ih, sub_zero, sub_self]
    rfl

lemma BL (f : Raw A V n) : B ρ (L ρ f) = L ρ (D ρ f) := by
  funext a
  have hc (x : A.Carrier) : cut (L ρ f) x = fun t => ρ.act x * f t := by
    funext t
    simp [cut, L, tailC]
  simp only [B]
  rw [shift, hc, hc, Bmul, ρ.map_mul]
  change ρ.act (a 0) * ρ.act (tailVec a 0) * f _ - _ =
    ρ.act (a 0) * (ρ.act (tailVec a 0) * f _ - _)
  rw [mul_sub, mul_assoc]

lemma DD (f : Raw A V n) : D ρ (D ρ f) = 0 := by
  unfold D
  rw [Bsub, BB, sub_zero, BL]
  exact sub_self _

lemma mulZero (a : Fin (n+2) → A.Carrier) :
    mulAt (A := A) (0 : Fin (n+1)) a =
      Fin.cons (A.mul (a 0) (tailVec a 0)) (tailVec (tailVec a)) := by
  funext j
  cases j using Fin.cases <;> simp [mulAt, tailVec]

lemma mulSucc (a : Fin (n+2) → A.Carrier) (i : Fin n) :
    mulAt (A := A) i.succ a = Fin.cons (a 0) (mulAt (A := A) i (tailVec a)) := by
  funext j
  cases j using Fin.cases <;> simp [mulAt, tailVec]

lemma initC (a : Fin (n+2) → A.Carrier) :
    initVec a = Fin.cons (a 0) (initVec (tailVec a)) := by
  funext j
  cases j using Fin.cases <;> simp [initVec, tailVec]

lemma negB (f : Raw A V n) (a : Fin (n+1) → A.Carrier) :
    -B ρ f a =
      (∑ i : Fin n, altSign K V (i.val+1) (f (mulAt (A := A) i a))) +
        altSign K V (n+1) (f (initVec a) * ρ.act (a (Fin.last n))) := by
  have sn (k : ℕ) (T : LinEnd K V) : altSign K V (k+1) T = -altSign K V k T := rfl
  induction n with
  | zero =>
    rw [B, Subsingleton.elim (initVec a) Fin.elim0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  | succ n ih =>
    rw [B, Fin.sum_univ_succ, mulZero, initC]
    have h := ih (cut f (a 0)) (tailVec a)
    simp only [Fin.val_succ, Fin.val_zero, mulSucc]
    have hn (k : ℕ) (T : LinEnd K V) :
        altSign K V (k+1+1) T = -altSign K V (k+1) T := sn _ _
    simp only [hn, Finset.sum_neg_distrib]
    rw [neg_sub, ← neg_neg (B ρ (cut f (a 0)) (tailVec a)), h]
    change -(_ + _) - _ = -shift f (a 0) (tailVec a) + -(∑ i : Fin n,
      altSign K V (i.val+1) (cut f (a 0) (mulAt (A := A) i (tailVec a)))) +
      -altSign K V (n+1) (cut f (a 0) (initVec (tailVec a)) * ρ.act (tailVec a (Fin.last n)))
    abel

lemma diff (f : HochCochain K A V n) (a : Fin (n+1) → A.Carrier) :
    hochDiffFn K A V ρ f a = D ρ f.fn a := by
  unfold hochDiffFn D
  rw [lsum, Pi.sub_apply, sub_eq_add_neg, negB, ← add_assoc]
  rfl

def Lin (F : A.Carrier → LinEnd K V) : Prop :=
  (∀ x y, F (A.add x y) = F x + F y) ∧
  ∀ c x, F (A.smul c x) = ρ.act (A.smul c A.one) * F x

def Good (f : Raw A V n) : Prop :=
  ∀ a i, Lin ρ (fun x => f (updAt a i x))

lemma good (f : HochCochain K A V n) : Good ρ f.fn := by
  intro a i
  refine ⟨f.map_add_at a i, fun c x => extE fun v => ?_⟩
  exact (f.map_smul_at a i c x v).trans (scalar ρ c _).symm

def pack (f : Raw A V n) (h : Good ρ f) : HochCochain K A V n where
  fn := f
  map_add_at a i := (h a i).1
  map_smul_at a i c x v := by
    have e : f (updAt a i (A.smul c x)) = _ := (h a i).2 c x
    rw [e]
    exact scalar ρ c _

lemma linAct : Lin ρ ρ.act :=
  ⟨ρ.map_add, fun c x => extE fun v => (ρ.map_smul c x v).trans (scalar ρ c _).symm⟩

variable {ρ}

lemma Lin.left {F : A.Carrier → LinEnd K V} (h : Lin ρ F) (T : LinEnd K V) :
    Lin ρ (fun x => T * F x) := by
  constructor
  · intro x y; dsimp only; rw [h.1, mul_add]
  · intro c x; dsimp only; rw [h.2, ← mul_assoc, center, mul_assoc]

lemma Lin.right {F : A.Carrier → LinEnd K V} (h : Lin ρ F) (T : LinEnd K V) :
    Lin ρ (fun x => F x * T) := by
  constructor
  · intro x y; dsimp only; rw [h.1, add_mul]
  · intro c x; dsimp only; rw [h.2, mul_assoc]

lemma Lin.sub {F G : A.Carrier → LinEnd K V} (h : Lin ρ F) (k : Lin ρ G) :
    Lin ρ (fun x => F x - G x) := by
  constructor
  · intro x y; dsimp only; rw [h.1, k.1]; abel
  · intro c x; dsimp only; rw [h.2, k.2, mul_sub]

lemma Good.sub {f g : Raw A V n} (h : Good ρ f) (k : Good ρ g) :
    Good ρ (f-g) := fun a i => (h a i).sub (k a i)

lemma goodSum {m : ℕ} (f : Fin m → Raw A V n) (h : ∀ i, Good ρ (f i)) :
    Good ρ (fun a => ∑ i, f i a) := by
  intro a i
  constructor
  · intro x y
    dsimp only
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (h j a i).1 x y
  · intro c x
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (h j a i).2 c x

lemma upd0 (a : Fin (n+1) → A.Carrier) (x : A.Carrier) :
    updAt a 0 x = Fin.cons x (tailVec a) := by
  funext j
  cases j using Fin.cases <;> simp [updAt, tailVec]

lemma updS (a : Fin (n+1) → A.Carrier) (i : Fin n) (x : A.Carrier) :
    updAt a i.succ x = Fin.cons (a 0) (updAt (tailVec a) i x) := by
  funext j
  cases j using Fin.cases <;> simp [updAt, tailVec, Ne.symm (Fin.succ_ne_zero i)]

lemma Good.head {f : Raw A V (n+1)} (h : Good ρ f) (a : Fin n → A.Carrier) :
    Lin ρ (fun x => cut f x a) := by
  simpa only [upd0, tailC, cut] using h (Fin.cons A.one a) 0

lemma Good.slice {f : Raw A V (n+1)} (h : Good ρ f) (x : A.Carrier) :
    Good ρ (cut f x) := by
  intro a i
  simpa only [updS, tailC, Fin.cons_zero, cut] using h (Fin.cons x a) i.succ

lemma build {f : Raw A V (n+1)}
    (h : ∀ a, Lin ρ (fun x => cut f x a))
    (k : ∀ x, Good ρ (cut f x)) : Good ρ f := by
  intro a i
  cases i using Fin.cases with
  | zero => simp only [upd0]; exact h _
  | succ i => simp only [updS]; exact k _ _ _

lemma Good.sh {f : Raw A V (n+1)} (h : Good ρ f) (x : A.Carrier) :
    Good ρ (shift f x) := by
  apply build
  · intro a
    simp only [cut, shift, Fin.cons_zero, tailC]
    constructor
    · intro y z; dsimp only; rw [A.left_distrib]; exact (h.head a).1 _ _
    · intro c y; dsimp only; rw [← A.mul_smul_comm]; exact (h.head a).2 _ _
  · intro y
    exact h.slice (A.mul x y)

variable (ρ)

def bAdd (n : ℕ) : Raw A V n →+ Raw A V (n+1) :=
  AddMonoidHom.mk' (B ρ) (fun f g => by
    apply sub_eq_iff_eq_add'.mp
    rw [← Bsub, add_sub_cancel_left])

lemma goodB {f : Raw A V n} (h : Good ρ f) : Good ρ (B ρ f) := by
  induction n with
  | zero =>
    apply build
    · intro a
      simp only [cut, B, Fin.cons_zero]
      exact (linAct ρ).left _
    · intro x a i; exact Fin.elim0 i
  | succ n ih =>
    apply build
    · intro a
      simp only [cutB, Pi.sub_apply]
      apply Lin.sub
      · unfold shift
        constructor
        · intro x y; dsimp only; rw [A.right_distrib]; exact (h.head _).1 _ _
        · intro c x; dsimp only; rw [← A.smul_mul_assoc]; exact (h.head _).2 _ _
      · constructor
        · intro x y
          have e : cut f (A.add x y) = cut f x + cut f y :=
            funext fun a => (h.head a).1 x y
          dsimp only
          rw [e]
          exact congrFun (map_add (bAdd ρ n) (cut f x) (cut f y)) a
        · intro c x
          have e : cut f (A.smul c x) = fun a => ρ.act (A.smul c A.one) * cut f x a :=
            funext fun a => (h.head a).2 c x
          dsimp only
          rw [e, Bmul]
    · intro x
      rw [cutB]
      exact (h.sh x).sub (ih (h.slice x))

def delta (f : HochCochain K A V n) : HochCochain K A V (n+1) :=
  pack ρ (D ρ f.fn) (by
    apply Good.sub _ (goodB ρ (good ρ f))
    apply build
    · intro a
      simp only [cut, L, Fin.cons_zero, tailC]
      exact (linAct ρ).right _
    · intro x
      exact fun a i => (good ρ f a i).left (ρ.act x))

lemma barInv (f : HochCochain K A V n) :
    barToHoch K A V ρ (hochToBar K A V ρ f) = f := by
  cases f
  simp only [barToHoch, hochToBar, ρ.map_one, linId]

lemma hochInv (ψ : BarHom K A V ρ n) :
    hochToBar K A V ρ (barToHoch K A V ρ ψ) = ψ := by
  have he (x : A.Carrier) (a : Fin n → A.Carrier) (v : V.Carrier) :
      (ρ.act x).toFun (ψ.eval A.one a v) = ψ.eval x a v := by
    rw [← ψ.left_equiv, A.mul_one]
  cases ψ
  simp only [hochToBar, barToHoch, BarHom.mk.injEq]
  exact funext fun x => funext fun a => funext fun v => he x a v

lemma altEval (T U : LinEnd K V) (v : V.Carrier) (k : ℕ) :
    altSignV K V k (T.toFun (U.toFun v)) = T.toFun ((altSign K V k U).toFun v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altSignV, ih, altSign]
    exact congrArg (fun S : LinEnd K V => S.toFun v) (mul_neg T (altSign K V k U)).symm

lemma sumEval (T : LinEnd K V) (F : Fin n → LinEnd K V) (v : V.Carrier) :
    modSum K V (fun i => T.toFun ((F i).toFun v)) = T.toFun ((linSum K V F).toFun v) := by
  induction n with
  | zero => exact congrArg (fun S : LinEnd K V => S.toFun v) (mul_zero T).symm
  | succ n ih =>
    rw [modSum, linSum, ih (fun i => F i.castSucc)]
    exact (T.map_add _ _).symm

lemma altComp (T U : LinEnd K V) (k : ℕ) :
    altSign K V k (linComp K V T U) = linComp K V (altSign K V k T) U := by
  induction k with
  | zero => rfl
  | succ k ih => rw [altSign, ih]; rfl

lemma barDiff (f : HochCochain K A V n) (x : A.Carrier) (a : Fin (n+1) → A.Carrier)
    (v : V.Carrier) :
    barDiffEval K A V ρ (hochToBar K A V ρ f) x a v =
      (ρ.act x).toFun ((hochDiffFn K A V ρ f a).toFun v) := by
  simp only [barDiffEval, hochToBar, ρ.map_mul, altEval, hochDiffFn, linAdd, altComp,
    LinEnd.map_add]
  simp only [linComp]
  rw [sumEval _ (fun i : Fin n => altSign K V (i.val+1) (f.fn (mulAt (A := A) i a)))]

lemma sep (s : SepIdempotent K A) (f : HochCochain K A V (n+1))
    (h : IsHochCocycle K A V ρ f) : IsHochCoboundary K A V ρ f := by
  let F (i : Fin s.len) : Raw A V n := fun a => ρ.act (s.u i) * cut f.fn (s.v i) a
  have hf := good ρ f
  have hg : Good ρ (fun a => ∑ i, F i a) :=
    goodSum F fun i a j => (hf.slice (s.v i) a j).left (ρ.act (s.u i))
  refine ⟨pack ρ _ hg, fun a => ?_⟩
  let G (x y : A.Carrier) := ρ.act x * cut f.fn y (tailVec a)
  have hl (y) : Lin ρ (fun x => G x y) := (linAct ρ).right _
  have hr (x) : Lin ρ (G x) := (hf.head (tailVec a)).left _
  have hc := s.central V (a 0) G (fun x y z => (hl z).1 x y)
    (fun x => (hr x).1)
    (fun c x y w => (congrArg (fun T : LinEnd K V => T.toFun w)
      ((hl y).2 c x)).trans (scalar ρ c _))
    (fun c x y w => (congrArg (fun T : LinEnd K V => T.toFun w)
      ((hr x).2 c y)).trans (scalar ρ c _))
  rw [lsum, lsum] at hc
  have he (y : A.Carrier) :
      shift f.fn y a - B ρ (cut f.fn y) a = ρ.act y * f.fn a := by
    have e := h (Fin.cons y a)
    rw [diff, D, Pi.sub_apply, stepB, L] at e
    simp only [Fin.cons_zero, tailC] at e
    exact (sub_eq_zero.mp e).symm
  have hu := s.mul_sum_one V ρ
  rw [lsum] at hu
  change ∑ i, ρ.act (s.u i) * ρ.act (s.v i) = 1 at hu
  rw [diff]
  have hsum : (fun a => ∑ i, F i a) = ∑ i, F i := by funext t; rw [Finset.sum_apply]
  change D ρ (fun a => ∑ i, F i a) a = _
  unfold D L
  rw [Pi.sub_apply, hsum, Finset.sum_apply]
  change ρ.act (a 0) * (∑ i, F i (tailVec a)) - bAdd ρ n (∑ i, F i) a = f.fn a
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  have hx : (∑ i, ρ.act (a 0) * F i (tailVec a)) =
      ∑ i, G (A.mul (a 0) (s.u i)) (s.v i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold G F
    rw [ρ.map_mul, ← mul_assoc]; rfl
  rw [hx, hc, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, (ρ.act (s.u i) * ρ.act (s.v i)) * f.fn a := by
      apply Finset.sum_congr rfl
      intro i _
      change ρ.act (s.u i) * shift f.fn (s.v i) a - B ρ (F i) a = _
      unfold F
      rw [Bmul, ← mul_sub, he, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hu, one_mul]

abbrev OneC (A : KAlg K) (V : KMod K) := HochCochain K A V 1

def ev (f : OneC A V) (x : A.Carrier) := f.fn (fun _ => x)

lemma singleton (a : Fin 1 → A.Carrier) : a = fun _ => a 0 :=
  funext fun i => congrArg a (Subsingleton.elim i 0)

lemma evLin (f : OneC A V) : Lin ρ (ev f) := by
  have e : ev f = fun x => cut f.fn x Fin.elim0 := by
    funext x
    unfold ev cut
    rw [singleton (A := A) (Fin.cons x Fin.elim0), Fin.cons_zero]
  rw [e]
  exact (good ρ f).head _

def unary (F : A.Carrier → LinEnd K V) (h : Lin ρ F) : OneC A V :=
  pack ρ (fun a => F (a 0)) (by
    intro a i
    simp only [Subsingleton.elim i (0 : Fin 1), updAt, if_true]
    exact h)

def constant (A : KAlg K) (T : LinEnd K V) : HochCochain K A V 0 :=
  ⟨fun _ => T, fun _ i => i.elim0, fun _ i => i.elim0⟩

lemma d0 (T : HochCochain K A V 0) (a : Fin 1 → A.Carrier) :
    hochDiffFn K A V ρ T a = ρ.act (a 0) * T.fn Fin.elim0 - T.fn Fin.elim0 * ρ.act (a 0) := by
  rw [diff, D, Pi.sub_apply, L, B, Subsingleton.elim (tailVec a) Fin.elim0]

lemma d1 (f : OneC A V) (a : Fin 2 → A.Carrier) :
    hochDiffFn K A V ρ f a =
      ρ.act (a 0) * ev f (a 1) + ev f (a 0) * ρ.act (a 1) - ev f (A.mul (a 0) (a 1)) := by
  have e (b : Fin 1 → A.Carrier) : f.fn b = ev f (b 0) := congrArg f.fn (singleton b)
  rw [diff, D, Pi.sub_apply, L, stepB, shift, B]
  simp only [cut, e, Fin.cons_zero]
  change ρ.act (a 0) * ev f (a 1) - (ev f (A.mul (a 0) (a 1)) -
    ev f (a 0) * ρ.act (a 1)) = _
  abel

lemma cycle2 (f : HochCochain K A V 2) (F : A.Carrier → A.Carrier → LinEnd K V)
    (e : ∀ a, f.fn a = F (a 0) (a 1))
    (h : ∀ x y z, ρ.act x * F y z + F x (A.mul y z) =
      F (A.mul x y) z + F x y * ρ.act z) : IsHochCocycle K A V ρ f := by
  intro a
  rw [diff, D, Pi.sub_apply, L, stepB, shift, stepB, shift, B]
  simp only [cut, e]
  change ρ.act (a 0) * F (a 1) (a 2) - (F (A.mul (a 0) (a 1)) (a 2) -
    (F (a 0) (A.mul (a 1) (a 2)) - F (a 0) (a 1) * ρ.act (a 2))) = 0
  rw [sub_eq_zero, sub_sub_eq_add_sub, eq_sub_iff_add_eq]
  exact h _ _ _

lemma degree0 (T : HochCochain K A V 0) : IsHochCocycle K A V ρ T ↔
    ∀ x, ρ.act x * T.fn Fin.elim0 = T.fn Fin.elim0 * ρ.act x := by
  constructor
  · intro h x
    have e := h (fun _ => x)
    rw [d0] at e
    exact sub_eq_zero.mp e
  · intro h a
    rw [d0, h, sub_self]; rfl

lemma degree1 (f : OneC A V) : IsHochCocycle K A V ρ f ↔ IsFirstOrderDef K A V ρ f := by
  constructor
  · intro h x y
    have e := h ![x,y]
    rw [d1] at e
    exact (sub_eq_zero.mp e).symm
  · intro h a
    rw [d1]
    exact sub_eq_zero.mpr (h _ _).symm

lemma inner (f : OneC A V) : IsHochCoboundary K A V ρ f ↔
    ∃ T : LinEnd K V, ∀ x, ev f x = ρ.act x * T - T * ρ.act x := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.fn Fin.elim0, fun x => (hg (fun _ => x)).symm.trans (d0 ρ g _)⟩
  · rintro ⟨T,hT⟩
    refine ⟨constant A T, fun a => ?_⟩
    rw [d0, singleton a]
    exact (hT _).symm

lemma gauge (f g : OneC A V) : IsGaugeEquiv K A V ρ f g ↔
    ∃ d : OneC A V, (∀ a, d.fn a = linAdd K V (g.fn a) (linNeg K V (f.fn a))) ∧
      IsHochCoboundary K A V ρ d := by
  constructor
  · rintro ⟨T,hT⟩
    refine ⟨pack ρ _ ((good ρ g).sub (good ρ f)), fun _ => rfl, (inner ρ _).mpr ⟨T, ?_⟩⟩
    exact hT
  · rintro ⟨d,e,h⟩
    obtain ⟨T,hT⟩ := (inner ρ d).mp h
    exact ⟨T, fun x => (e (fun _ => x)).symm.trans (hT x)⟩

lemma splitting (f : OneC A V) : IsSplitSelfExt K A V ρ f ↔ IsHochCoboundary K A V ρ f := by
  rw [inner]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨-s, fun x => ?_⟩
    have e : ρ.act x * s + ev f x = s * ρ.act x := extE (h x)
    rw [mul_neg, neg_mul, neg_sub_neg]
    exact (eq_sub_iff_add_eq'.mpr e)
  · rintro ⟨T,h⟩
    refine ⟨-T, fun x v => ?_⟩
    have e : ρ.act x * -T + ev f x = -T * ρ.act x := by
      rw [h, mul_neg, neg_mul]; abel
    exact congrArg (fun U : LinEnd K V => U.toFun v) e

lemma deriv {f : OneC A V} (h : IsFirstOrderDef K A V ρ f) (x y : A.Carrier) :
    ev f (A.mul x y) = ρ.act x * ev f y + ev f x * ρ.act y := h x y

lemma gaugeObs (f g : OneC A V) (hf : IsFirstOrderDef K A V ρ f)
    (hg : IsFirstOrderDef K A V ρ g) (e : IsGaugeEquiv K A V ρ f g) :
    ∃ d : HochCochain K A V 2,
      (∀ a, d.fn a = ev g (a 0) * ev g (a 1) - ev f (a 0) * ev f (a 1)) ∧
      IsHochCoboundary K A V ρ d := by
  obtain ⟨T,hT⟩ := e
  have ht (x : A.Carrier) : ρ.act x * T - T * ρ.act x = ev g x - ev f x := (hT x).symm
  let u := unary ρ _ (((evLin ρ f).left T).sub ((evLin ρ g).right T))
  refine ⟨delta ρ u, fun a => ?_, u, diff ρ u⟩
  change D ρ u.fn a = _
  rw [← diff, d1]
  have hu (x) : ev u x = T * ev f x - ev g x * T := rfl
  rw [hu, hu, hu, deriv ρ hf, deriv ρ hg]
  generalize a 0 = x
  generalize a 1 = y
  calc
    _ = (ρ.act x * T - T * ρ.act x) * ev f y + ev g x * (ρ.act y * T - T * ρ.act y) := by
      noncomm_ring
    _ = _ := by rw [ht, ht]; noncomm_ring

lemma cup (f g : OneC A V) :
    Good ρ (n := 2) (fun a => ev f (a 0) * ev g (a 1)) := by
  apply build
  · intro a
    exact (evLin ρ f).right (ev g (a 0))
  · intro x
    apply build
    · intro a
      exact (evLin ρ g).left (ev f x)
    · intro y a i; exact i.elim0

lemma squareCycle (f : OneC A V) (hf : IsFirstOrderDef K A V ρ f) :
    IsHochCocycle K A V ρ (pack ρ _ (cup ρ f f)) := by
  apply cycle2 ρ _ (fun x y => ev f x * ev f y) (fun _ => rfl)
  intro x y z
  rw [deriv ρ hf, deriv ρ hf]
  noncomm_ring

open PowerSeries

lemma productCoeff {R : Type} [Ring R] (p q : PowerSeries R) (k : ℕ) :
    coeff k (p*q) = ∑ i : Fin (k+1), coeff i.val p * coeff (k-i.val) q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

variable {m : ℕ} (s : Fin (m+1) → OneC A V)

def series (x : A.Carrier) : PowerSeries (LinEnd K V) :=
  PowerSeries.mk fun i => if h : i < m+1 then ev (s ⟨i,h⟩) x else 0

lemma sc (x : A.Carrier) (i : ℕ) (h : i < m+1) :
    coeff i (series s x) = ev (s ⟨i,h⟩) x := by
  rw [series, coeff_mk, dif_pos h]

lemma st (x : A.Carrier) : coeff (m+1) (series s x) = 0 := by
  rw [series, coeff_mk, dif_neg (lt_irrefl _)]

lemma order (t : Fin (m+1) → OneC A V) :
    IsOrderMDef K A V ρ m t ↔
      (∀ x, ev (t 0) x = ρ.act x) ∧
      ∀ (i : ℕ) (hi : i < m+1), ∀ x y, coeff i (series t x * series t y) =
        ev (t ⟨i,hi⟩) (A.mul x y) := by
  have e (k : Fin (m+1)) (x y : A.Carrier) :
      coeff k.val (series t x * series t y) =
      linSum K V (fun j : Fin (k.val+1) =>
        ev (t ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) x * ev (t ⟨k.val-j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) y) := by
    rw [productCoeff, lsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sc _ _ _ (by omega), sc _ _ _ (by omega)]
  constructor
  · intro h
    exact ⟨h.1, fun i hi x y => (e ⟨i,hi⟩ x y).trans (h.2 ⟨i,hi⟩ x y).symm⟩
  · intro h
    exact ⟨h.1, fun k x y => (h.2 k.val k.isLt x y).symm.trans (e k x y)⟩

def obs (x y : A.Carrier) :=
  ∑ j : Fin m, ev (s ⟨j.val+1, by omega⟩) x * ev (s ⟨m-j.val, by omega⟩) y

lemma top (h : IsOrderMDef K A V ρ m s) (x y : A.Carrier)
    (p q : PowerSeries (LinEnd K V))
    (hp : ∀ i (hi : i < m+1), coeff i p = ev (s ⟨i,hi⟩) x)
    (hq : ∀ i (hi : i < m+1), coeff i q = ev (s ⟨i,hi⟩) y) :
    coeff (m+1) (p*q) = ρ.act x * coeff (m+1) q + obs s x y + coeff (m+1) p * ρ.act y := by
  have p0 : coeff 0 p = ρ.act x := (hp 0 (by omega)).trans (h.1 _)
  have q0 : coeff 0 q = ρ.act y := (hq 0 (by omega)).trans (h.1 _)
  rw [productCoeff, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last, Fin.val_succ, Nat.sub_zero,
    Nat.sub_self, Nat.succ_sub_succ_eq_sub, p0, q0]
  unfold obs
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [hp _ (by omega), hq _ (by omega)]

lemma obCycle (h : IsOrderMDef K A V ρ m s) (x y z : A.Carrier) :
    ρ.act x * obs s y z + obs s x (A.mul y z) =
      obs s (A.mul x y) z + obs s x y * ρ.act z := by
  have h' := ((order ρ s).mp h).2
  have e := congrArg (coeff (m+1)) (mul_assoc (series s x) (series s y) (series s z))
  rw [top ρ s h (A.mul x y) z _ _ (fun i hi => h' i hi _ _) (sc s z),
      top ρ s h x (A.mul y z) _ _ (sc s x) (fun i hi => h' i hi _ _),
      top ρ s h x y _ _ (sc s x) (sc s y), top ρ s h y z _ _ (sc s y) (sc s z)] at e
  simpa only [st, mul_zero, zero_mul, zero_add, add_zero] using e.symm

lemma liftEq (h : IsOrderMDef K A V ρ m s) (t : Fin (m+2) → OneC A V)
    (ht : ∀ i, t i.castSucc = s i) :
    IsOrderMDef K A V ρ (m+1) t ↔
      ∀ x y, ρ.act x * ev (t (Fin.last _)) y + obs s x y +
        ev (t (Fin.last _)) x * ρ.act y = ev (t (Fin.last _)) (A.mul x y) := by
  have e (x : A.Carrier) (i : ℕ) (hi : i < m+1) :
      coeff i (series t x) = ev (s ⟨i,hi⟩) x := by
    rw [sc _ _ _ (by omega), ← ht]; rfl
  have el (x : A.Carrier) :
      coeff (m+1) (series t x) = ev (t (Fin.last _)) x := sc _ _ _ (by omega)
  have et (x y : A.Carrier) := top ρ s h x y _ _ (e x) (e y)
  simp only [el] at et
  rw [order]
  constructor
  · intro a x y
    rw [← et]
    exact a.2 _ (by omega) x y
  · intro a
    refine ⟨fun x => ?_, fun i hi x y => ?_⟩
    · exact (congrArg (fun u => ev u x) (ht 0)).trans (h.1 x)
    · by_cases hi' : i < m+1
      · have hk : coeff i (series t x * series t y) = coeff i (series s x * series s y) := by
          rw [productCoeff, productCoeff]
          apply Finset.sum_congr rfl
          intro j _
          rw [e x _ (by omega), e y _ (by omega), sc _ _ _ (by omega), sc _ _ _ (by omega)]
        rw [hk, ((order ρ s).mp h).2 i hi', ← ht]
        rfl
      · have : i = m+1 := by omega
        subst i
        exact (et x y).trans (a x y)

def minus (f : OneC A V) : OneC A V :=
  unary ρ (fun x => -ev f x) (by
    constructor
    · intro x y
      dsimp only
      rw [(evLin ρ f).1, neg_add]
    · intro c x
      dsimp only
      rw [(evLin ρ f).2, mul_neg])

lemma liftIff (h : IsOrderMDef K A V ρ m s) (b : HochCochain K A V 2)
    (hb : ∀ a, b.fn a = obs s (a 0) (a 1)) :
    (∃ t : Fin (m+2) → OneC A V, IsOrderMDef K A V ρ (m+1) t ∧
      ∀ i : Fin (m+1), t i.castSucc = s i) ↔ IsHochCoboundary K A V ρ b := by
  have en (f : OneC A V) (x) : ev (minus ρ f) x = -ev f x := rfl
  constructor
  · rintro ⟨t,hd,ht⟩
    refine ⟨minus ρ (t (Fin.last _)), fun a => ?_⟩
    rw [d1, hb, en, en, en, ← (liftEq ρ s h t ht).mp hd, mul_neg, neg_mul]
    abel
  · rintro ⟨f,hf⟩
    let t : Fin (m+2) → OneC A V := Fin.snoc s (minus ρ f)
    have ht (i : Fin (m+1)) : t i.castSucc = s i := by simp [t]
    refine ⟨t, (liftEq ρ s h t ht).mpr ?_, ht⟩
    intro x y
    have e : ρ.act x * ev f y + ev f x * ρ.act y - ev f (A.mul x y) = obs s x y :=
      (d1 ρ f ![x,y]).symm.trans ((hf _).trans (hb _))
    have et : t (Fin.last _) = minus ρ f := by simp [t]
    rw [et, en, en, en, ← e, mul_neg, neg_mul]
    abel

def obstruction : HochCochain K A V 2 :=
  pack ρ (fun a => obs s (a 0) (a 1))
    (goodSum (fun j : Fin m => fun a =>
      ev (s ⟨j.val+1, Nat.succ_lt_succ j.isLt⟩) (a 0) *
      ev (s ⟨m-j.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) (a 1))
      (fun _ => cup ρ _ _))

section Dual

variable (R : CRing)

def tangent (x : (dualNumAlg R).Carrier) : LinEnd R (selfMod R) :=
  (dualNumAugRep R).act (x.2, R.zero)

lemma tangentLin : Lin (dualNumAugRep R) (tangent R) := by
  constructor
  · intro x y
    have e : ((dualNumAlg R).add (x.2, R.zero) (y.2, R.zero)) =
        (R.add x.2 y.2, R.zero) := Prod.ext rfl (R.zero_add _)
    exact (congrArg (dualNumAugRep R).act e.symm).trans ((dualNumAugRep R).map_add _ _)
  · intro c x
    apply extE
    intro v
    change R.mul (R.mul c x.2) v = R.mul (R.mul c R.one) (R.mul x.2 v)
    rw [R.mul_comm c R.one, R.one_mul]
    exact R.mul_assoc _ _ _

def tang := unary (dualNumAugRep R) _ (tangentLin R)

lemma tangDer : IsFirstOrderDef R (dualNumAlg R) (selfMod R) (dualNumAugRep R) (tang R) := by
  intro x y
  apply extE
  intro v
  change R.mul (R.add (R.mul x.1 y.2) (R.mul x.2 y.1)) v =
    R.add (R.mul x.1 (R.mul y.2 v)) (R.mul x.2 (R.mul y.1 v))
  change R.Carrier × R.Carrier at x y
  change R.Carrier at v
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm, R.left_distrib, R.mul_comm v, R.mul_comm v]

def eps : (dualNumAlg R).Carrier := (R.zero, R.one)

lemma augZero : (dualNumAugRep R).act (eps R) = 0 := by
  apply extE
  intro v
  change R.Carrier at v
  exact zero_mul (v : R.Carrier)

lemma tangOne : ev (tang R) (eps R) = 1 := (dualNumAugRep R).map_one

lemma unitNe (ne : R.one ≠ R.zero) : (1 : LinEnd R (selfMod R)) ≠ 0 :=
  fun h => ne (congrArg (fun T : LinEnd R (selfMod R) => T.toFun R.one) h)

lemma tangNon (ne : R.one ≠ R.zero) :
    ¬ IsHochCoboundary R (dualNumAlg R) (selfMod R) (dualNumAugRep R) (tang R) := by
  intro h
  obtain ⟨T,hT⟩ := (inner _ _).mp h
  have e := hT (eps R)
  rw [tangOne, augZero, zero_mul, mul_zero, sub_zero] at e
  exact unitNe R ne e

lemma sqNon (ne : R.one ≠ R.zero) :
    ¬ IsHochCoboundary R (dualNumAlg R) (selfMod R) (dualNumAugRep R)
      (pack _ _ (cup (dualNumAugRep R) (tang R) (tang R))) := by
  rintro ⟨f,h⟩
  let A := dualNumAlg R
  have e : A.mul (eps R) (eps R) = A.zero := by
    change ((0 : R.Carrier) * 0, (0 : R.Carrier) * 1 + 1 * 0) = (0,0)
    simp
  have hz : ev f A.zero = 0 := by
    have he := (evLin (dualNumAugRep R) f).1 A.zero A.zero
    rw [A.zero_add] at he
    exact (add_left_cancel (a := ev f A.zero) ((add_zero _).trans he)).symm
  have he := (d1 (dualNumAugRep R) f ![eps R,eps R]).symm.trans (h _)
  change (dualNumAugRep R).act (eps R) * ev f (eps R) +
    ev f (eps R) * (dualNumAugRep R).act (eps R) - ev f (A.mul (eps R) (eps R)) =
    ev (tang R) (eps R) * ev (tang R) (eps R) at he
  rw [e, hz, augZero, tangOne, one_mul, zero_mul, mul_zero, add_zero, sub_zero] at he
  exact unitNe R ne he.symm

end Dual

end HochProof

open HochProof

theorem OMA.solution : type_of% @OMA.S_mo_108790.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K A V ρ n
    refine ⟨?_, barInv ρ, hochInv ρ, barDiff ρ⟩
    intro f
    refine ⟨delta ρ f, fun a => (HochProof.diff ρ f a).symm, fun a => ?_⟩
    rw [HochProof.diff]
    exact congrFun (DD ρ f.fn) a
  · intro K A V ρ T
    exact degree0 ρ T
  · intro K A V ρ f
    exact ⟨degree1 ρ f, gauge ρ f, splitting ρ f⟩
  · intro K A V ρ m s h
    refine ⟨obstruction ρ s, ?_, cycle2 ρ _ (obs s) (fun _ => rfl) (obCycle ρ s h),
      liftIff ρ s h _ (fun _ => rfl)⟩
    intro a
    unfold obsFn
    rw [lsum]
    rfl
  · intro K A V ρ f g
    exact gaugeObs ρ f g
  · intro K A V ρ s n f
    exact HochProof.sep ρ s f
  · intro K ne
    exact ⟨tang K, tangDer K, tangNon K ne,
      pack _ _ (cup (dualNumAugRep K) (tang K) (tang K)), fun _ => rfl,
      squareCycle (dualNumAugRep K) (tang K) (tangDer K), sqNon K ne⟩
