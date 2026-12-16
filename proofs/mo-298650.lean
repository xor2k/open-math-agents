import OMAStatements.S_mo_298650
import Mathlib
open OMA.S_mo_298650 Polynomial
noncomputable section
namespace Aux
variable {K : Type} (F : BaseField K)
def fieldOf : Field K := by
  classical
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  letI : Inv K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  exact Field.ofMinimalAxioms K F.add_assoc F.zero_add F.neg_add_cancel
    F.mul_assoc F.mul_comm F.one_mul
    (by intro a h; change F.mul a (if a = F.zero then _ else _) = _
        change a ≠ F.zero at h; rw [if_neg h]; exact F.mul_inv_cancel a h)
    (if_pos rfl) F.mul_add ⟨_, _, F.one_ne_zero⟩

variable [Field K]
class OK : Prop where
  z : F.zero = 0
  o : F.one = 1
  a : F.add = (· + ·)
  m : F.mul = (· * ·)
  n : F.neg = Neg.neg
variable [OK F]
open OK
def pol : List K → K[X]
  | [] => 0
  | b :: p => C b + X * pol p
lemma pc (p : List K) (i : ℕ) : polyCoeff F p i = (pol p).coeff i := by
  induction p generalizing i with
  | nil => simp [polyCoeff, pol, z]
  | cons b p ih => cases i <;> simp [polyCoeff, pol, coeff_X_mul, ih]
lemma pa (p q : List K) : pol (polyAddRaw F p q) = pol p + pol q := by
  induction p generalizing q with
  | nil => simp [polyAddRaw, pol]
  | cons b p ih =>
    cases q <;> simp [polyAddRaw, pol, a, ih] <;> ring
lemma pn (p : List K) : pol (polyNegRaw F p) = -pol p := by
  unfold polyNegRaw
  induction p <;> simp_all [pol, n] <;> ring
lemma ps (b : K) (p : List K) : pol (polySmulRaw F b p) = C b * pol p := by
  unfold polySmulRaw
  induction p <;> simp_all [pol, m] <;> ring
lemma pm (p q : List K) : pol (polyMulRaw F p q) = pol p * pol q := by
  induction p <;> simp_all [polyMulRaw, pol, pa, ps, z] <;> ring
lemma nc (k : ℕ) : natCast F k = k := by
  induction k <;> simp_all [natCast, z, a, o]
lemma pd (p : List K) : pol (polyDerivRaw F p) = derivative (pol p) := by
  have aux (q : List K) (k i : ℕ) :
      (pol (polyDerivAux F k q)).coeff i = (pol q).coeff i * (k + (i : K)) := by
    induction q generalizing k i with
    | nil => simp [polyDerivAux, pol]
    | cons b q ih =>
      cases i <;> simp [polyDerivAux, pol, coeff_X_mul, ih, m, nc] <;> ring <;> simp
  cases p with
  | nil => simp [polyDerivRaw, pol]
  | cons b p =>
    ext i
    rw [coeff_derivative, polyDerivRaw, aux]
    simp [pol, coeff_X_mul, add_comm]
def pv : Poly F → K[X] := Quot.lift pol (by
  intro p q h
  ext i
  exact (pc F p i).symm.trans ((h i).trans (pc F q i)))
lemma pi' : Function.Injective (pv F) := by
  intro x y
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q =>
      intro h
      change pol p = pol q at h
      exact Quot.sound fun i => by rw [pc, pc, h]

section Eval
variable {A : Type} [Ring A] (f : K[X] →+* A) (t : A)
def ev : List (List K) → A
  | [] => 0
  | b :: p => f (pol b) + ev p * t
lemma ea (p q : List (List K)) :
    ev f t (weylAddRaw F p q) = ev f t p + ev f t q := by
  induction p generalizing q with
  | nil => simp [weylAddRaw, ev]
  | cons b p ih =>
    cases q <;> simp [weylAddRaw, ev, pa, ih, add_mul] <;> abel
lemma em (b : List K) (q : List (List K)) :
    ev f t (weylMulPolyRaw F b q) = f (pol b) * ev f t q := by
  unfold weylMulPolyRaw
  induction q <;> simp_all [ev, pm, mul_add, mul_assoc]
lemma ed (ht : ∀ b : List K, t * f (pol b) = f (derivative (pol b)) + f (pol b) * t)
    (q : List (List K)) : ev f t (weylMulDLeftRaw F q) = t * ev f t q := by
  simp only [weylMulDLeftRaw, ea, ev, pol, map_zero, zero_add]
  induction q with
  | nil => simp [ev]
  | cons b q ih =>
    simp only [List.map_cons, ev, pd, mul_add, ht, add_mul]
    rw [← mul_assoc t, ← ih, add_mul]
    abel
lemma eprod (ht : ∀ b : List K, t * f (pol b) = f (derivative (pol b)) + f (pol b) * t)
    (p q : List (List K)) :
    ev f t (weylMulRaw F p q) = ev f t p * ev f t q := by
  induction p generalizing q <;> simp_all [weylMulRaw, ev, ea, em, ed F f t ht, add_mul, mul_assoc]

def row : List (List K) → ℕ → K[X]
  | [], _ => 0
  | b :: _, 0 => pol b
  | _ :: p, j+1 => row p j
lemma wc (p : List (List K)) (j i : ℕ) :
    weylCoeff F p j i = (row p j).coeff i := by
  induction p generalizing j with
  | nil => simp [weylCoeff, row, z]
  | cons b p ih => cases j <;> simp [weylCoeff, row, pc, ih]
lemma er (p q : List (List K)) (h : ∀ j, row p j = row q j) :
    ev f t p = ev f t q := by
  have ez (l : List (List K)) (u : ∀ j, row l j = 0) : ev f t l = 0 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have hb : pol b = 0 := u 0
      simp [ev, hb, ih (fun j => u (j+1))]
  induction p generalizing q with
  | nil => exact (ez q fun j => (h j).symm).symm
  | cons b p ih =>
    cases q with
    | nil => exact ez _ h
    | cons d q =>
      have hb : pol b = pol d := h 0
      rw [ev, ev, hb, ih q (fun j => h (j+1))]
def E : Weyl1 F → A := Quot.lift (ev f t) (by
  intro p q h
  apply er
  intro j
  ext i
  simpa only [wc] using h j i)
end Eval

abbrev S (K : Type) [Field K] := ℕ → K[X]
def shift (x : S K) : S K
  | 0 => 0
  | j+1 => x j
def rf : K[X] →+* AddMonoid.End (S K) where
  toFun b := ⟨⟨fun x j => b * x j, by ext1; simp⟩, by intros; ext1; simp [mul_add]⟩
  map_zero' := by ext x j : 2; simp; rfl
  map_one' := by ext x j : 2; simp; rfl
  map_add' := by intros; ext x j : 2; simp [add_mul]; rfl
  map_mul' := by intros; ext x j : 2; simp [mul_assoc]; rfl
def rt : AddMonoid.End (S K) where
  toFun x j := derivative (x j) + shift x j
  map_zero' := by funext j; cases j <;> simp [shift]
  map_add' := by intros; funext j; cases j <;> simp [shift] <;> abel
lemma rh (b : List K) :
    rt * rf (pol b) = rf (derivative (pol b)) + rf (pol b) * rt := by
  apply AddMonoidHom.ext
  intro x
  funext j
  change derivative (pol b * x j) + shift (fun i => pol b * x i) j =
    derivative (pol b) * x j + pol b * (derivative (x j) + shift x j)
  cases j <;> simp [shift, derivative_mul, mul_add, add_assoc]
def unitS : S K
  | 0 => 1
  | _+1 => 0
lemma evalCons (b : List K) (p : List (List K)) (x : S K) :
    ev rf rt (b::p) x = (fun j => pol b * x j) + ev rf rt p (rt x) := rfl
lemma sh (p : List (List K)) (x : S K) :
    ev rf rt p (shift x) = shift (ev rf rt p x) := by
  induction p generalizing x with
  | nil => funext j; cases j <;> simp [ev, shift]
  | cons b p ih =>
    have h : rt (shift x) = shift (rt x) := by
      funext j
      change derivative (shift x j) + shift (shift x) j = _
      cases j <;> simp [shift] <;> rfl
    rw [evalCons, h, ih]
    funext j
    cases j <;> simp [shift, evalCons]
lemma reg (p : List (List K)) (j : ℕ) :
    ev rf rt p unitS j = row p j := by
  induction p generalizing j with
  | nil => rfl
  | cons b p ih =>
    have h : rt (unitS (K := K)) = shift unitS := by
      funext i
      change derivative (unitS i) + shift unitS i = (shift unitS i : K[X])
      cases i <;> simp [unitS]
    rw [evalCons, h, sh]
    change pol b * unitS j + shift (ev rf rt p unitS) j = _
    cases j <;> simp [unitS, shift, row, ih]
abbrev W := E F rf rt
lemma wi : Function.Injective (W F) := by
  intro x y
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q =>
      intro h
      apply Quot.sound
      intro j i
      rw [wc, wc, ← reg, ← reg]
      change ev rf rt p = ev rf rt q at h
      rw [h]

abbrev w (p : List (List K)) : Weyl1 F := Quot.mk _ p
abbrev v (p : List K) : Poly F := Quot.mk _ p
lemma ew {A : Type} [Ring A] (f : K[X] →+* A) (t : A) (p : List (List K)) :
    E F f t (w F p) = ev f t p := rfl
lemma ww (p : List (List K)) : W F (w F p) = ev rf rt p := rfl
lemma vv (p : List K) : pv F (v F p) = pol p := rfl
def lift2 {B L : Type} (r : B → B → Prop) (g : Quot r → L) (ig : Function.Injective g)
    (u : B → B → B) (op : L → L → L)
    (h : ∀ p q, g (Quot.mk r (u p q)) = op (g (Quot.mk r p)) (g (Quot.mk r q))) :
    Quot r → Quot r → Quot r :=
  Quot.lift (fun p => Quot.lift (fun q => Quot.mk r (u p q)) (by
    intro x y e
    apply ig
    rw [h, h, Quot.sound e])) (by
      intro x y e
      funext q
      induction q using Quot.inductionOn with | _ b =>
        change Quot.mk r (u x b) = Quot.mk r (u y b)
        apply ig
        rw [h, h, Quot.sound e])
def wa : Weyl1 F → Weyl1 F → Weyl1 F := lift2 (WeylEq F) (W F) (wi F) (weylAddRaw F) (· + ·) (ea F rf rt)
def wm : Weyl1 F → Weyl1 F → Weyl1 F := lift2 (WeylEq F) (W F) (wi F) (weylMulRaw F) (· * ·) (eprod F rf rt rh)
def va : Poly F → Poly F → Poly F := lift2 (PolyEq F) (pv F) (pi' F) (polyAddRaw F) (· + ·) (pa F)
lemma WA (x y : Weyl1 F) : W F (wa F x y) = W F x + W F y := by
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q => exact ea F rf rt p q
lemma WM (x y : Weyl1 F) : W F (wm F x y) = W F x * W F y := by
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q => exact eprod F rf rt rh p q
lemma VA (x y : Poly F) : pv F (va F x y) = pv F x + pv F y := by
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q => exact pa F p q
def gen := w F [[], [F.one]]
def un := w F [[F.one]]
lemma WG : W F (gen F) = rt := by simp [gen, ww, ev, pol, o]
lemma WU : W F (un F) = 1 := by simp [un, ww, ev, pol, o]
def wn (x : Weyl1 F) : Weyl1 F := wm F (w F [[F.neg F.one]]) x
lemma WN (x : Weyl1 F) : W F (wn F x) = -W F x := by
  simp [wn, WM, ww, ev, pol, n, o]
  exact neg_one_mul (W F x)
def vn : Poly F → Poly F := Quot.lift (fun p => v F (polyNegRaw F p)) (by
  intro p q h
  apply pi' F
  have e := congrArg (pv F) (Quot.sound h : v F p = v F q)
  rw [vv, vv] at e
  rw [vv, vv, pn, pn, e])
lemma VN (x : Poly F) : pv F (vn F x) = -pv F x := by
  induction x using Quot.inductionOn with | _ p => exact pn F p
def R : AssocRing (Weyl1 F) := by
  refine ⟨w F [], un F, wa F, wn F, wm F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> apply wi F <;> simp only [WA, WN, WM, WU, ww, ev] <;> simp [add_assoc, add_comm, add_left_comm,
      mul_assoc, mul_add, add_mul]

section
variable {A : Type} [Ring A] (f : K[X] →+* A) (t : A)
lemma EA (x y : Weyl1 F) : E F f t (wa F x y) = E F f t x + E F f t y := by
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q => exact ea F f t p q
lemma EM (ht : ∀ b : List K, t * f (pol b) = f (derivative (pol b)) + f (pol b) * t)
    (x y : Weyl1 F) : E F f t (wm F x y) = E F f t x * E F f t y := by
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q => exact eprod F f t ht p q
lemma EU : E F f t (un F) = 1 := by simp [un, ew, ev, pol, o]
lemma EG : E F f t (gen F) = t := by simp [gen, ew, ev, pol, o]
end
open MulOpposite
abbrev EndP (K : Type) [Field K] := Module.End K K[X]
def ofn : K[X] →+* (EndP K)ᵐᵒᵖ where
  toFun p := op (LinearMap.mul K K[X] p)
  map_zero' := by simp
  map_one' := by apply unop_injective; apply LinearMap.ext; intro x; simp
  map_add' := by intros; simp
  map_mul' := by intros; apply unop_injective; apply LinearMap.ext; intro x; simp; ring
def ot : (EndP K)ᵐᵒᵖ := op (-derivative)
lemma oh (b : List K) :
    ot * ofn (pol b) = ofn (derivative (pol b)) + ofn (pol b) * ot := by
  apply unop_injective
  apply LinearMap.ext
  intro x
  change pol b * (-derivative x) = derivative (pol b) * x + -derivative (pol b * x)
  rw [derivative_mul]
  ring
def aug : Weyl1 F → Poly F := Quot.lift (fun p => v F (spencerAugRaw F p)) (by
  have H (p : List (List K)) : pol (spencerAugRaw F p) = (ev ofn ot p).unop 1 := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      rw [spencerAugRaw, pa, pn, pd, ih]
      change _ = pol b * 1 + -derivative ((ev ofn ot p).unop 1)
      rw [mul_one]
  intro p q e
  apply pi' F
  rw [vv, vv, H, H]
  have h := congrArg (E F ofn ot) (Quot.sound e : w F p = w F q)
  rw [ew, ew] at h
  rw [h])
lemma AU (x : Weyl1 F) : pv F (aug F x) = (E F ofn ot x).unop 1 := by
  induction x using Quot.inductionOn with | _ p =>
    change pol (spencerAugRaw F p) = (ev ofn ot p).unop 1
    induction p with
    | nil => rfl
    | cons b p ih =>
      rw [spencerAugRaw, pa, pn, pd, ih]
      change _ = pol b * 1 + -derivative ((ev ofn ot p).unop 1)
      rw [mul_one]
def rep : Poly F → Weyl1 F := Quot.lift (fun p => w F [p]) (by
  intro p q h
  apply wi F
  have e := congrArg (pv F) (Quot.sound h : v F p = v F q)
  rw [vv, vv] at e
  simp [ww, ev, e])
lemma RE {A : Type} [Ring A] (f : K[X] →+* A) (t : A) (x : Poly F) :
    E F f t (rep F x) = f (pv F x) := by
  induction x using Quot.inductionOn with | _ p =>
    change ev f t [p] = f (pol p)
    simp [ev]
def act (x : Poly F) (d : Weyl1 F) := aug F (wm F (rep F x) d)
lemma AC (x : Poly F) (d : Weyl1 F) :
    pv F (act F x d) = (E F ofn ot d).unop (pv F x) := by
  rw [act, AU, EM F ofn ot oh, RE]
  change (E F ofn ot d).unop (pv F x * 1) = _
  rw [mul_one]
def O : RightMod (R F) (Poly F) := by
  refine ⟨v F [], va F, vn F, act F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> apply pi' F <;>
    simp [R, VA, VN, AC, vv, pol, EA, EM F ofn ot oh, EU, add_assoc, add_comm, add_left_comm]
lemma decomp (p : List (List K)) :
    ∃ q : Weyl1 F, ev rf rt p = rf (pol (spencerAugRaw F p)) + rt * W F q := by
  induction p with
  | nil => exact ⟨w F [], by simp [ww, ev, spencerAugRaw, pol]⟩
  | cons b p ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨wa F (w F [spencerAugRaw F p]) (wm F q (gen F)), ?_⟩
    rw [WA, WM, WG, ww, ev, ev, ev, h, spencerAugRaw, pa, pn, pd]
    simp only [map_add, map_neg, zero_mul, add_zero, add_mul, mul_add,
      rh, ← mul_assoc]
    abel
lemma ri (x y : Weyl1 F) (h : wm F (gen F) x = wm F (gen F) y) : x = y := by
  induction x using Quot.inductionOn with | _ p =>
    induction y using Quot.inductionOn with | _ q =>
      have e := congrArg (W F) h
      rw [WM F _ (w F p), WM F _ (w F q), WG] at e
      change rt * ev rf rt p = rt * ev rf rt q at e
      have step (i : ℕ) : derivative (row p (i+1)) + row p i =
          derivative (row q (i+1)) + row q i := by
        simp only [← reg]
        exact congrArg (fun u : AddMonoid.End (S K) => u unitS (i+1)) e
      have high (l : List (List K)) (i : ℕ) (hi : l.length ≤ i) : row l i = 0 := by
        induction l generalizing i with
        | nil => rfl
        | cons b l ih =>
          cases i with
          | zero => simp at hi
          | succ i => exact ih i (by simpa using hi)
      have same (k i : ℕ) (hi : p.length + q.length ≤ i + k) : row p i = row q i := by
        induction k generalizing i with
        | zero => rw [high p i (by omega), high q i (by omega)]
        | succ k ih => simpa only [ih (i+1) (by omega), add_right_inj] using step i
      apply Quot.sound
      intro j i
      rw [wc, wc, same (p.length + q.length) j (by omega)]

def res : TwoTermFreeRes (O F) where
  gen := gen F
  aug := aug F
  rep := rep F
  aug_rep x := by
    apply pi' F
    rw [AU, RE]
    exact mul_one _
  aug_add x y := by
    apply pi' F
    change pv F (aug F (wa F x y)) = pv F (va F _ _)
    rw [VA, AU, AU, AU, EA]
    rfl
  aug_smul x y := by
    apply pi' F
    change pv F (aug F (wm F x y)) = pv F (act F _ _)
    rw [AC, AU, AU, EM F ofn ot oh]
    rfl
  exact_zero x := by
    constructor
    · induction x using Quot.inductionOn with | _ p =>
        intro h
        have e : pol (spencerAugRaw F p) = 0 := congrArg (pv F) h
        obtain ⟨q,hq⟩ := decomp F p
        refine ⟨q, wi F ?_⟩
        change ev rf rt p = W F (wm F (gen F) q)
        rw [WM, WG, hq, e, map_zero, zero_add]
    · rintro ⟨q,rfl⟩
      apply pi' F
      change pv F (aug F (wm F (gen F) q)) = 0
      rw [AU, EM F ofn ot oh, EG]
      change (E F ofn ot q).unop (-derivative 1) = 0
      simp
  left_mul_inj := ri F

def df : K[X] →+* EndP K := (aeval (-derivative : EndP K)).toRingHom
def dt : EndP K := LinearMap.mul K K[X] X
lemma dc (b : K) (p : List K) (x : K[X]) :
    df (pol (b::p)) x = C b * x + df (pol p) (-derivative x) := by
  rw [pol, mul_comm X, map_add, map_mul]
  change (aeval (-derivative : EndP K) (C b)) x +
    df (pol p) ((aeval (-derivative : EndP K) X) x) = _
  rw [aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  simp [Polynomial.smul_eq_C_mul]
lemma dh (b : List K) :
    dt * df (pol b) = df (derivative (pol b)) + df (pol b) * dt := by
  induction b with
  | nil => simp [pol]
  | cons c p ih =>
    apply LinearMap.ext
    intro x
    have e : X * df (pol p) (-derivative x) =
        df (derivative (pol p)) (-derivative x) + df (pol p) (X * -derivative x) :=
      DFunLike.congr_fun ih _
    change X * df (pol (c::p)) x = df (derivative (pol (c::p))) x + df (pol (c::p)) (X*x)
    rw [dc, dc, mul_add, e, pol, map_add, derivative_C, zero_add, derivative_mul,
      derivative_X, one_mul, mul_comm X (derivative _), map_add, map_mul df]
    have hx : df (X : K[X]) = -derivative := aeval_X _
    rw [hx, derivative_mul, derivative_X, one_mul, neg_add, ← mul_neg]
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply, map_add, map_neg]
    ring
def D := E F df dt
lemma dpoly (b h : List K) :
    pol (deltaActPolyRaw F b h) = df (pol b) (pol h) := by
  induction b generalizing h with
  | nil => simp [deltaActPolyRaw, pol]
  | cons c b ih => rw [deltaActPolyRaw, pa, ps, ih, pn, pd, dc]
lemma draw (p : List (List K)) (h : List K) :
    pol (deltaActRaw F p h) = ev df dt p (pol h) := by
  induction p generalizing h with
  | nil => rfl
  | cons b p ih =>
    rw [deltaActRaw, pa, dpoly, ih, pol, z, map_zero, zero_add]
    rfl

def da : Weyl1 F → Poly F → Poly F :=
  Quot.lift (fun p => Quot.lift (fun h => v F (deltaActRaw F p h)) (by
    intro x y e
    have H : pol x = pol y := congrArg (pv F) (Quot.sound e : v F x = v F y)
    apply pi' F
    rw [vv, vv, draw, draw, H])) (by
      intro p q e
      have H : ev df dt p = ev df dt q := congrArg (D F) (Quot.sound e : w F p = w F q)
      funext x
      induction x using Quot.inductionOn with | _ b =>
        apply pi' F
        change pol (deltaActRaw F p b) = pol (deltaActRaw F q b)
        rw [draw, draw, H])
lemma DA (d : Weyl1 F) (x : Poly F) : pv F (da F d x) = E F df dt d (pv F x) := by
  induction d using Quot.inductionOn with | _ p =>
    induction x using Quot.inductionOn with | _ b => exact draw F p b
def L : LeftMod (R F) (Poly F) := by
  refine ⟨v F [], va F, vn F, da F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;> apply pi' F <;>
    simp [R, VA, VN, DA, vv, pol, EA, EM F df dt dh, EU, add_assoc, add_comm, add_left_comm]
abbrev cx : NonNegLeftComplex (R F) where
  obj _ := Poly F
  mod _ := L F
  diff _ := ⟨fun _ => v F [], by
    intros; apply pi' F; simp [L, VA, vv, pol], by
    intros; apply pi' F; simp [L, DA, vv, pol]⟩
  d_sq _ _ := rfl
abbrev Z := Tot0Cocycle (res F) (cx F)
abbrev H := TotH0 (res F) (cx F)
lemma DG (x : Poly F) : pv F (da F (gen F) x) = X * pv F x := by rw [DA, EG]; rfl
def iso : H F → K := Quot.lift (fun x : Z F => (pv F x.val.1).coeff 0) (by
  rintro x y ⟨b,h,_⟩
  change x.val.1 = va F y.val.1 (da F (gen F) b) at h
  rw [h, VA, DG, coeff_add, coeff_X_mul_zero, add_zero])
lemma sndZ (x : Z F) : x.val.2 = v F [] := by
  have h : va F (v F []) (da F (gen F) x.val.2) = v F [] := x.property.1
  have e := congrArg (pv F) h
  simp [VA, DG, vv, pol] at e
  apply pi' F
  simpa [vv, pol] using e
lemma tailP (x : Poly F) : ∃ y, pv F x = C ((pv F x).coeff 0) + X * pv F y := by
  induction x using Quot.inductionOn with | _ p =>
    cases p with
    | nil => exact ⟨v F [], by change pol ([] : List K) = _; simp [pv, pol, v]⟩
    | cons b p =>
      refine ⟨v F p, ?_⟩
      change pol (b::p) = C ((pol (b::p)).coeff 0) + X * pol p
      simp [pol]
lemma ii : Function.Injective (iso F) := by
  intro u v'
  induction u using Quot.inductionOn with | _ x =>
    induction v' using Quot.inductionOn with | _ y =>
      intro e
      change (pv F x.val.1).coeff 0 = (pv F y.val.1).coeff 0 at e
      obtain ⟨b,hb⟩ := tailP F x.val.1
      obtain ⟨c,hc⟩ := tailP F y.val.1
      apply Quot.sound
      refine ⟨va F b (vn F c), ?_, ?_⟩
      · change x.val.1 = va F y.val.1 (da F (gen F) (va F b (vn F c)))
        apply pi' F
        rw [VA, DG, VA, VN, hb, e]
        linear_combination -hc
      · change x.val.2 = va F y.val.2 (vn F (v F []))
        rw [sndZ F x, sndZ F y]
        apply pi' F
        simp [VA, VN, vv, pol]

lemma idem {M : Type} (z : M) (a : M → M → M) (n : M → M)
    (ass : ∀ x y t, a (a x y) t = a x (a y t))
    (za : ∀ x, a z x = x) (na : ∀ x, a (n x) x = z)
    (x : M) (h : x = a x x) : x = z := by
  calc
    x = a (a (n x) x) x := by rw [na, za]
    _ = z := by rw [ass, ← h, na]
lemma arrow {B U : Type} {A : AssocRing B} {N : RightMod A U}
    (r : TwoTermFreeRes N) (T : NonNegLeftComplex A) (s : T.obj 0)
    (hs : IsZeroCocycle T s) :
    ∃ f : U → TotH0 r T,
      (∀ d, ∃ h : IsTot0Cocycle r T ((T.mod 0).smul d s, (T.mod 1).zero),
        f (r.aug d) = totH0Mk r T ⟨_,h⟩) ∧
      (∀ d e, ∃ h : IsTot0Cocycle r T
        ((T.mod 0).add ((T.mod 0).smul d s) ((T.mod 0).smul e s), (T.mod 1).zero),
        f (N.add (r.aug d) (r.aug e)) = totH0Mk r T ⟨_,h⟩) := by
  let M := T.mod 1
  have sm (d) : M.smul d M.zero = M.zero :=
    idem _ _ _ M.add_assoc M.zero_add M.neg_add_cancel _ (by
      rw [← M.smul_add, M.zero_add])
  have ds (d) : (T.diff 0).toFun ((T.mod 0).smul d s) = (T.mod 1).zero := by
    rw [(T.diff 0).map_smul, show (T.diff 0).toFun s = _ from hs]
    exact sm d
  have cyc (d) : IsTot0Cocycle r T ((T.mod 0).smul d s, (T.mod 1).zero) := by
    constructor
    · change M.add ((T.diff 0).toFun ((T.mod 0).smul d s)) (M.smul r.gen M.zero) = M.zero
      rw [ds, sm, (T.mod 1).zero_add]
    · change (T.diff 1).toFun (T.mod 1).zero = _
      rw [← show (T.diff 0).toFun s = _ from hs]
      exact T.d_sq 0 s
  let g := fun d => totH0Mk r T ⟨_,cyc d⟩
  have same (d e) (h : r.aug d = r.aug e) : g d = g e := by
    have az : r.aug A.zero = N.zero :=
      idem _ _ _ N.add_assoc N.zero_add N.neg_add_cancel _ (by rw [← r.aug_add, A.zero_add])
    obtain ⟨q,hq⟩ := (r.exact_zero (A.add (A.neg e) d)).mp (by
      rw [r.aug_add, h, ← r.aug_add, A.neg_add_cancel, az])
    have hd : A.add e (A.mul r.gen q) = d := by
      rw [← hq, ← A.add_assoc, A.add_comm e, A.neg_add_cancel, A.zero_add]
    apply Quot.sound
    refine ⟨(T.mod 0).smul q s, ?_, ?_⟩
    · change (T.mod 0).smul d s = _
      simpa only [(T.mod 0).add_smul, (T.mod 0).mul_smul] using
        congrArg (fun x => (T.mod 0).smul x s) hd.symm
    · change M.zero = M.add M.zero (M.neg ((T.diff 0).toFun ((T.mod 0).smul q s)))
      rw [ds, M.add_comm]
      exact (M.neg_add_cancel _).symm
  refine ⟨fun x => g (r.rep x), fun d => ⟨cyc d, same _ _ (r.aug_rep _)⟩, ?_⟩
  intro d e
  rw [← r.aug_add, ← (T.mod 0).add_smul]
  exact ⟨cyc _, same _ _ (r.aug_rep _)⟩

lemma gl (hc : IsCharZero F) (θ : Poly F → K) (hl : IsKLinearPoly F θ)
    (he : IsGL1Equivariant F θ) (x : Poly F) : θ x = F.zero := by
  letI : CharZero K := ⟨by
    intro i j h
    have aux (b c : ℕ) (lt : b < c) (eq : (b : K) = c) : False := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
      subst c
      have hh := hc k
      rw [nc, z] at hh
      apply hh
      push_cast at eq ⊢
      linear_combination -eq
    exact le_antisymm (le_of_not_gt fun t => aux _ _ t h.symm) (le_of_not_gt fun t => aux _ _ t h)⟩
  clear_value this
  have pow (k : ℕ) : powK F 2 k = (2:K)^k := by
    induction k <;> simp_all only [powK, o, m, pow_zero, pow_succ']
  let pad := fun (k : ℕ) (p : List K) => List.replicate k F.zero ++ p
  have mono (k : ℕ) (b : K) : θ (v F (pad k [b])) = 0 := by
    have aux (i j : ℕ) : gl1PullbackAux F 2 i (pad j [b]) =
        polySmulRaw F ((2:K)^(i+j)) (pad j [b]) := by
      induction j generalizing i with
      | zero => simp [pad, gl1PullbackAux, polySmulRaw, m, pow, mul_comm]
      | succ j ih =>
        change F.mul F.zero (powK F 2 i) :: gl1PullbackAux F 2 (i+1) (pad j [b]) =
          F.mul _ F.zero :: polySmulRaw F _ (pad j [b])
        rw [ih, show i+1+j = i+j.succ by omega]
        simp [m, z]
    have h := he 2 (by rw [z]; norm_num) (pad k [b])
    rw [gl1PullbackRaw, aux, hl.2, m] at h
    have ne : (2:K)^(1+k) ≠ 1 := by
      exact_mod_cast (ne_of_gt (one_lt_pow₀ (by decide : (1:ℕ) < 2) (by omega : 1+k ≠ 0)))
    exact (mul_eq_zero.mp (show ((2:K)^(1+k)-1) * θ (v F (pad k [b])) = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]; exact h)).resolve_left (sub_ne_zero.mpr ne)
  have add (k : ℕ) (b : K) (p : List K) :
      polyAddRaw F (pad k [b]) (pad (k+1) p) = pad k (b::p) := by
    induction k with
    | zero => simp [pad, polyAddRaw, F.add_comm b, F.zero_add]
    | succ k ih =>
      change F.add F.zero F.zero :: polyAddRaw F (pad k [b]) (pad (k+1) p) = F.zero :: _
      rw [F.zero_add, ih]
      rfl
  have allp (p : List K) (k : ℕ) : θ (v F (pad k p)) = 0 := by
    induction p generalizing k with
    | nil =>
      have h := hl.2 F.zero (pad k [])
      have e : polySmulRaw F F.zero (pad k []) = pad k [] := by
        simp [pad, polySmulRaw, m, z]
      rw [e] at h
      simp only [m, z, zero_mul] at h
      simpa [z, pad, v] using h
    | cons b p ih =>
      rw [← add]
      exact (hl.1 _ _).trans (by rw [a]; exact (congrArg₂ (· + ·) (mono k b) (ih (k+1))).trans (zero_add _))
  induction x using Quot.inductionOn with | _ p => rw [z]; exact allp p 0

lemma negc (p : List K) (i : ℕ) :
    polyCoeff F (polyNegRaw F p) i = -polyCoeff F p i := by
  rw [pc, pn, coeff_neg, pc]
lemma ker (p q : List K) (h : LaurentEq F (cechDiffP1Raw F p q) ([], [])) :
    PolyEq F p [] ∧ PolyEq F q [] := by
  refine ⟨fun i => h (.ofNat (i+2)), ?_⟩
  intro i
  cases i with
  | zero =>
    have t : F.neg (polyCoeff F q 0) = F.zero := h (.ofNat 0)
    change polyCoeff F q 0 = F.zero
    simpa [n, z] using t
  | succ i =>
    have t : polyCoeff F (polyNegRaw F q.tail) i = F.zero := h (.negSucc i)
    rw [negc, z, neg_eq_zero] at t
    cases q <;> simpa [polyCoeff, z] using t
lemma residue (f : List K × List K) :
    laurentCoeff F f 1 = F.zero ↔ ∃ p q, LaurentEq F (cechDiffP1Raw F p q) f := by
  constructor
  · intro h
    refine ⟨f.1.tail.tail, F.neg (polyCoeff F f.1 0) :: polyNegRaw F f.2, ?_⟩
    intro i
    cases i with
    | negSucc i =>
      change polyCoeff F (polyNegRaw F (polyNegRaw F f.2)) i = _
      rw [negc, negc, neg_neg]
      rfl
    | ofNat i =>
      match i with
      | 0 =>
        change F.neg (F.neg (polyCoeff F f.1 0)) = polyCoeff F f.1 0
        simp [n]
      | 1 => exact h.symm
      | i+2 =>
        change polyCoeff F f.1.tail.tail i = polyCoeff F f.1 (i+2)
        rcases f with ⟨_ | ⟨b, _ | ⟨c,p⟩⟩,q⟩ <;> rfl
  · rintro ⟨p,q,h⟩
    exact (h 1).symm
lemma cochain (φ : K → Poly F × Poly F)
    (h : ∀ c p q, φ c = (v F p, v F q) →
      (Quot.mk (LaurentEq F) (cechDiffP1Raw F p q) : Laurent F) = Quot.mk _ ([], []))
    (c : K) : φ c = (v F [], v F []) := by
  obtain ⟨p,hp⟩ := Quot.exists_rep (φ c).1
  obtain ⟨q,hq⟩ := Quot.exists_rep (φ c).2
  have e : φ c = (v F p, v F q) := Prod.ext hp.symm hq.symm
  have t := h c p q e
  have u : LaurentEq F (cechDiffP1Raw F p q) ([], []) := fun i =>
    congrArg (Quot.lift (fun b => laurentCoeff F b i)
      (fun _ _ (r : LaurentEq F _ _) => r i)) t
  rw [e]
  exact Prod.ext (Quot.sound (ker F p q u).1) (Quot.sound (ker F p q u).2)

lemma omegaAct (b : List K) (p : List (List K)) :
    act F (v F b) (w F p) = v F (omega1ActRaw F b p) := by
  change aug F (wm F (w F [b]) (w F p)) = aug F (w F (weylMulPolyRaw F b p))
  apply congrArg (aug F)
  apply wi F
  simp [WM, ww, ev, em]
lemma coord (b : List K) : (pv F (da F (rep F (v F b)) (v F [F.one]))).coeff 0 =
    polyCoeff F b 0 := by
  rw [DA, RE, vv, vv, pc]
  have h (p : List K) : df (pol p) 1 = C ((pol p).coeff 0) := by
    cases p with
    | nil => simp [pol]
    | cons c p => rw [dc]; simp [pol]
  simp only [pol, o, map_one, mul_zero, add_zero, h, coeff_C_zero]
end Aux
open Aux

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_298650.main := by
  refine ⟨fun _ _ _ _ => arrow, ?_, ?_, ?_⟩
  · intro K F
    letI := fieldOf F
    letI : OK F := ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨ker F, residue F, fun c => ⟨([F.zero,c],[]),rfl⟩, cochain F⟩
  · intro K F hc
    letI := fieldOf F
    letI : OK F := ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨?_, gl F hc⟩
    obtain ⟨f,hf,_⟩ := arrow (res F) (cx F) (v F [F.one]) rfl
    have val (g : List K) : iso F (f (v F g)) = polyCoeff F g 0 := by
      obtain ⟨h,e⟩ := hf ((res F).rep (v F g))
      rw [(res F).aug_rep] at e
      rw [e]
      exact coord F g
    refine ⟨R F, O F, res F, cx F, v F [F.one], iso F, f, fun _ _ => rfl,
      rfl, fun _ => rfl, omegaAct F, ?_, ii F, fun c => ⟨f (v F [c]), val [c]⟩,
      hf, val, rfl, (val [F.one]).symm ▸ F.one_ne_zero⟩
    refine ⟨id, fun _ _ h => h, fun h => ⟨h,rfl⟩, rfl, ?_⟩
    intro p x h e
    change x = v F h at e
    rw [e]
    rfl
  · let F : BaseField ℚ := ⟨0,1,(· + ·),Neg.neg,(· * ·),Inv.inv,
      add_assoc,add_comm,zero_add,neg_add_cancel,mul_assoc,mul_comm,one_mul,
      mul_add,one_ne_zero,fun _ h => mul_inv_cancel₀ h⟩
    letI : OK F := ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨ℚ,F,fun k => ?_⟩
    rw [nc, OK.z]
    positivity
