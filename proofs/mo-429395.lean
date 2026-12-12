import OMAStatements.S_mo_429395
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

noncomputable section
namespace OMA.S_mo_429395.Sol
open Function
variable {k : Type} [Field k] {A B E G : KVec k}

instance (V : KVec k) : Zero V.carrier := ⟨V.zero⟩
instance (V : KVec k) : Add V.carrier := ⟨V.add⟩
instance (V : KVec k) : Neg V.carrier := ⟨V.neg⟩
instance ag (V : KVec k) : AddCommGroup V.carrier where
  add := V.add
  zero := V.zero
  neg := V.neg
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero x := (V.add_comm _ _).trans (V.zero_add x)
  add_comm := V.add_comm
  neg_add_cancel := V.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

instance mv (V : KVec k) : Module k V.carrier where
  smul := V.smul
  add_smul := V.add_smul
  mul_smul := V.mul_smul
  one_smul := V.one_smul
  smul_add := V.smul_add
  zero_smul x := by
    have h := V.add_smul 0 0 x
    rw [add_zero] at h
    exact add_left_cancel (show V.smul 0 x + V.smul 0 x = V.smul 0 x + 0 from
      h.symm.trans (add_zero _).symm)
  smul_zero r := by
    have h := V.smul_add r V.zero V.zero
    rw [V.zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

abbrev L (A B : KVec k) := A.carrier →ₗ[k] B.carrier
def lin (f : KLinMap A B) : L A B := ⟨⟨f.toFun, f.map_add⟩, f.map_smul⟩
def kl (f : L A B) : KLinMap A B := ⟨f, f.map_add, f.map_smul⟩
abbrev Iso (A B : KVec k) := A.carrier ≃ₗ[k] B.carrier
def iso (e : Iso A B) : KLinEquiv A B :=
  ⟨kl e.toLinearMap, kl e.symm.toLinearMap, e.left_inv, e.right_inv⟩

lemma sectionL {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (h : Surjective f) : ∃ g : Y →ₗ[k] X, ∀ x, f (g x) = x := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨g, fun x => DFunLike.congr_fun hg x⟩

def splitD (f : L A B) : L B A :=
  (sectionL f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict)).choose.exists_extend.choose

lemma dsd (f : L A B) (x) : f (splitD f (f x)) = f x := by
  let h := sectionL f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have he := h.choose.exists_extend.choose_spec
  unfold splitD
  rw [show h.choose.exists_extend.choose (f x) = h.choose (f.rangeRestrict x) from
    DFunLike.congr_fun he (f.rangeRestrict x)]
  exact congrArg Subtype.val (h.choose_spec (f.rangeRestrict x))

def t (x : A.carrier) (y : B.carrier) := pureTensor x y
lemma ta (x z : A.carrier) (y : B.carrier) : t (x+z) y = t x y + t z y :=
  Quot.sound (TensorRel.pure_add_left (V := A) (W := B) x z y)
lemma tb (x : A.carrier) (y z : B.carrier) : t x (y+z) = t x y + t x z :=
  Quot.sound (TensorRel.pure_add_right (V := A) (W := B) x y z)
lemma ts (a : k) (x : A.carrier) (y : B.carrier) : t (a • x) y = a • t x y :=
  Quot.sound (TensorRel.pure_smul_left (V := A) (W := B) a x y)
lemma tt (a : k) (x : A.carrier) (y : B.carrier) : t x (a • y) = a • t x y :=
  Quot.sound (TensorRel.pure_smul_right (V := A) (W := B) a x y)
lemma tz (y : B.carrier) : t (0 : A.carrier) y = 0 := by
  simpa using ts (0:k) (0:A.carrier) y
lemma zt (x : A.carrier) : t x (0 : B.carrier) = 0 := by
  simpa using tt (0:k) x (0:B.carrier)

def tm (f : L A E) (g : L B G) := lin (KTensor.map (kl f) (kl g))
lemma tm_t (f : L A E) (g : L B G) (x y) : tm f g (t x y) = t (f x) (g y) := rfl
lemma tind {P : (KTensor A B).carrier → Prop} (z : P 0)
    (a : ∀ x y, P x → P y → P (x+y)) (s : ∀ (r:k) x, P x → P (r • x))
    (p : ∀ x y, P (t x y)) (u) : P u := by
  induction u using Quot.ind with | _ u =>
  induction u with
  | zero => exact z
  | pure x y => exact p x y
  | add x y i j => exact a _ _ i j
  | neg x i =>
    have h := s (-1:k) (Quot.mk (TensorRel A B) x) i
    rw [neg_one_smul k (show (KTensor A B).carrier from Quot.mk (TensorRel A B) x)] at h
    exact h
  | smul r x i => exact s r _ i
lemma te {f g : L (KTensor A B) E} (h : ∀ x y, f (t x y) = g (t x y)) (x) :
    f x = g x := by
  induction x using tind with
  | z => simp
  | a x y hx hy => rw [map_add, map_add, hx, hy]
  | s a x hx => rw [map_smul, map_smul, hx]
  | p => apply h

variable {I : Type} {F : I → KVec k}
def ev (F : I → KVec k) (i : I) : L (KPi I F) (F i) :=
  lin ⟨fun x => x i, fun _ _ => rfl, fun _ _ => rfl⟩
def inc [DecidableEq I] (F : I → KVec k) (i : I) : L (F i) (KPi I F) :=
  lin ⟨fun x j => if h : j = i then h ▸ x else (F j).zero,
    by intros; funext j; by_cases h : j = i
       · subst j; simp [KPi]
       · simp only [h, ↓reduceDIte, KPi, KVec.zero_add],
    by intros; funext j; by_cases h : j = i
       · subst j; simp [KPi]
       · simp only [h, ↓reduceDIte, KPi]; exact (smul_zero (by assumption : k) (M := k) (A := (F j).carrier)).symm⟩
lemma same [DecidableEq I] (i : I) (x : (F i).carrier) :
    inc F i x i = x := by change (if h : i = i then h ▸ x else (F i).zero) = x; simp
lemma diff [DecidableEq I] {i j : I} (h : j ≠ i) (x : (F i).carrier) :
    inc F i x j = 0 := by change (if h : j = i then h ▸ x else (F j).zero) = _; rw [dif_neg h]; rfl

lemma piInd [Fintype I] [DecidableEq I] {P : (KPi I F).carrier → Prop}
    (z : P 0) (a : ∀ x y, P x → P y → P (x+y))
    (p : ∀ i x, P (inc F i x)) (u) : P u := by
  have he : u = ∑ i, inc F i (u i) := by
    funext j
    change ev F j u = ev F j (∑ i, inc F i (u i))
    rw [map_sum, Finset.sum_eq_single j]
    · exact (same j (u j)).symm
    · exact fun i _ h => diff h.symm _
    · simp
  rw [he]
  exact Finset.sum_induction _ _ a z (fun i _ => p i _)

def assemble [Fintype I] (f : ∀ i, L (F i) E) : L (KPi I F) E :=
  ∑ i, (f i).comp (ev F i)
lemma ass [Fintype I] [DecidableEq I] (f : ∀ i, L (F i) E) (i) (x) :
    assemble f (inc F i x) = f i x := by
  rw [assemble, LinearMap.sum_apply, Finset.sum_eq_single i]
  · change f i (inc F i x i) = _
    rw [same]
  · intro j _ h
    change f j (inc F i x j) = _
    rw [diff h, map_zero]
  · simp

abbrev row (F : ℕ → ℕ → KVec k) (n : ℕ) (i : Fin (n+1)) := F i (n-i.val)
abbrev diag (F : ℕ → ℕ → KVec k) (n : ℕ) := KPi _ (row F n)
variable {M : ℕ → ℕ → KVec k} {i j n : ℕ}
def put (M : ℕ → ℕ → KVec k) (h : i+j=n) : L (M i j) (diag M n) :=
  (inc (row M n) ⟨i, by omega⟩).comp (lin (kVecCast2 M rfl (by dsimp; omega)))
lemma get (h : i+j=n) (x : (M i j).carrier) (a : Fin (n+1)) (e : i = a.val) :
    put M h x a = lin (kVecCast2 M e (by omega : j = n-a.val)) x := by
  rcases a with ⟨b,hb⟩
  change i = b at e
  subst b
  unfold put
  rw [LinearMap.comp_apply, same]
lemma off (h : i+j=n) (x : (M i j).carrier) (a : Fin (n+1)) (e : i ≠ a.val) :
    put M h x a = 0 := diff (fun w => e (congrArg Fin.val w.symm)) _
lemma pin (a : Fin (n+1)) (x : (row M n a).carrier) :
    put M (by omega : a.val + (n-a.val) = n) x = inc (row M n) a x := rfl
lemma diagInd {P : (diag M n).carrier → Prop}
    (z : P 0) (a : ∀ x y, P x → P y → P (x+y))
    (p : ∀ i j (h : i+j=n) x, P (put M h x)) (u) : P u :=
  piInd (F := row M n) z a (fun b x => by rw [← pin (M := M)]; apply p) u

abbrev H (M : ℕ → ℕ → KVec k) := ∀ i j, L (M i j) (M (i+1) j)
abbrev V (M : ℕ → ℕ → KVec k) := ∀ i j, L (M i j) (M i (j+1))
lemma castH (f : H M) {a b c d : ℕ} (u : i=a) (v : j=b) (w : a+1=c) (z : b=d) (x) :
    lin (kVecCast2 M w z) (f a b (lin (kVecCast2 M u v) x)) =
    lin (kVecCast2 M (by omega : i+1=c) (by omega : j=d)) (f i j x) := by
  subst a b c d; rfl
lemma castV (g : V M) {a b d : ℕ} (u : i=a) (v : j=b) (z : b+1=d) (x) :
    lin (kVecCast2 M (rfl : a=a) z) (g a b (lin (kVecCast2 M u v) x)) =
    lin (kVecCast2 M u (by omega : j+1=d)) (g i j x) := by
  subst a b d; rfl

def rule (f : H M) (g : V M) (n : ℕ) (x : (diag M n).carrier)
    (a : Fin (n+2)) : (M a (n+1-a.val)).carrier :=
  (if h : 0 < a.val then
    lin (kVecCast2 M (by omega : a.val-1+1=a.val)
      (by omega : n-(a.val-1)=n+1-a.val)) (f _ _ (x ⟨a.val-1, by omega⟩))
   else 0) +
  (if h : a.val < n+1 then
    koszulSign k a.val • lin (kVecCast2 M (rfl : a.val=a.val)
      (by omega : n-a.val+1=n+1-a.val)) (g _ _ (x ⟨a.val,h⟩))
   else 0)

lemma step (f : H M) (g : V M) (h : i+j=n) (x : (M i j).carrier) :
    (fun a => rule f g n (put M h x) a) =
      (show (diag M (n+1)).carrier from
        put M (by omega : i+1+j=n+1) (f i j x) +
        koszulSign k i • put M (by omega : i+(j+1)=n+1) (g i j x)) := by
  funext a
  unfold rule
  change _ + _ = put M _ (f i j x) a + koszulSign k i • put M _ (g i j x) a
  congr 1
  · split
    · by_cases e : i+1=a.val
      · rw [get h x _ (by dsimp; omega), get _ _ a e, castH]
      · rw [off h x _ (by dsimp; omega), off _ _ a e, map_zero, map_zero]
    · rw [off _ _ a (by omega)]
  · split
    · by_cases e : i=a.val
      · rw [get h x _ e, get _ _ a e, castV, congrArg (koszulSign k) e]
      · rw [off h x _ e, off _ _ a e, map_zero, map_zero, smul_zero, smul_zero]
    · rw [off _ _ a (by omega), smul_zero]

lemma sign (k : Type) [Field k] (i : ℕ) : koszulSign k (i+1) = -koszulSign k i := by
  unfold koszulSign
  split <;> split <;> first | omega | simp
lemma sq (k : Type) [Field k] (i : ℕ) : koszulSign k i * koszulSign k i = 1 := by
  unfold koszulSign; split <;> simp

lemma square (f : H M) (g : V M) (D : ∀ n, L (diag M n) (diag M (n+1)))
    (e : ∀ n x a, D n x a = rule f g n x a)
    (hf : ∀ i j x, f (i+1) j (f i j x) = 0)
    (hg : ∀ i j x, g i (j+1) (g i j x) = 0)
    (hc : ∀ i j x, g (i+1) j (f i j x) = f i (j+1) (g i j x)) (n x) :
    D (n+1) (D n x) = 0 := by
  have ds : ∀ {i j n} (h : i+j=n) x, D n (put M h x) =
      put M (by omega : i+1+j=n+1) (f i j x) +
      koszulSign k i • put M (by omega : i+(j+1)=n+1) (g i j x) :=
    fun {i j n} h x => (funext (e n _)).trans (step f g h x)
  induction x using diagInd with
  | z => simp
  | a x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | p i j h x => simp only [ds, map_add, map_smul, hf, hg, map_zero, smul_zero,
      zero_add, add_zero, hc, sign, neg_smul, neg_add_cancel]

variable {C D C' D' : CochainComplex k}
abbrev d (C : CochainComplex k) (n) := lin (C.d n)
abbrev s (C : CochainComplex k) (n) := splitD (d C n)
lemma dd (C : CochainComplex k) (n x) : d C (n+1) (d C n x) = 0 := C.d_comp_d n x
def bd (C : CochainComplex k) : ∀ n, L (C.obj n) (C.obj n)
  | 0 => 0
  | n+1 => (d C n).comp (s C n)
lemma bd0 (C : CochainComplex k) (x) : bd C 0 x = 0 := rfl
lemma bd1 (C : CochainComplex k) (n x) : bd C (n+1) x = d C n (s C n x) := rfl
lemma db (C : CochainComplex k) (n x) : d C n (bd C n x) = 0 := by
  cases n <;> simp [bd0, bd1, dd]

abbrev Z (C : CochainComplex k) (n) := (cocycles C n).toKVec
def proj (C : CochainComplex k) (n) : L (C.obj n) (Z C n) :=
  lin ⟨fun x => ⟨x - s C n (d C n x), by
    change d C n (_ - _) = 0
    rw [map_sub, dsd, sub_self]⟩,
    fun x y => Subtype.ext (show (x+y) - s C n (d C n (x+y)) =
      (x - s C n (d C n x)) + (y - s C n (d C n y)) by
      rw [map_add, map_add]; abel),
    fun r x => Subtype.ext (show r • x - s C n (d C n (r • x)) =
      r • (x - s C n (d C n x)) by rw [map_smul, map_smul, smul_sub])⟩
def q (C : CochainComplex k) (n) : L (C.obj n) (Cohomology C n) :=
  (lin (show KLinMap (Z C n) (Cohomology C n) from
    ⟨cohomClass, fun _ _ => rfl, fun _ _ => rfl⟩)).comp (proj C n)
lemma qz (z : (Z C n).carrier) : q C n z.1 = cohomClass z := by
  apply congrArg cohomClass (show proj C n z.val = z from ?_)
  exact Subtype.ext (show z.val - s C n (d C n z.val) = z.val by
    rw [show d C n z.val = 0 from z.property, map_zero, sub_zero])
lemma qd (C : CochainComplex k) (n x) : q C (n+1) (d C n x) = 0 := by
  rw [qz (C := C) (n := n+1) ⟨d C n x, dd C n x⟩]
  apply Quot.sound (r := KQuotRel (coboundaries C (n+1)))
  exact ⟨x, show d C n x = d C n x + -0 by simp⟩
def rep (C : CochainComplex k) (n) : L (Cohomology C n) (C.obj n) :=
  lin ⟨Quot.lift (fun z : (Z C n).carrier => z.val - bd C n z.val) (by
    intro x y h
    have e : bd C n (x.val - y.val) = x.val - y.val := by
      cases n with
      | zero => exact (show x.val - y.val = 0 from h).symm
      | succ n =>
        obtain ⟨a,ha⟩ := h
        rw [← show d C n a = x.val - y.val from ha, bd1, dsd]
    rw [map_sub] at e
    apply sub_eq_zero.mp
    calc
      _ = x.val - y.val - (bd C n x.val - bd C n y.val) := by abel
      _ = 0 := by rw [e, sub_self]),
    by
      intro x y
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      change x.val + y.val - bd C n (x.val+y.val) = (x.val - bd C n x.val) + (y.val - bd C n y.val)
      rw [map_add]; abel,
    by
      intro a x
      induction x using Quot.ind with | _ x =>
      change a • x.val - bd C n (a • x.val) = a • (x.val - bd C n x.val)
      rw [map_smul, smul_sub]⟩
lemma dr (C : CochainComplex k) (n x) : d C n (rep C n x) = 0 := by
  induction x using Quot.ind with | _ x =>
  change d C n (x.val - bd C n x.val) = 0
  rw [map_sub, db, sub_zero]
  exact x.property
lemma qr (C : CochainComplex k) (n x) : q C n (rep C n x) = x := by
  induction x using Quot.ind with | _ x =>
  change q C n (x.val - bd C n x.val) = cohomClass x
  rw [map_sub, qz x]
  cases n with
  | zero => rw [bd0, map_zero, sub_zero]
  | succ n => rw [bd1, qd, sub_zero]
def u (C : CochainComplex k) (n) := s C n - (bd C n).comp (s C n)
abbrev r (C : CochainComplex k) (n) := (rep C n).comp (q C n)
lemma du (C : CochainComplex k) (n x) : d C n (u C n x) = bd C (n+1) x := by
  rw [u, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, db, sub_zero, bd1]
lemma dec (C : CochainComplex k) (n x) :
    r C n x + u C n (d C n x) + bd C n x = x := by
  change x - s C n (d C n x) - bd C n (x - s C n (d C n x)) +
    (s C n (d C n x) - bd C n (s C n (d C n x))) + bd C n x = x
  rw [map_sub]; abel

abbrev idL (A : KVec k) : L A A := LinearMap.id
abbrev pair (X Y : ℕ → KVec k) (i j : ℕ) := KTensor (X i) (Y j)
abbrev box (C D : CochainComplex k) := pair C.obj D.obj
def hor (C D : CochainComplex k) : H (box C D) := fun i j => tm (d C i) (idL (D.obj j))
def ver (C D : CochainComplex k) : V (box C D) := fun i j => tm (idL (C.obj i)) (d D j)

abbrev tot (C D : CochainComplex k) : CochainComplex k :=
  ⟨diag (box C D), tensorTotDiff C D,
    square (hor C D) (ver C D) (fun n => lin (tensorTotDiff C D n))
      (fun _ _ _ => rfl)
      (fun i j => te (f := (hor C D (i+1) j).comp (hor C D i j)) (g := 0)
        (by intros; simp only [hor, LinearMap.comp_apply, tm_t, dd, tz, LinearMap.zero_apply]))
      (fun i j => te (f := (ver C D i (j+1)).comp (ver C D i j)) (g := 0)
        (by intros; simp only [ver, LinearMap.comp_apply, tm_t, dd, zt, LinearMap.zero_apply]))
      (fun i j => te (f := (ver C D (i+1) j).comp (hor C D i j))
        (g := (hor C D i (j+1)).comp (ver C D i j)) (fun _ _ => rfl))⟩

variable {X Y X' Y' : ℕ → KVec k}
abbrev prodT (X Y : ℕ → KVec k) := diag (pair X Y)
def gen (X Y : ℕ → KVec k) (h : i+j=n) (x : (X i).carrier) (y : (Y j).carrier) :=
  put (pair X Y) h (t x y)
lemma genEq {f g : L (prodT X Y n) E}
    (h : ∀ i j (e : i+j=n) x y, f (gen X Y e x y) = g (gen X Y e x y))
    (x) : f x = g x := by
  induction x using diagInd with
  | z => simp
  | a x y hx hy => rw [map_add, map_add, hx, hy]
  | p i j e x => exact te (f := f.comp (put (pair X Y) e)) (g := g.comp (put (pair X Y) e)) (h i j e) x

lemma dg (C D : CochainComplex k) (h : i+j=n) (x y) :
    d (tot C D) n (gen C.obj D.obj h x y) =
      gen C.obj D.obj (by omega : i+1+j=n+1) (d C i x) y +
      koszulSign k i • gen C.obj D.obj (by omega : i+(j+1)=n+1) x (d D j y) :=
  step (hor C D) (ver C D) h (t x y)

def parts (f : ∀ i j, i+j=n → L (M i j) E) : L (diag M n) E :=
  assemble (F := row M n) (fun i => f i (n-i.val) (by omega))
lemma onParts (f : ∀ i j, i+j=n → L (M i j) E) (h : i+j=n) (x) :
    parts f (put M h x) = f i j h x := by
  have hh : j = n-i := by omega
  have hi : i < n+1 := by omega
  subst j
  exact ass (F := row M n) (fun a => f a (n-a.val) (by omega)) ⟨i,hi⟩ x
def tens (f : ∀ i, L (X i) (X' i)) (g : ∀ j, L (Y j) (Y' j)) (n : ℕ) :
    L (prodT X Y n) (prodT X' Y' n) :=
  lin ⟨fun x i => tm (f i) (g (n-i.val)) (x i),
    fun _ _ => funext (fun i => (tm (f i) (g (n-i.val))).map_add _ _),
    fun _ _ => funext (fun i => (tm (f i) (g (n-i.val))).map_smul _ _)⟩
lemma tg (f : ∀ i, L (X i) (X' i)) (g : ∀ j, L (Y j) (Y' j)) (h : i+j=n) (x y) :
    tens f g n (gen X Y h x y) = gen X' Y' h (f i x) (g j y) := by
  have hh : j = n-i := by omega
  subst j
  funext a
  change tm (f a) (g (n-a.val)) (put (pair X Y) h (t x y) a) = put (pair X' Y') h (t (f i x) (g (n-i) y)) a
  by_cases e : i=a.val
  · subst i
    rw [get _ _ a rfl, get _ _ a rfl]; rfl
  · rw [off _ _ _ e, off _ _ _ e, map_zero]

abbrev hh (C : CochainComplex k) := Cohomology C
abbrev Q (C D : CochainComplex k) := tens (q C) (q D)
abbrev R (C D : CochainComplex k) := tens (rep C) (rep D)
lemma gz (X Y : ℕ → KVec k) (h : i+j=n) (y) : gen X Y h 0 y = 0 := by
  rw [gen, tz, map_zero]
lemma zg (X Y : ℕ → KVec k) (h : i+j=n) (x) : gen X Y h x 0 = 0 := by
  rw [gen, zt, map_zero]

lemma Qd (C D : CochainComplex k) (n x) : Q C D (n+1) (d (tot C D) n x) = 0 :=
  genEq (X := C.obj) (Y := D.obj) (f := (Q C D (n+1)).comp (d (tot C D) n)) (g := 0)
    (by intros; rw [LinearMap.comp_apply, dg C D]; simp only [map_add, map_smul, Q, tg, qd,
      gz, zg, smul_zero, zero_add, LinearMap.zero_apply]) x
lemma dR (C D : CochainComplex k) (n x) : d (tot C D) n (R C D n x) = 0 :=
  genEq (X := Cohomology C) (Y := Cohomology D) (f := (d (tot C D) n).comp (R C D n)) (g := 0)
    (by intros; rw [LinearMap.comp_apply, R, tg, dg C D]; simp only [dr,
      gz, zg, smul_zero, zero_add, LinearMap.zero_apply]) x
lemma QR (C D : CochainComplex k) (n x) : Q C D n (R C D n x) = x :=
  genEq (X := Cohomology C) (Y := Cohomology D) (f := (Q C D n).comp (R C D n)) (g := LinearMap.id)
    (by intros; simp only [LinearMap.comp_apply, Q, R, tg, qr, LinearMap.id_apply]) x

def leftH (C D : CochainComplex k) (n : ℕ) :
    ∀ i j, i+j=n+1 → L (box C D i j) ((tot C D).obj n)
  | 0, _, _ => 0
  | i+1, j, h => (put (box C D) (by omega : i+j=n)).comp (tm (u C i) (idL _))
def rightH (C D : CochainComplex k) (n : ℕ) :
    ∀ i j, i+j=n+1 → L (box C D i j) ((tot C D).obj n)
  | _, 0, _ => 0
  | i, j+1, h => koszulSign k i •
    (put (box C D) (by omega : i+j=n)).comp (tm (r C i) (u D j))

lemma crossL (C D : CochainComplex k) (h : i+j=n) (x y) :
    koszulSign k i • q (tot C D) n
      (leftH C D n i (j+1) (by omega) (t x (d D j y))) =
    q (tot C D) n (gen C.obj D.obj h (bd C i x) y) := by
  cases i with
  | zero => rw [bd0, gz, map_zero]; exact (by rw [leftH, LinearMap.zero_apply, map_zero, smul_zero])
  | succ i =>
    have e := qd (tot C D) (i+j) (gen C.obj D.obj rfl (u C i x) y)
    rw [dg, map_add, map_smul, du] at e
    have hn : n = i+j+1 := by omega
    subst hn
    rw [sign, neg_smul, eq_neg_of_add_eq_zero_left e]
    rfl
lemma crossR (C D : CochainComplex k) (h : i+j=n) (x y) :
    q (tot C D) n (gen C.obj D.obj h (r C i x) (bd D j y)) = 0 := by
  cases j with
  | zero => rw [bd0, zg, map_zero]
  | succ j =>
    have hn : n = i+j+1 := by omega
    subst hn
    have e := qd (tot C D) (i+j) (gen C.obj D.obj rfl (r C i x) (u D j y))
    rw [dg, show d C i (r C i x) = 0 from dr C i (q C i x), gz, zero_add, du, map_smul] at e
    simpa only [smul_smul, sq, one_smul, smul_zero] using congrArg (koszulSign k i • ·) e

lemma hom (C D : CochainComplex k) (n x) (hx : d (tot C D) n x = 0) :
    q (tot C D) n (R C D n (Q C D n x)) = q (tot C D) n x := by
  let l := parts (M := box C D) (leftH C D n)
  let m := parts (M := box C D) (rightH C D n)
  let a := q (tot C D) n
  have e : a (R C D n (Q C D n x)) + (a (l (d (tot C D) n x)) + a (m (d (tot C D) n x))) = a x := by
    refine genEq (X := C.obj) (Y := D.obj)
      (f := a.comp ((R C D n).comp (Q C D n)) +
        ((a.comp l + a.comp m).comp (d (tot C D) n))) (g := a) ?_ x
    intro i j h v w
    simp only [LinearMap.add_apply, LinearMap.comp_apply, R, Q, tg]
    rw [dg C D]
    simp only [map_add, map_smul, l, m, a]
    unfold gen
    rw [onParts, onParts, onParts, onParts, crossL C D h]
    have er : rightH C D n (i+1) j (by omega) (t (d C i v) w) = 0 := by
      cases j with
      | zero => rfl
      | succ j => simp only [rightH, LinearMap.smul_apply, LinearMap.comp_apply, tm_t,
          r, qd, map_zero, tz, smul_zero]
    rw [er, map_zero, zero_add]
    change _ + ((_ + _) + koszulSign k i • a (koszulSign k i •
      gen C.obj D.obj h (r C i v) (u D j (d D j w)))) = _
    rw [map_smul, smul_smul, sq, one_smul]
    have ex := congrArg (fun z => a (gen C.obj D.obj h z w)) (dec C i v)
    have ey := congrArg (fun z => a (gen C.obj D.obj h (r C i v) z)) (dec D j w)
    dsimp only at ex ey
    simp only [gen, ta, tb, map_add] at ex ey
    have eb := crossR C D h v w
    unfold gen at eb
    rw [eb, add_zero] at ey
    rw [← ex, ← ey]
    change a (gen C.obj D.obj h (r C i v) (r D j w)) +
      ((a (gen C.obj D.obj h (u C i (d C i v)) w) + a (gen C.obj D.obj h (bd C i v) w)) +
      a (gen C.obj D.obj h (r C i v) (u D j (d D j w)))) = _
    unfold gen
    abel
  simpa only [hx, map_zero, add_zero] using e

def kap (C D : CochainComplex k) (n) := (q (tot C D) n).comp (R C D n)
lemma kb (C D : CochainComplex k) (n) : Bijective (kap C D n) := by
  constructor
  · have l : ∀ x, Q C D n (rep (tot C D) n (kap C D n x)) = x := by
      intro x
      have e := congrArg (Q C D n) (dec (tot C D) n (R C D n x))
      rw [map_add, map_add, dR, map_zero, map_zero, add_zero, QR] at e
      have hb : ∀ n y, Q C D n (bd (tot C D) n y) = 0 := by
        intro m y
        cases m with
        | zero => rw [bd0, map_zero]
        | succ m => rw [bd1, Qd]
      rw [hb, add_zero] at e
      exact e
    exact LeftInverse.injective (g := fun y => Q C D n (rep (tot C D) n y)) l
  · intro y
    exact ⟨Q C D n (rep (tot C D) n y), (hom C D n _ (dr _ _ _)).trans (qr _ _ _)⟩

lemma kg (C D : CochainComplex k) (e : i+j=n) (x : (Z C i).carrier) (y : (Z D j).carrier) :
    kap C D n (gen (hh C) (hh D) e (cohomClass x) (cohomClass y)) =
    q (tot C D) n (gen C.obj D.obj e x.val y.val) := by
  have hc : d (tot C D) n (gen C.obj D.obj e x.val y.val) = 0 := by
    rw [dg, show d C i x.val = 0 from x.property, show d D j y.val = 0 from y.property,
      gz, zg, smul_zero, zero_add]
  have h := hom C D n _ hc
  rw [Q, tg, qz x, qz y] at h
  exact h
lemma canon (C D : CochainComplex k) (n) :
    IsKunnethMap C D (tot C D).d_comp_d n (kl (kap C D n)) := by
  intro i x y
  have e : i.val + (n-i.val) = n := by omega
  have hc : d (tot C D) n (gen C.obj D.obj e x.val y.val) = 0 := by
    rw [dg, show d C _ x.val = 0 from x.property, show d D _ y.val = 0 from y.property,
      gz, zg, smul_zero, zero_add]
  exact ⟨hc, (kg C D e x y).trans (qz (C := tot C D) (n := n) ⟨_,hc⟩)⟩

abbrev cf (f : CochainMap C C') (n) := lin (f.f n)
abbrev co (f : CochainMap C C') (n) := lin (f.onCohomology n)
def mult (f : CochainMap C C') (g : CochainMap D D') :
    CochainMap (tot C D) (tot C' D') :=
  ⟨tensorTotMapFun f g, fun n =>
    genEq (X := C.obj) (Y := D.obj)
      (f := (d (tot C' D') n).comp (tens (cf f) (cf g) n))
      (g := (tens (cf f) (cf g) (n+1)).comp (d (tot C D) n)) (by
        intro i j e x y
        have a : d C' i (cf f i x) = cf f (i+1) (d C i x) := f.comm i x
        have b : d D' j (cf g j y) = cf g (j+1) (d D j y) := g.comm j y
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tg, dg, dg, map_add,
            map_smul, tg, tg, a, b])⟩

lemma cq (f : CochainMap C C') (n x) (h : d C n x = 0) :
    co f n (q C n x) = q C' n (cf f n x) := by
  have e : d C' n (cf f n x) = 0 := by
    rw [show d C' n (cf f n x) = cf f (n+1) (d C n x) from f.comm n x,h,map_zero]
  rw [qz (C := C) (n := n) ⟨_,h⟩, qz (C := C') (n := n) ⟨_,e⟩]
  rfl
lemma natural (f : CochainMap C C') (g : CochainMap D D') (n x) :
    co (mult f g) n (kap C D n x) = kap C' D' n (tens (co f) (co g) n x) := by
  have e := hom C' D' n (cf (mult f g) n (R C D n x)) (by
    rw [show ∀ z, d (tot C' D') n (cf (mult f g) n z) =
      cf (mult f g) (n+1) (d (tot C D) n z) from (mult f g).comm n, dR, map_zero])
  rw [kap, LinearMap.comp_apply, cq _ _ _ (dR C D n x), ← e]
  apply congrArg (kap C' D' n)
  refine genEq (X := hh C) (Y := hh D)
    (f := (Q C' D' n).comp ((tens (cf f) (cf g) n).comp (R C D n)))
    (g := tens (co f) (co g) n) ?_ x
  intro i j h v w
  simp only [LinearMap.comp_apply, Q, R, tg, ← cq f i _ (dr C i v),
    ← cq g j _ (dr D j w), qr]

lemma bi {α β : Type} {f : α → β} : IsBijective f ↔ Bijective f :=
  ⟨fun h => ⟨fun {_ _} => h.1 _ _, h.2⟩, fun h => ⟨fun _ _ e => h.1 e, h.2⟩⟩
def eqv (f : CochainMap C C') (h : IsQuasiIso f) (n) :=
  LinearEquiv.ofBijective (co f n) (bi.mp (h n))
lemma tbj (f : ∀ i, L (X i) (X' i)) (g : ∀ j, L (Y j) (Y' j))
    (a : ∀ i, Bijective (f i)) (b : ∀ j, Bijective (g j)) (n) :
    Bijective (tens f g n) := by
  let u := fun i => (LinearEquiv.ofBijective (f i) (a i)).symm.toLinearMap
  let v := fun j => (LinearEquiv.ofBijective (g j) (b j)).symm.toLinearMap
  have l : LeftInverse (tens u v n) (tens f g n) :=
    genEq (X := X) (Y := Y) (f := (tens u v n).comp (tens f g n)) (g := LinearMap.id)
      (by intros; rw [LinearMap.comp_apply, tg, tg]; simp [u,v])
  have r : RightInverse (tens u v n) (tens f g n) :=
    genEq (X := X') (Y := Y') (f := (tens f g n).comp (tens u v n)) (g := LinearMap.id)
      (by intros; rw [LinearMap.comp_apply, tg, tg]; simp [u,v])
  exact ⟨l.injective,r.surjective⟩
lemma quasi (f : CochainMap C C') (g : CochainMap D D')
    (a : IsQuasiIso f) (b : IsQuasiIso g) : IsQuasiIso (mult f g) := by
  intro n
  have h := (kb C' D' n).comp (tbj (co f) (co g) (fun i => bi.mp (a i)) (fun j => bi.mp (b j)) n)
  have he : co (mult f g) n ∘ kap C D n = kap C' D' n ∘ tens (co f) (co g) n :=
    funext (natural f g n)
  rw [← he] at h
  apply bi.mpr
  refine ⟨?_, fun y => ?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := (kb C D n).2 x
    obtain ⟨y,rfl⟩ := (kb C D n).2 y
    exact fun e => congrArg (kap C D n) (h.1 e)
  · obtain ⟨z,hz⟩ := h.2 y
    exact ⟨kap C D n z,hz⟩

lemma sumK (A : KVec k) {n : ℕ} (f : Fin n → A.carrier) : kVecFinSum A f = ∑ i, f i := by
  induction n with
  | zero => simp [kVecFinSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← ih]; rfl

variable {m : ℕ}
def sw (x : Fin (n+3) × Fin (n+2)) : Fin (n+3) × Fin (n+2) :=
  if h : x.2.val < x.1.val then (⟨x.2, by omega⟩, ⟨x.1.val-1, by omega⟩)
  else (⟨x.2.val+1, by omega⟩, ⟨x.1, by omega⟩)

lemma cancel (f : Fin (n+3) → Fin (n+2) → A.carrier)
    (h : ∀ b a, (e : a.val < b.val) →
      f b a = f ⟨a.val, by omega⟩ ⟨b.val-1, by omega⟩) :
    ∑ b, ∑ a, koszulSign k b.val • koszulSign k a.val • f b a = 0 := by
  have pair0 (x : Fin (n+3) × Fin (n+2)) (e : x.2.val < x.1.val) :
      koszulSign k x.1.val • koszulSign k x.2.val • f x.1 x.2 +
      koszulSign k (sw x).1.val • koszulSign k (sw x).2.val • f (sw x).1 (sw x).2 = 0 := by
    have hs : koszulSign k x.1.val = -koszulSign k (x.1.val-1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ x.1.val)] using sign k (x.1.val-1)
    simp only [sw, dif_pos e, h x.1 x.2 e, hs, neg_smul]
    rw [smul_comm, neg_add_cancel]
  have inv : ∀ x : Fin (n+3) × Fin (n+2), sw (sw x) = x := by
    intro x
    unfold sw
    split <;> simp only <;> split <;> first | omega | exact Prod.ext (Fin.ext (by dsimp <;> omega)) (Fin.ext (by dsimp))
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun x _ => sw x)
  · intro x _
    by_cases e : x.2.val < x.1.val
    · exact pair0 x e
    · have h' := pair0 (sw x) (by simp [sw, e]; omega)
      rw [inv, add_comm] at h'
      exact h'
  · intro x _ _ he
    unfold sw at he
    split at he <;> have := congrArg (fun z => z.1.val) he <;> dsimp at this <;> omega
  · simp
  · exact fun x _ => inv x

abbrev Uc (U : FiniteAffineDeRhamCover k m) := cechDeRhamBiObj U
def vert (U : FiniteAffineDeRhamCover k m) : V (Uc U) :=
  fun i j => lin ⟨fun x a => d (U.omega i a) j (x a),
    fun x y => funext (fun a => (U.omega i a |>.d j).map_add (x a) (y a)),
    fun r x => funext (fun a => (U.omega i a |>.d j).map_smul r (x a))⟩
lemma delta (U : FiniteAffineDeRhamCover k m) (i j x a) :
    lin (cechDiff U i j) x a =
    ∑ b, koszulSign k b.val • cf (U.res a b) j (x (fun l => a (finSkip b l))) :=
  sumK _ _
lemma delta2 (U : FiniteAffineDeRhamCover k m) (i j x) :
    lin (cechDiff U (i+1) j) (lin (cechDiff U i j) x) = 0 := by
  funext a
  rw [delta]
  simp only [delta, map_sum, map_smul, Finset.smul_sum]
  apply cancel (A := (U.omega (i+2) a).obj j)
  intro b c e
  refine (U.res_comp a c b j _ e).trans ?_
  congr 2
  exact (show ∀ {w z : Fin (i+1) → Fin m} (h : w=z),
    (kVecCast (F := fun u => (U.omega i u).obj j) h).toFun (x w) = x z
    from fun {w z} h => by subst z; rfl) _

abbrev ce (U : FiniteAffineDeRhamCover k m) : CochainComplex k :=
  ⟨cechDeRhamObj U, cechDeRhamDiff U,
    square (M := Uc U) (fun i j => lin (cechDiff U i j)) (vert U)
      (fun i => lin (cechDeRhamDiff U i)) (fun _ _ _ => rfl) (delta2 U)
      (fun i j x => funext (fun a => dd (U.omega i a) j (x a)))
      (by
        intro i j x
        funext a
        change d (U.omega _ a) j (lin (cechDiff U i j) x a) =
          lin (cechDiff U i (j+1)) (vert U i j x) a
        rw [delta, delta, map_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [map_smul]
        exact congrArg (koszulSign k b.val • ·) ((U.res a b).comm j _))⟩

def allIso {G : I → KVec k} (e : ∀ i, Iso (F i) (G i)) : Iso (KPi I F) (KPi I G) :=
  { lin (show KLinMap (KPi I F) (KPi I G) from
      ⟨fun x i => e i (x i), fun x y => funext (fun i => (e i).map_add (x i) (y i)),
        fun a x => funext (fun i => (e i).map_smul a (x i))⟩) with
    invFun := fun y i => (e i).symm (y i)
    left_inv := fun _ => funext (fun i => (e i).symm_apply_apply _)
    right_inv := fun _ => funext (fun i => (e i).apply_symm_apply _) }

def spread [Fintype I] [DecidableEq I] (p : ∀ i, L A (F i)) (b : ∀ i, L (F i) A)
    (l : ∀ x, (∑ i, b i (p i x)) = x)
    (r : ∀ i x j, p j (b i x) = inc F i x j) : Iso A (KPi I F) :=
  { lin (show KLinMap A (KPi I F) from
      ⟨fun x i => p i x, fun x y => funext (fun i => (p i).map_add x y),
        fun a x => funext (fun i => (p i).map_smul a x)⟩) with
    invFun := assemble b
    left_inv := by
      intro x
      rw [assemble, LinearMap.sum_apply]
      exact l x
    right_inv := by
      intro x
      funext j
      change p j (assemble b x) = x j
      rw [assemble, LinearMap.sum_apply, map_sum, Finset.sum_eq_single j]
      · exact (r j (x j) j).trans (same j _)
      · exact fun i _ h => (r i (x i) j).trans (diff h.symm _)
      · simp }

def distL [Fintype I] [DecidableEq I] (F : I → KVec k) (B : KVec k) :
    Iso (KTensor (KPi I F) B) (KPi I fun i => KTensor (F i) B) :=
  spread (F := fun i => KTensor (F i) B)
    (fun i => tm (ev F i) (idL B)) (fun i => tm (inc F i) (idL B))
    (by
      intro x
      induction x using tind with
      | z => simp
      | a x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
      | s a x hx => simp only [map_smul, ← Finset.smul_sum, hx]
      | p x y =>
        induction x using piInd with
        | z => simp [tz]
        | a x z hx hz => simp only [ta, map_add, Finset.sum_add_distrib, hx, hz]
        | p i x =>
          rw [Finset.sum_eq_single i]
          · change t (inc F i (inc F i x i)) y = _
            rw [same]
          · intro j _ h
            change t (inc F j (inc F i x j)) y = _
            rw [diff h, map_zero, tz]
          · simp)
    (by
      intro i x j
      by_cases h : j=i
      · subst j
        rw [same]
        exact te (f := (tm (ev F i) (idL B)).comp (tm (inc F i) (idL B)))
          (g := LinearMap.id) (fun v w => congrArg (fun z => t z w) (same i v)) x
      · rw [diff h]
        exact te (f := (tm (ev F j) (idL B)).comp (tm (inc F i) (idL B)))
          (g := 0) (fun v w => (congrArg (fun z => t z w) (diff h v)).trans (tz w)) x)

def flipT (A B : KVec k) : L (KTensor A B) (KTensor B A) :=
  lin (KTensor.lift (fun x y => t y x) (fun _ _ _ => tb _ _ _) (fun _ _ _ => ta _ _ _)
    (fun _ _ _ => tt _ _ _) (fun _ _ _ => ts _ _ _))
lemma flip2 (A B : KVec k) (x) : flipT B A (flipT A B x) = x :=
  te (f := (flipT B A).comp (flipT A B)) (g := LinearMap.id) (fun _ _ => rfl) x
def flipE (A B : KVec k) : Iso (KTensor A B) (KTensor B A) :=
  { flipT A B with invFun := flipT B A, left_inv := flip2 A B, right_inv := flip2 B A }
def distR [Fintype I] [DecidableEq I] (A : KVec k) (F : I → KVec k) :
    Iso (KTensor A (KPi I F)) (KPi I fun i => KTensor A (F i)) :=
  ((flipE _ _).trans (distL F A)).trans (allIso (fun i => flipE (F i) A))

def grid {J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : I → KVec k) (G : J → KVec k) :
    Iso (KTensor (KPi I F) (KPi J G)) (KPi I fun i => KPi J fun j => KTensor (F i) (G j)) :=
  (distL F _).trans (allIso (fun i => distR (F i) G))

def unc {J : Type} (P : I → J → KVec k) :
    Iso (KPi I fun i => KPi J (P i)) (KPi (I × J) fun x => P x.1 x.2) :=
  { lin (show KLinMap (KPi I fun i => KPi J (P i)) (KPi (I × J) fun x => P x.1 x.2)
      from ⟨fun f x => f x.1 x.2, fun _ _ => rfl, fun _ _ => rfl⟩) with
    invFun := fun f i j => f (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def chain (e : Iso A B) (f : Iso B E) : Iso A E := e.trans f
def productE (U : FiniteAffineDeRhamCover k m) (W : FiniteAffineDeRhamCover k n) (l : ℕ) :
    Iso ((tot (ce U) (ce W)).obj l) (prodCechDeRhamObj U W l) := by
  classical
  unfold prodCechDeRhamObj KFinDirectSum
  refine allIso (F := row (box (ce U) (ce W)) l) (fun a => ?_)
  refine chain (grid (row (Uc U) a.val) (row (Uc W) (l-a.val))) ?_
  refine allIso (fun b => allIso (fun c => ?_))
  refine chain (grid (fun t => (U.omega b.val t).obj (a.val-b.val))
    (fun t => (W.omega c.val t).obj (l-a.val-c.val))) (unc _)

def cequiv (e : ∀ n, Iso (C.obj n) (D.obj n))
    (h : ∀ n x, d D n (e n x) = e (n+1) (d C n x)) : CochainEquiv C D :=
  ⟨⟨fun n => kl (e n).toLinearMap,h⟩,
   ⟨fun n => kl (e n).symm.toLinearMap, by
      intro n x
      change d C n ((e n).symm x) = (e (n+1)).symm (d D n x)
      apply (e (n+1)).injective
      rw [← h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩,
   fun n => (e n).left_inv, fun n => (e n).right_inv⟩
def transport (C : CochainComplex k) (X : ℕ → KVec k) (e : ∀ n, Iso (C.obj n) (X n)) :
    CochainComplex k :=
  ⟨X, fun n => kl ((e (n+1)).toLinearMap.comp ((d C n).comp (e n).symm.toLinearMap)), by
    intro n x
    change e (n+2) (d C (n+1) ((e (n+1)).symm (e (n+1) (d C n ((e n).symm x))))) = 0
    rw [LinearEquiv.symm_apply_apply, dd, map_zero]⟩
def move (C : CochainComplex k) (X : ℕ → KVec k) (e : ∀ n, Iso (C.obj n) (X n)) :
    CochainEquiv C (transport C X e) :=
  cequiv e (by
    intro n x
    change e (n+1) (d C n ((e n).symm (e n x))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl)
lemma back (f : CochainMap C D) (g : CochainMap D C)
    (h : ∀ n x, (g.f n).toFun ((f.f n).toFun x) = x) (n) :
    LeftInverse (co g n) (co f n) := by
  intro x
  induction x using Quot.ind with | _ z =>
  apply congrArg (cohomClass (C := C) (n := n))
  exact Subtype.ext (h n z.val)
def ke (C D : CochainComplex k) (n) := LinearEquiv.ofBijective (kap C D n) (kb C D n)
def induced (e : CochainEquiv (tot C D) C') (n) : KLinEquiv (kunnethDomain C D n) (hh C' n) :=
  iso ((ke C D n).trans (LinearEquiv.ofBijective (co e.toMap n)
    ⟨(back _ _ e.left_inv n).injective,(back _ _ e.right_inv n).surjective⟩))

abbrev P (k : Type) [Field k] := Poly1 k
abbrev Bv (k : Type) [Field k] := Poly2 k
def mulP (x y : (P k).carrier) : (Bv k).carrier :=
  ⟨fun i j => x.val i * y.val j, by
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    refine ⟨a+b, fun i j h => ?_⟩
    dsimp only
    rcases h with h|h
    · rw [ha i (by omega), zero_mul]
    · rw [hb j (by omega), mul_zero]⟩

def mu (k : Type) [Field k] : L (KTensor (P k) (P k)) (Bv k) :=
  lin (KTensor.lift mulP
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => mul_left_comm _ _ _)))

def coeff (k : Type) [Field k] (i : ℕ) : (P k).carrier →ₗ[k] k :=
  ⟨⟨fun f => f.val i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def slice (k : Type) [Field k] (i : ℕ) : L (Bv k) (P k) :=
  lin ⟨fun f => ⟨f.val i, by
    obtain ⟨N,h⟩ := f.property
    exact ⟨N,fun j hj => h i j (.inr hj)⟩⟩, fun _ _ => rfl, fun _ _ => rfl⟩
def sumP (k : Type) [Field k] (n : ℕ) : L (Bv k) (KTensor (P k) (P k)) :=
  ∑ i ∈ Finset.range n, lin (show KLinMap (Bv k) (KTensor (P k) (P k)) from
    ⟨fun f => t (mono1 i) (slice k i f),
      fun x y => tb (mono1 i) (slice k i x) (slice k i y), fun r x => tt r (mono1 i) (slice k i x)⟩)
lemma expP (x : (KTensor (P k) (P k)).carrier) :
    ∃ n : ℕ, ∀ m ≥ n, sumP k m (mu k x) = x := by
  induction x using tind with
  | z => exact ⟨0,by simp⟩
  | a x y hx hy =>
    obtain ⟨n,h⟩ := hx
    obtain ⟨m,g⟩ := hy
    exact ⟨n+m,fun l hl => by rw [map_add, map_add, h l (by omega), g l (by omega)]⟩
  | s a x hx =>
    obtain ⟨n,h⟩ := hx
    exact ⟨n,fun m hm => by rw [map_smul, map_smul, h m hm]⟩
  | p x y =>
    obtain ⟨n,h⟩ := x.property
    refine ⟨n,fun m hm => ?_⟩
    let f : L (P k) (KTensor (P k) (P k)) :=
      lin ⟨fun z => t z y, fun _ _ => ta _ _ _, fun r x => ts r x y⟩
    have e : (∑ i ∈ Finset.range m, x.val i • (mono1 i : (P k).carrier)) = x := by
      apply Subtype.ext
      funext a
      change coeff k a (∑ i ∈ Finset.range m, x.val i • (mono1 i : (P k).carrier)) = x.val a
      rw [map_sum, Finset.sum_eq_single a]
      · change x.val a * (if a=a then 1 else 0) = _
        simp
      · intro i _ hi
        change x.val i * (if a=i then 1 else 0) = 0
        simp [hi.symm]
      · intro ha
        rw [h a (by simp at ha; omega), zero_smul, map_zero]
    refine Eq.trans ?_ (congrArg f e)
    rw [sumP, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change t (mono1 i) (x.val i • y) = t (x.val i • (mono1 i : (P k).carrier)) y
    rw [ts, tt]
lemma mub (k : Type) [Field k] : Bijective (mu k) := by
  constructor
  · intro x y he
    obtain ⟨n,h⟩ := expP x
    obtain ⟨m,g⟩ := expP y
    rw [← h (n+m) (by omega), ← g (n+m) (by omega), he]
  · intro y
    obtain ⟨n,h⟩ := y.property
    refine ⟨sumP k n y, ?_⟩
    apply Subtype.ext
    funext a b
    change coeff k b (slice k a (mu k (sumP k n y))) = y.val a b
    rw [sumP, LinearMap.sum_apply, map_sum, map_sum, map_sum, Finset.sum_eq_single a]
    · change (if a=a then (1:k) else 0) * y.val a b = _
      simp
    · intro i _ hi
      change (if a=i then (1:k) else 0) * y.val i b = 0
      simp [hi.symm]
    · intro ha
      change (if a=a then (1:k) else 0) * y.val a b = 0
      rw [h a b (.inl (by simp at ha; omega)), mul_zero]

abbrev T (k : Type) [Field k] := tot (a1DeRham k) (a1DeRham k)
abbrev Fp (k : Type) [Field k] := row (box (a1DeRham k) (a1DeRham k))
lemma vanish (i j : ℕ) (h : 2 ≤ i ∨ 2 ≤ j)
    (x : (box (a1DeRham k) (a1DeRham k) i j).carrier) : x = 0 := by
  induction x using tind with
  | z => rfl
  | a x y hx hy => rw [hx,hy,zero_add]
  | s a x hx => rw [hx,smul_zero]
  | p x y =>
    rcases h with h|h
    · match i with
      | 0 | 1 => omega
      | _+2 => exact tz y
    · match j with
      | 0 | 1 => omega
      | _+2 => exact zt x

def plane (k : Type) [Field k] : ∀ n, L ((T k).obj n) ((a2DeRham k).obj n)
  | 0 => (mu k).comp (ev (Fp k 0) 0)
  | 1 => lin ⟨fun x i => if i.val = 0 then mu k (x 1) else mu k (x 0),
      by
        intro x y
        funext i
        change (if i.val = 0 then mu k (x 1 + y 1) else mu k (x 0 + y 0)) =
          (if i.val = 0 then mu k (x 1) else mu k (x 0)) + (if i.val = 0 then mu k (y 1) else mu k (y 0))
        split <;> exact (mu k).map_add _ _,
      by
        intro a x
        funext i
        change (if i.val = 0 then mu k (a • x 1) else mu k (a • x 0)) =
          a • (if i.val = 0 then mu k (x 1) else mu k (x 0))
        split <;> exact (mu k).map_smul _ _⟩
  | 2 => (mu k).comp (ev (Fp k 2) 1)
  | _+3 => 0

lemma planeB (k : Type) [Field k] : ∀ n, Bijective (plane k n)
  | 0 => by
    constructor
    · intro x y h
      funext i
      fin_cases i
      exact (mub k).1 h
    · intro y
      obtain ⟨x,rfl⟩ := (mub k).2 y
      exact ⟨inc (Fp k 0) 0 x, congrArg (mu k) (same (F := Fp k 0) 0 x)⟩
  | 1 => by
    constructor
    · intro x y h
      funext i
      fin_cases i
      · exact (mub k).1 (congrFun h 1)
      · exact (mub k).1 (congrFun h 0)
    · intro y
      obtain ⟨a,ha⟩ := (mub k).2 (y 0)
      obtain ⟨b,hb⟩ := (mub k).2 (y 1)
      refine ⟨inc (Fp k 1) 1 a + inc (Fp k 1) 0 b, ?_⟩
      funext i
      fin_cases i
      · change mu k (a + 0) = y 0
        rw [add_zero, ha]
      · change mu k (0 + b) = y 1
        rw [zero_add, hb]
  | 2 => by
    constructor
    · intro x y h
      funext i
      by_cases e : i = 1
      · subst i; exact (mub k).1 h
      · have a : ∀ z : ((T k).obj 2).carrier, z i = 0 :=
          fun z => vanish i (2-i.val) (by have : i.val ≠ 1 := fun h => e (Fin.ext h); omega) (z i)
        exact (a x).trans (a y).symm
    · intro y
      obtain ⟨x,rfl⟩ := (mub k).2 y
      exact ⟨inc (Fp k 2) 1 x, congrArg (mu k) (same (F := Fp k 2) 1 x)⟩
  | n+3 => by
    constructor
    · intro x y _
      funext i
      have a : ∀ z : ((T k).obj (n+3)).carrier, z i = 0 :=
        fun z => vanish i (n+3-i.val) (by omega) (z i)
      exact (a x).trans (a y).symm
    · exact fun _ => ⟨0,rfl⟩

abbrev PP (k : Type) [Field k] := KTensor (P k) (P k)
abbrev der (k : Type) [Field k] : L (P k) (P k) := d (a1DeRham k) 0
abbrev dx (k : Type) [Field k] := tm (der k) (idL (P k))
abbrev dy (k : Type) [Field k] := tm (idL (P k)) (der k)
def mc (k : Type) [Field k] (i j : ℕ) := (coeff k j).comp ((slice k i).comp (mu k))
lemma dxm (x : (PP k).carrier) (i j : ℕ) :
    mc k i j (dx k x) = ((i+1 : ℕ) : k) * mc k (i+1) j x := by
  induction x using tind with
  | z => simp
  | a x y hx hy => rw [map_add,map_add,map_add,hx,hy,mul_add]
  | s a x hx => rw [map_smul,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]
  | p x y => exact mul_assoc (((i+1 : ℕ) : k)) (x.val (i+1)) (y.val j)
lemma dym (x : (PP k).carrier) (i j : ℕ) :
    mc k i j (dy k x) = ((j+1 : ℕ) : k) * mc k i (j+1) x := by
  induction x using tind with
  | z => simp
  | a x y hx hy => rw [map_add,map_add,map_add,hx,hy,mul_add]
  | s a x hx => rw [map_smul,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]
  | p x y => exact mul_left_comm (x.val i) (((j+1 : ℕ) : k)) (y.val (j+1))

lemma planeComm (k : Type) [Field k] : ∀ n x,
    d (a2DeRham k) n (plane k n x) = plane k (n+1) (d (T k) n x)
  | 0, x => by
    let a : (PP k).carrier := x 0
    funext l
    fin_cases l
    · change (d (a2DeRham k) 0 (mu k a)) 0 = mu k (dx k a + 0)
      rw [add_zero]
      exact Subtype.ext (funext fun i => funext fun j => (dxm a i j).symm)
    · change (d (a2DeRham k) 0 (mu k a)) 1 = mu k (0 + (1:k) • dy k a)
      rw [zero_add ((1:k) • dy k a), one_smul]
      exact Subtype.ext (funext fun i => funext fun j => (dym a i j).symm)
  | 1, x => by
    let a : (PP k).carrier := x 0
    let b : (PP k).carrier := x 1
    apply Subtype.ext
    funext i j
    change ((i+1 : ℕ) : k) * mc k (i+1) j a + -(((j+1 : ℕ) : k) * mc k i (j+1) b) =
      mc k i j (dx k a + (-1:k) • dy k b)
    rw [neg_one_smul, map_add, map_neg, dxm, dym]
  | 2, _ => rfl
  | _+3, _ => rfl

def affine (k : Type) [Field k] : CochainEquiv (T k) (a2DeRham k) :=
  cequiv (fun n => LinearEquiv.ofBijective (plane k n) (planeB k n)) (planeComm k)

lemma independent {N : ℕ} (v : Fin N → A.carrier) (f : Fin N → A.carrier →ₗ[k] k)
    (h : ∀ i j, f i (v j) = if i=j then 1 else 0) : KLinIndep A v := by
  intro c hc i
  rw [sumK] at hc
  change (∑ j, c j • v j) = 0 at hc
  have e := congrArg (f i) hc
  rw [map_sum,map_zero] at e
  simpa [map_smul,h] using e

lemma posChar (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p) (hz : (p:k) = 0) (N : ℕ) :
    (∃ z : Fin N → (Z (a1DeRham k) 0).carrier,
      (∀ j, (z j).val = mono1 (p*j.val)) ∧ KLinIndep (hh (a1DeRham k) 0) (fun j => cohomClass (z j))) ∧
    (∃ z : Fin N → (Z (a1DeRham k) 1).carrier,
      (∀ j, (z j).val = mono1 (p*j.val+(p-1))) ∧ KLinIndep (hh (a1DeRham k) 1) (fun j => cohomClass (z j))) := by
  have eq (i j : Fin N) : p*i.val = p*j.val ↔ i=j :=
    (Nat.mul_right_inj (by omega : p ≠ 0)).trans Fin.val_inj
  constructor
  · have cyc (j : Fin N) : (cocycles (a1DeRham k) 0).mem (mono1 (p*j.val)) := by
      apply Subtype.ext
      funext l
      change ((l+1:ℕ):k) * (if l+1=p*j.val then 1 else 0) = 0
      split
      · rename_i h
        rw [h, Nat.cast_mul, hz, zero_mul, zero_mul]
      · rw [mul_zero]
    refine ⟨fun j => ⟨_,cyc j⟩, fun _ => rfl, ?_⟩
    apply independent _ (fun i => (coeff k (p*i.val)).comp (rep (a1DeRham k) 0))
    intro i j
    change coeff k (p*i.val) (mono1 (p*j.val) - (0 : (P k).carrier)) = _
    rw [sub_zero]
    change (if p*i.val = p*j.val then (1:k) else 0) = _
    simp only [eq]
  · let m := fun j : Fin N => p*j.val+(p-1)
    have h (i : Fin N) (x : (P k).carrier) : coeff k (m i) (der k x) = 0 := by
      change ((m i+1:ℕ):k) * x.val (m i+1) = 0
      rw [show m i + 1 = p*i.val+p by unfold m; omega, Nat.cast_add, Nat.cast_mul, hz]
      simp
    refine ⟨fun j => ⟨mono1 (m j), rfl⟩, fun _ => rfl, ?_⟩
    apply independent _ (fun i => (coeff k (m i)).comp (rep (a1DeRham k) 1))
    intro i j
    change coeff k (m i) (mono1 (m j) - der k (s (a1DeRham k) 0 (mono1 (m j)))) = _
    rw [map_sub,h i (s (a1DeRham k) 0 (mono1 (m j))),sub_zero]
    change (if m i = m j then (1:k) else 0) = _
    simp only [m, Nat.add_right_cancel_iff, eq]

def zeroMap (C D : CochainComplex k) : CochainMap C D :=
  ⟨fun _ => kl 0, fun n _ => (d D n).map_zero⟩
def cover (k : Type) [Field k] : FiniteAffineDeRhamCover k 2 where
  omega _ t := if ∀ i, t i = 0 then a1DeRham k else
    if ∀ i, t i = 1 then a1DeRham k else gmDeRham k
  res _ _ := zeroMap _ _
  res_comp _ _ _ _ _ _ := rfl
lemma coverP (k : Type) [Field k] : IsP1Cover (cover k) := by
  intro p t
  rfl

end OMA.S_mo_429395.Sol
open OMA.S_mo_429395 OMA.S_mo_429395.Sol

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_429395.main := by
  intro k inst
  refine ⟨?_, ?_, ?_, ?_, cover k, coverP k⟩
  · intro C D
    refine ⟨(tot C D).d_comp_d, fun n => ⟨kl (kap C D n), canon C D n, bi.mpr (kb C D n)⟩, ?_⟩
    intro W Z f g hf hg n
    exact ⟨iso (((ke C D n).trans (eqv g hg n).symm).trans (eqv f hf n))⟩
  · intro C C' D D' f g hf hg _ _
    exact ⟨mult f g, fun _ => rfl, quasi f g hf hg⟩
  · intro m n U V
    let C := tot (ce U) (ce V)
    let W := transport C (prodCechDeRhamObj U V) (productE U V)
    let e := move C (prodCechDeRhamObj U V) (productE U V)
    exact ⟨(ce U).d_comp_d, (ce V).d_comp_d, W.d, W.d_comp_d, C.d_comp_d,
      ⟨e⟩, fun n => ⟨induced (C := ce U) (D := ce V) e n⟩⟩
  · exact ⟨⟨(T k).d_comp_d, ⟨affine k⟩,
      fun n => ⟨induced (C := a1DeRham k) (D := a1DeRham k) (affine k) n⟩⟩, posChar k⟩
