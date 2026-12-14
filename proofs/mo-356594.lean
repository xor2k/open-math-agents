import OMAStatements.S_mo_356594
import Mathlib
open OMA.S_mo_356594
namespace H
variable {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
instance (S : CommRingData) : Zero S.Carrier := ⟨S.zero⟩
instance (S : CommRingData) : One S.Carrier := ⟨S.one⟩
instance (S : CommRingData) : Add S.Carrier := ⟨S.add⟩
instance (S : CommRingData) : Neg S.Carrier := ⟨S.neg⟩
instance (S : CommRingData) : Mul S.Carrier := ⟨S.mul⟩
lemma mz (S : CommRingData) (x : S.Carrier) : S.mul x S.zero = S.zero := by
  let y := S.mul x S.zero
  have e : y = S.add y y := by unfold y; rw [← S.mul_add, S.zero_add]
  calc
    y = S.add (S.add y y) (S.neg y) := by rw [S.add_assoc, S.add_neg, S.add_comm, S.zero_add]
    _ = S.zero := by rw [← e, S.add_neg]

instance (S : CommRingData) : CommRing S.Carrier where
  zero := S.zero
  one := S.one
  add := S.add
  mul := S.mul
  neg := S.neg
  add_assoc := S.add_assoc
  add_comm := S.add_comm
  zero_add := S.zero_add
  add_zero x := (S.add_comm _ _).trans (S.zero_add _)
  neg_add_cancel x := (S.add_comm _ _).trans (S.add_neg _)
  mul_assoc := S.mul_assoc
  mul_comm := S.mul_comm
  one_mul := S.one_mul
  mul_one x := (S.mul_comm _ _).trans (S.one_mul _)
  left_distrib := S.mul_add
  right_distrib x y z := by
    change S.mul (S.add x y) z = S.add (S.mul x z) (S.mul y z)
    rw [S.mul_comm, S.mul_add, S.mul_comm z, S.mul_comm z]
  zero_mul x := (S.mul_comm _ _).trans (mz _ _)
  mul_zero := mz _
  nsmul := nsmulRec
  zsmul := zsmulRec

abbrev V (R : CommRingData) (d : Nat) := Fin d → R.Carrier
lemma fs {n} (f : Fin n → R.Carrier) : rFinSum R f = ∑ i, f i := by
  induction n with
  | zero => simp [rFinSum]; rfl
  | succ n ih => rw [rFinSum, ih, Fin.sum_univ_succ]; rfl
lemma pair (u v : V R d) : vecPair R u v = ∑ i, u i * v i := fs _
abbrev E (R : CommRingData) (d : Nat) := stdBasis R d
lemma eb (i j : Fin d) : E R d i j = if i = j then 1 else 0 := rfl
lemma pe (u : V R d) (i) : vecPair R u (E R d i) = u i := by simp [pair, eb]
lemma expansion (u : V R d) : ∑ i, u i • E R d i = u := by
  ext j
  simp [Finset.sum_apply, eb]
def ml (A : FinFreeAlg R d) (a : V R d) : V R d →ₗ[R.Carrier] V R d :=
  { toFun := A.mul a
    map_add' := A.mul_add a
    map_smul' := fun r x => A.mul_smul r a x }
def mr (A : FinFreeAlg R d) (a : V R d) : V R d →ₗ[R.Carrier] V R d :=
  { toFun := fun x => A.mul x a
    map_add' := fun x y => A.add_mul x y a
    map_smul' := fun r x => A.smul_mul r x a }
lemma eval (f : V R d →ₗ[R.Carrier] V R d) (p x : V R d) :
    vecPair R (fun i => vecPair R p (f (E R d i))) x = vecPair R p (f x) := by
  conv_rhs => rw [← expansion x, map_sum]
  simp only [pair, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_comm]
lemma pa (x y z : V R d) : vecPair R (x+y) z = vecPair R x z + vecPair R y z := by
  simp [pair, add_mul, Finset.sum_add_distrib]
lemma pb (x y z : V R d) : vecPair R x (y+z) = vecPair R x y + vecPair R x z := by
  simp [pair, mul_add, Finset.sum_add_distrib]
lemma dl (a p x : V R d) : vecPair R (daLeftAct A a p) x = vecPair R p (A.mul x a) :=
  eval (mr A a) p x
lemma dr (p a x : V R d) : vecPair R (daRightAct A p a) x = vecPair R p (A.mul a x) :=
  eval (ml A a) p x
lemma lc (r : R.Carrier) (p : V R d) :
    daLeftAct A (vecSmul R r A.one) p = r • p := by
  funext i
  unfold daLeftAct
  rw [A.mul_smul, A.mul_one]
  change vecPair R p (r • E R d i) = r * p i
  simp [pair, eb, mul_comm]
lemma rc (r : R.Carrier) (p : V R d) :
    daRightAct A p (vecSmul R r A.one) = r • p := by
  funext i
  unfold daRightAct
  rw [A.smul_mul, A.one_mul]
  change vecPair R p (r • E R d i) = r * p i
  simp [pair, eb, mul_comm]

abbrev D (A : FinFreeAlg R d) : Bimod A where
  Carrier := V R d
  zero := 0
  add := (· + ·)
  lsmul := daLeftAct A
  rsmul := daRightAct A
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  lsmul_add a p q := funext fun _ => pa _ _ _
  rsmul_add p q a := funext fun _ => pa _ _ _
  add_lsmul a b p := by funext i; unfold daLeftAct; rw [A.mul_add]; exact pb _ _ _
  add_rsmul p a b := by funext i; unfold daRightAct; rw [A.add_mul]; exact pb _ _ _
  lsmul_zero a := by ext; simp [daLeftAct, pair]
  rsmul_zero a := by ext; simp [daRightAct, pair]
  zero_lsmul p := by
    funext i
    change vecPair R p (ml A (E R d i) 0) = 0
    simp [pair]
  zero_rsmul p := by
    funext i
    change vecPair R p (mr A (E R d i) 0) = 0
    simp [pair]
  lsmul_mul a b p := by
    funext i
    change vecPair R p _ = vecPair R (daLeftAct A b p) _
    rw [dl, A.mul_assoc]
  rsmul_mul p a b := by
    funext i
    change vecPair R p _ = vecPair R (daRightAct A p a) _
    rw [dr, A.mul_assoc]
  one_lsmul p := by funext i; unfold daLeftAct; rw [A.mul_one]; exact pe _ _
  rsmul_one p := by funext i; unfold daRightAct; rw [A.one_mul]; exact pe _ _
  lr_assoc a p b := by
    funext i
    change vecPair R (daRightAct A p b) _ = vecPair R (daLeftAct A a p) _
    rw [dr, dl, A.mul_assoc]
  r_central r p := (lc r p).trans (rc r p).symm

abbrev ac {α : Type} (z : α) (f : α → α → α)
    (a : ∀ x y t, f (f x y) t = f x (f y t))
    (b : ∀ x, f z x = x) (c : ∀ x y, f x y = f y x) : AddCommMonoid α :=
  letI : Zero α := ⟨z⟩
  letI : Add α := ⟨f⟩
  { add_assoc := a, zero_add := b, add_comm := c
    add_zero := fun x => (c x z).trans (b x), nsmul := nsmulRec }

variable (X : Bimod A) (M : LeftMod A)
instance : AddCommMonoid X.Carrier := ac X.zero X.add X.add_assoc X.zero_add X.add_comm
instance : AddCommMonoid M.Carrier :=
  ac M.inst.zero M.inst.add M.inst.add_assoc M.inst.zero_add M.inst.add_comm

section
variable {α : Type} (r : List α → List α → Prop)
abbrev qa (re : ∀ l, r l l) (co : ∀ {l k u v}, r l k → r u v → r (l ++ u) (k ++ v))
    (cm : ∀ l k, r (l ++ k) (k ++ l)) : AddCommMonoid (Quot r) :=
  let f := fun x y : Quot r => Quot.lift (fun l =>
    Quot.lift (fun k => Quot.mk r (l ++ k))
      (fun _ _ h => Quot.sound (co (re l) h)) y)
      (fun _ _ h => Quot.inductionOn y fun k => Quot.sound (co h (re k))) x
  ac (Quot.mk r []) f
    (by intro x y z; induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
        exact congrArg (Quot.mk r) (List.append_assoc _ _ _))
    (by intro x; induction x using Quot.ind; rfl)
    (by intro x y; induction x using Quot.ind; induction y using Quot.ind; exact Quot.sound (cm _ _))
end
instance {α β} (N : RightAct R d α) (L : LeftAct R d β) : AddCommMonoid (TensA N L) :=
  qa _ TensARel.refl TensARel.append_cong TensARel.append_comm
instance : AddCommMonoid (NuAe A X) :=
  qa _ NuAeRel.refl NuAeRel.append_cong NuAeRel.append_comm

abbrev T := TensA X.toRightAct M.inst.toLeftAct
abbrev t (x : X.Carrier) (m : M.Carrier) : T X M := tensAPure x m
abbrev W (R : CommRingData) (d : Nat) := Fin d → V R d
abbrev n (w : W R d) (x : X.Carrier) : NuAe A X := nuAePure w x
lemma t1 (x x' : X.Carrier) (y : M.Carrier) :
    t X M (x+x') y = t X M x y + t X M x' y :=
  Quot.sound (TensARel.add_left x x' y)
lemma t2 (x : X.Carrier) (y y' : M.Carrier) :
    t X M x (y+y') = t X M x y + t X M x y' :=
  Quot.sound (TensARel.add_right x y y')
lemma t3 (y : M.Carrier) : t X M 0 y = 0 := Quot.sound (TensARel.zero_left y)
lemma t4 (x : X.Carrier) : t X M x 0 = 0 := Quot.sound (TensARel.zero_right x)
lemma t5 (x : X.Carrier) (a : V R d) (y : M.Carrier) :
    t X M (X.rsmul x a) y = t X M x (M.inst.lsmul a y) :=
  Quot.sound (TensARel.act_bal x a y)
lemma tind {P : T X M → Prop} (z : T X M) (hz : P 0)
    (hp : ∀ x y, P (t X M x y)) (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  induction z using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact hz
    | cons h l ih => exact ha _ _ (hp h.1 h.2) ih

def tlift {C : Type} [AddCommMonoid C] (f : X.Carrier → M.Carrier → C)
    (h1 : ∀ x x' y, f (x+x') y = f x y + f x' y)
    (h2 : ∀ x y y', f x (y+y') = f x y + f x y')
    (h3 : ∀ y, f 0 y = 0) (h4 : ∀ x, f x 0 = 0)
    (h5 : ∀ x a y, f (X.rsmul x a) y = f x (M.inst.lsmul a y)) : T X M →+ C := by
  let F := fun l : List (X.Carrier × M.Carrier) => (l.map (Function.uncurry f)).sum
  have hh : ∀ l k, TensARel X.toRightAct M.inst.toLeftAct l k → F l = F k := by
    intro l k e
    induction e with
    | refl => rfl
    | symm _ h => exact h.symm
    | trans _ _ h i => exact h.trans i
    | append_cong _ _ h i => simp only [F, List.map_append, List.sum_append] at *; rw [h,i]
    | append_comm => simp [F, add_comm]
    | add_left => exact (add_zero _).trans ((h1 _ _ _).trans (congrArg (_ + ·) (add_zero _).symm))
    | add_right => exact (add_zero _).trans ((h2 _ _ _).trans (congrArg (_ + ·) (add_zero _).symm))
    | zero_left => exact (add_zero _).trans (h3 _)
    | zero_right => exact (add_zero _).trans (h4 _)
    | act_bal => exact congrArg (· + 0) (h5 _ _ _)
  exact ⟨⟨Quot.lift F hh, rfl⟩, by
    intro x y
    induction x using Quot.ind with
    | _ l =>
      induction y using Quot.ind with
      | _ k => change F (l ++ k) = F l + F k; simp [F]⟩
lemma tbeta {C : Type} [AddCommMonoid C] (f : X.Carrier → M.Carrier → C)
    (a b c e h) (x y) : tlift X M f a b c e h (t X M x y) = f x y := add_zero _

lemma n1 (x x' : W R d) (y : X.Carrier) :
    n X (x+x') y = n X x y + n X x' y :=
  Quot.sound (NuAeRel.add_left x x' y)
lemma n2 (x : W R d) (y y' : X.Carrier) :
    n X x (y+y') = n X x y + n X x y' :=
  Quot.sound (NuAeRel.add_right x y y')
lemma n3 (y : X.Carrier) : n X 0 y = 0 := Quot.sound (NuAeRel.zero_left y)
lemma n4 (x : W R d) : n X x 0 = 0 := Quot.sound (NuAeRel.zero_right x)
lemma n5 (x : W R d) (a b : V R d) (y : X.Carrier) :
    n X (daeRightAct A x a b) y = n X x (X.lsmul a (X.rsmul y b)) :=
  Quot.sound (NuAeRel.act_bal x a b y)
lemma nind {P : NuAe A X → Prop} (z : NuAe A X) (hz : P 0)
    (hp : ∀ x y, P (n X x y)) (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  induction z using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact hz
    | cons h l ih => exact ha _ _ (hp h.1 h.2) ih

def nlift {C : Type} [AddCommMonoid C] (f : W R d → X.Carrier → C)
    (h1 : ∀ x x' y, f (x+x') y = f x y + f x' y)
    (h2 : ∀ x y y', f x (y+y') = f x y + f x y')
    (h3 : ∀ y, f 0 y = 0) (h4 : ∀ x, f x 0 = 0)
    (h5 : ∀ x a b y, f (daeRightAct A x a b) y = f x (X.lsmul a (X.rsmul y b))) : NuAe A X →+ C := by
  let F := fun l : List (W R d × X.Carrier) => (l.map (Function.uncurry f)).sum
  have hh : ∀ l k, NuAeRel A X l k → F l = F k := by
    intro l k e
    induction e with
    | refl => rfl
    | symm _ h => exact h.symm
    | trans _ _ h i => exact h.trans i
    | append_cong _ _ h i => simp only [F, List.map_append, List.sum_append] at *; rw [h,i]
    | append_comm => simp [F, add_comm]
    | add_left => exact (add_zero _).trans ((h1 _ _ _).trans (congrArg (_ + ·) (add_zero _).symm))
    | add_right => exact (add_zero _).trans ((h2 _ _ _).trans (congrArg (_ + ·) (add_zero _).symm))
    | zero_left => exact (add_zero _).trans (h3 _)
    | zero_right => exact (add_zero _).trans (h4 _)
    | act_bal => exact congrArg (· + 0) (h5 _ _ _ _)
  exact ⟨⟨Quot.lift F hh, rfl⟩, by
    intro x y
    induction x using Quot.ind with
    | _ l =>
      induction y using Quot.ind with
      | _ k => change F (l ++ k) = F l + F k; simp [F]⟩
lemma nbeta {C : Type} [AddCommMonoid C] (f : W R d → X.Carrier → C)
    (a b c e h) (x y) : nlift X f a b c e h (n X x y) = f x y := add_zero _

lemma xa (a : V R d) (x y : X.Carrier) : X.lsmul a (x+y) = X.lsmul a x + X.lsmul a y := X.lsmul_add _ _ _
lemma xb (a : V R d) : X.lsmul a 0 = 0 := X.lsmul_zero _
lemma xc (x y : X.Carrier) (a : V R d) : X.rsmul (x+y) a = X.rsmul x a + X.rsmul y a := X.rsmul_add _ _ _
lemma xd (a : V R d) : X.rsmul 0 a = 0 := X.rsmul_zero _
lemma xe (x y : X.Carrier) : X.add x y = x+y := rfl
lemma ma (x y : M.Carrier) : M.inst.add x y = x+y := rfl
lemma mb : M.inst.zero = 0 := rfl
lemma xf : X.zero = 0 := rfl
def act (a : V R d) : T X M →+ T X M :=
  tlift X M (fun x m => t X M (X.lsmul a x) m)
    (by intros; rw [xa,t1]) (by intros; rw [t2])
    (by intros; rw [xb,t3]) (by intros; rw [t4])
    (by intros; rw [X.lr_assoc,t5])
lemma ap (a x m) : act X M a (t X M x m) = t X M (X.lsmul a x) m := by
  unfold act; rw [tbeta]
abbrev tensor : LeftMod A where
  Carrier := T X M
  inst := {
    zero := 0
    add := (· + ·)
    lsmul := fun a => act X M a
    add_assoc := add_assoc
    zero_add := zero_add
    add_comm := add_comm
    lsmul_add := fun _ => map_add _
    lsmul_zero := fun _ => map_zero _
    add_lsmul := by
      intro a b z
      induction z using tind X M with
      | hz => simp
      | hp => rw [ap,X.add_lsmul,xe,t1,ap,ap]
      | ha _ _ h k => simp only [map_add,h,k]; exact add_add_add_comm _ _ _ _
    zero_lsmul := by
      intro z
      induction z using tind X M with
      | hz => simp
      | hp => rw [ap,X.zero_lsmul,xf,t3]
      | ha _ _ h k => simp only [map_add,h,k,zero_add]
    lsmul_mul := by
      intro a b z
      induction z using tind X M with
      | hz => simp
      | hp => rw [ap,X.lsmul_mul,ap,ap]
      | ha _ _ h k => simp only [map_add,h,k]
    one_lsmul := by
      intro z
      induction z using tind X M with
      | hz => simp
      | hp => rw [ap,X.one_lsmul]
      | ha _ _ h k => simp only [map_add,h,k] }
lemma tp (a x m) : (tensor X M).inst.lsmul a (t X M x m) =
    t X M (X.lsmul a x) m := ap _ _ _ _ _

def box (p q : V R d) : W R d := fun i j => p i * q j
lemma badd (p q r : V R d) : box (p+q) r = box p r + box q r := by ext; simp [box, add_mul]
lemma bz (p : V R d) : box 0 p = 0 := by ext; simp [box]
lemma b2 (p q r : V R d) : box p (q+r) = box p q + box p r := by ext; simp [box, mul_add]
lemma b0 (p : V R d) : box p 0 = 0 := by ext; simp [box]
lemma bs (r : R.Carrier) (p q : V R d) : box (r • p) q = box p (r • q) := by
  ext; simp [box, mul_left_comm, mul_assoc]
lemma wind {P : W R d → Prop} (w : W R d) (hz : P 0)
    (hp : ∀ p q, P (box p q)) (ha : ∀ x y, P x → P y → P (x+y)) : P w := by
  have e : ∑ i, box (E R d i) (w i) = w := by ext; simp [Finset.sum_apply,box,eb]
  rw [← e]
  exact Finset.sum_induction _ _ ha hz (fun _ _ => hp _ _)
lemma mat (w : W R d) (u v : V R d) :
    matPair R w u v = ∑ i, ∑ j, w i j * (u i * v j) := by simp only [matPair,fs]; rfl
lemma mbox (p q u v : V R d) :
    matPair R (box p q) u v = vecPair R p u * vecPair R q v := by
  simp only [mat,box,pair,Finset.mul_sum,mul_left_comm,mul_comm]
  rw [Finset.sum_comm]
lemma ra (w z : W R d) (a b) : daeRightAct A (w+z) a b =
    daeRightAct A w a b + daeRightAct A z a b := by
  ext; simp [daeRightAct,mat,add_mul,Finset.sum_add_distrib]
lemma rz (a b) : daeRightAct A 0 a b = 0 := by ext; simp [daeRightAct,mat]
lemma la (a b) (w z : W R d) : daeLeftAct A a b (w+z) =
    daeLeftAct A a b w + daeLeftAct A a b z := by
  ext; simp [daeLeftAct,mat,add_mul,Finset.sum_add_distrib]
lemma lz (a b) : daeLeftAct A a b 0 = 0 := by ext; simp [daeLeftAct,mat]
lemma rr (p q : V R d) (a b) : daeRightAct A (box p q) a b =
    box ((D A).rsmul p a) ((D A).lsmul b q) := by funext i j; exact mbox _ _ _ _
lemma ll (a b) (p q : V R d) : daeLeftAct A a b (box p q) =
    box ((D A).lsmul a p) ((D A).rsmul q b) := by funext i j; exact mbox _ _ _ _
lemma lbox (a) (p q : V R d) : daeLeftAct A a A.one (box p q) =
    box ((D A).lsmul a p) q := by rw [ll,(D A).rsmul_one]
lemma rbox (b) (p q : V R d) : daeLeftAct A A.one b (box p q) =
    box p ((D A).rsmul q b) := by rw [ll,(D A).one_lsmul]
def side (a b : V R d) : NuAe A X →+ NuAe A X :=
  nlift X (fun w x => n X (daeLeftAct A a b w) x)
    (by intros; rw [la,n1]) (by intros; rw [n2])
    (by intros; rw [lz,n3]) (by intros; rw [n4])
    (by
      intro w c e x
      rw [← n5]
      induction w using wind with
      | hz => rw [rz,lz,rz]
      | hp => rw [rr,ll,ll,rr,(D A).lr_assoc,(D A).lr_assoc]
      | ha _ _ h i => rw [ra,la,la,ra,n1,n1,h,i])
lemma sp (a b w x) : side X a b (n X w x) = n X (daeLeftAct A a b w) x := by
  unfold side; rw [nbeta]
lemma ni {P : NuAe A X → Prop} (z : NuAe A X) (hz : P 0)
    (hp : ∀ p q x, P (n X (box p q) x)) (ha : ∀ u v, P u → P v → P (u+v)) : P z := by
  refine nind X z hz (fun w x => ?_) ha
  induction w using wind with
  | hz => rw [n3]; exact hz
  | hp => apply hp
  | ha _ _ h k => rw [n1]; exact ha _ _ h k

lemma dcl (r : R.Carrier) (p : V R d) : (D A).lsmul (vecSmul R r A.one) p = r • p := lc _ _
lemma dcr (r : R.Carrier) (p : V R d) : (D A).rsmul p (vecSmul R r A.one) = r • p := rc _ _
lemma dn : (D A).zero = (0 : V R d) := rfl
lemma dp (p q : V R d) : (D A).add p q = p+q := rfl
abbrev B : Bimod A where
  Carrier := NuAe A X
  zero := 0
  add := (· + ·)
  lsmul := fun a => side X a A.one
  rsmul := fun z b => side X A.one b z
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  lsmul_add := fun _ => map_add _
  lsmul_zero := fun _ => map_zero _
  rsmul_add := fun _ _ _ => map_add _ _ _
  rsmul_zero := fun _ => map_zero _
  add_lsmul a b z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,lbox,(D A).add_lsmul,dp,badd,n1,sp,sp,lbox,lbox]
    | ha _ _ h k => simp only [map_add,h,k]; exact add_add_add_comm _ _ _ _
  add_rsmul z a b := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,rbox,(D A).add_rsmul,dp,b2,n1,sp,sp,rbox,rbox]
    | ha _ _ h k => simp only [map_add,h,k]; exact add_add_add_comm _ _ _ _
  zero_lsmul z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,lbox,(D A).zero_lsmul,dn,bz,n3]
    | ha _ _ h k => simp only [map_add,h,k,zero_add]
  zero_rsmul z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,rbox,(D A).zero_rsmul,dn,b0,n3]
    | ha _ _ h k => simp only [map_add,h,k,zero_add]
  lsmul_mul a b z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,lbox,(D A).lsmul_mul,sp,sp,lbox,lbox]
    | ha _ _ h k => simp only [map_add,h,k]
  rsmul_mul z a b := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,rbox,(D A).rsmul_mul,sp,sp,rbox,rbox]
    | ha _ _ h k => simp only [map_add,h,k]
  one_lsmul z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,lbox,(D A).one_lsmul]
    | ha _ _ h k => simp only [map_add,h,k]
  rsmul_one z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,rbox,(D A).rsmul_one]
    | ha _ _ h k => simp only [map_add,h,k]
  lr_assoc a z b := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,sp,rbox,lbox,sp,sp,lbox,rbox]
    | ha _ _ h k => simp only [map_add,h,k]
  r_central r z := by
    induction z using ni X with
    | hz => simp
    | hp => rw [sp,lbox,sp,rbox,dcl,dcr,bs]
    | ha _ _ h k => simp only [map_add,h,k]

abbrev U := tensor (D A) M
abbrev J := tensor X (U M)
abbrev K := tensor (D A) (J X M)
abbrev L := tensor (B X) M
abbrev k (p : V R d) (x : X.Carrier) (q : V R d) (m : M.Carrier) : T (D A) (J X M) :=
  t (D A) (J X M) p (t X (U M) x (t (D A) M q m))
abbrev l (p : V R d) (x : X.Carrier) (q : V R d) (m : M.Carrier) : T (B X) M :=
  t (B X) M (n X (box p q) x) m
lemma sh (r : R.Carrier) (p x q m) :
    k X M (r • p) x q m = k X M p x (r • q) m := by
  unfold k
  rw [← dcr (A := A), t5, tp, X.r_central, t5, tp, dcl]
def rows (m : M.Carrier) (w : W R d) (x : X.Carrier) : T (D A) (J X M) :=
  ∑ i, k X M (E R d i) x (w i) m
lemma rowbox (m p q x) : rows X M m (box p q) x = k X M p x q m := by
  let f : V R d →+ T (D A) (J X M) :=
    { toFun := fun u => k X M u x q m
      map_zero' := t3 _ _ _
      map_add' := fun _ _ => t1 _ _ _ _ _ }
  calc
    _ = ∑ i, f (p i • E R d i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (sh X M (p i) (E R d i) x q m).symm
    _ = _ := by rw [← map_sum, expansion]; rfl
lemma rowa (m w z x) : rows X M m (w+z) x = rows X M m w x + rows X M m z x := by
  unfold rows k
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  erw [Pi.add_apply,t1,t2,t2]
lemma rowz (m x) : rows X M m 0 x = 0 := by
  unfold rows k
  apply Finset.sum_eq_zero
  intros
  erw [Pi.zero_apply,t3,t4,t4]
def inner (m : M.Carrier) : NuAe A X →+ T (D A) (J X M) :=
  nlift X (rows X M m) (rowa X M m)
    (by intros; unfold rows k; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; erw [t1,t2])
    (rowz X M m)
    (by intros; unfold rows k; apply Finset.sum_eq_zero; intros; erw [t3,t4])
    (by
      intro w a b x
      induction w using wind with
      | hz => rw [rz,rowz,rowz]
      | ha _ _ h i => rw [ra,rowa,rowa,h,i]
      | hp p q =>
        rw [rr,rowbox,rowbox]
        unfold k
        erw [t5,tp,X.lr_assoc,t5,tp])
lemma ip (m p q x) : inner X M m (n X (box p q) x) = k X M p x q m := by
  unfold inner
  rw [nbeta,rowbox]
lemma bpr (p q x b) : (B X).rsmul (n X (box p q) x) b = n X (box p ((D A).rsmul q b)) x := by
  change side X A.one b _ = _
  rw [sp,rbox]
lemma bpl (a p q x) : (B X).lsmul a (n X (box p q) x) = n X (box ((D A).lsmul a p) q) x := by
  change side X a A.one _ = _
  rw [sp,lbox]
def forward : T (B X) M →+ T (D A) (J X M) :=
  tlift (B X) M (fun z m => inner X M m z)
    (fun _ _ _ => map_add _ _ _)
    (by
      intro z m m'
      induction z using ni X with
      | hz => simp
      | hp => rw [ip,ip,ip]; unfold k; erw [t2,t2,t2]
      | ha _ _ h i => rw [map_add,map_add,map_add,h,i,add_add_add_comm])
    (fun _ => map_zero _)
    (by
      intro z
      induction z using ni X with
      | hz => exact map_zero _
      | hp => rw [ip]; unfold k; erw [t4,t4,t4]
      | ha _ _ h i => rw [map_add,h,i,zero_add])
    (by
      intro z b m
      induction z using ni X with
      | hz => erw [xd,map_zero]
      | hp => rw [bpr,ip,ip]; unfold k; erw [t5]
      | ha _ _ h i => erw [xc,map_add,map_add,h,i])
lemma fp (p x q m) : forward X M (l X M p x q m) = k X M p x q m := by
  unfold forward l
  rw [tbeta,ip]
lemma nb (p q a b x) : n X (box ((D A).rsmul p a) ((D A).lsmul b q)) x =
    n X (box p q) (X.lsmul a (X.rsmul x b)) := by rw [← rr,n5]
lemma nb1 (p q a x) : n X (box ((D A).rsmul p a) q) x =
    n X (box p q) (X.lsmul a x) := by
  have h := nb X p q a A.one x
  rw [(D A).one_lsmul,X.rsmul_one] at h
  exact h
lemma nb2 (p q b x) : n X (box p ((D A).lsmul b q)) x =
    n X (box p q) (X.rsmul x b) := by
  have h := nb X p q A.one b x
  rw [(D A).rsmul_one,X.one_lsmul] at h
  exact h
def g1 (p : V R d) (x : X.Carrier) : T (D A) M →+ T (B X) M :=
  tlift (D A) M (l X M p x)
    (by intros; unfold l; erw [b2,n1,t1])
    (by intros; unfold l; rw [t2])
    (by intros; unfold l; erw [b0,n3,t3])
    (by intros; unfold l; rw [t4])
    (by intros; unfold l; rw [← bpr,t5])
lemma gp (p x q m) : g1 X M p x (t (D A) M q m) = l X M p x q m := by unfold g1; rw [tbeta]

def g2 (p : V R d) : T X (U M) →+ T (B X) M :=
  tlift X (U M) (fun x z => g1 X M p x z)
    (by
      intro u v z
      induction z using tind (D A) M with
      | hz => simp
      | hp => erw [gp,gp,gp]; unfold l; erw [n2,t1]
      | ha _ _ h i => erw [map_add,map_add,map_add,h,i,add_add_add_comm])
    (fun _ _ _ => map_add _ _ _)
    (by
      intro z
      induction z using tind (D A) M with
      | hz => exact map_zero _
      | hp => erw [gp]; unfold l; erw [n4,t3]
      | ha _ _ h i => erw [map_add,h,i,zero_add])
    (fun _ => map_zero _)
    (by
      intro u a z
      induction z using tind (D A) M with
      | hz => erw [LeftModOn.lsmul_zero,map_zero]
      | hp => erw [tp,gp,gp]; unfold l; erw [nb2]
      | ha _ _ h i => erw [LeftModOn.lsmul_add,ma,map_add,map_add,h,i])
lemma gq (p x z) : g2 X M p (t X (U M) x z) = g1 X M p x z := by unfold g2; rw [tbeta]

lemma ji {P : T X (U M) → Prop} (z : T X (U M)) (hz : P 0)
    (hp : ∀ x q m, P (t X (U M) x (t (D A) M q m))) (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  refine tind X (U M) z hz (fun x u => ?_) ha
  induction u using tind (D A) M with
  | hz => erw [t4]; exact hz
  | hp => apply hp
  | ha _ _ h i => erw [t2]; exact ha _ _ h i

def back : T (D A) (J X M) →+ T (B X) M :=
  tlift (D A) (J X M) (fun x z => g2 X M x z)
    (by
      intro u v z
      induction z using ji X M with
      | hz => simp
      | hp => erw [gq,gp,gq,gp,gq,gp]; unfold l; erw [badd,n1,t1]
      | ha _ _ h i => erw [map_add,map_add,map_add,h,i,add_add_add_comm])
    (fun _ _ _ => map_add _ _ _)
    (by
      intro z
      induction z using ji X M with
      | hz => exact map_zero _
      | hp => erw [gq,gp]; unfold l; erw [bz,n3,t3]
      | ha _ _ h i => erw [map_add,h,i,zero_add])
    (fun _ => map_zero _)
    (by
      intro u a z
      induction z using ji X M with
      | hz => erw [LeftModOn.lsmul_zero,map_zero]
      | hp => erw [tp,gq,gp,gq,gp]; unfold l; erw [nb1]
      | ha _ _ h i => erw [LeftModOn.lsmul_add,ma,map_add,map_add,h,i])
lemma backp (p x q m) : back X M (k X M p x q m) = l X M p x q m := by
  unfold back k
  rw [tbeta,gq,gp]
lemma li {P : T (B X) M → Prop} (z : T (B X) M) (hz : P 0)
    (hp : ∀ p x q m, P (l X M p x q m)) (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  refine tind (B X) M z hz (fun u m => ?_) ha
  induction u using ni X with
  | hz => erw [t3]; exact hz
  | hp => apply hp
  | ha _ _ h i => erw [t1]; exact ha _ _ h i
lemma ki {P : T (D A) (J X M) → Prop} (z : T (D A) (J X M)) (hz : P 0)
    (hp : ∀ p x q m, P (k X M p x q m)) (ha : ∀ x y, P x → P y → P (x+y)) : P z := by
  refine tind (D A) (J X M) z hz (fun p u => ?_) ha
  induction u using ji X M with
  | hz => erw [t4]; exact hz
  | hp => apply hp
  | ha _ _ h i => erw [t2]; exact ha _ _ h i
abbrev Iso (N P : LeftMod A) := LeftActIso N.inst.toLeftAct P.inst.toLeftAct
def decomp : Iso (L X M) (K X M) where
  toFun := forward X M
  invFun := back X M
  left_inv z := by
    induction z using li X M with
    | hz => simp
    | hp => rw [fp,backp]
    | ha _ _ h i => rw [map_add,map_add,h,i]
  right_inv z := by
    induction z using ki X M with
    | hz => simp
    | hp => rw [backp,fp]
    | ha _ _ h i => rw [map_add,map_add,h,i]
  map_add := map_add _
  map_lsmul a z := by
    induction z using li X M with
    | hz => erw [LeftModOn.lsmul_zero,map_zero,LeftModOn.lsmul_zero]
    | hp p x q m =>
      rw [fp]
      unfold l k
      erw [tp,bpl,tp]
      exact fp _ _ _ _ _ _
    | ha _ _ h i => erw [LeftModOn.lsmul_add,ma,map_add,map_add,h,i,LeftModOn.lsmul_add]
variable {Y P : LeftMod A}
def comp {α β γ : Type} {a : LeftAct R d α} {b : LeftAct R d β} {c : LeftAct R d γ}
    (i : LeftActIso a b) (j : LeftActIso b c) : LeftActIso a c where
  toFun x := j.toFun (i.toFun x)
  invFun x := i.invFun (j.invFun x)
  left_inv x := by rw [j.left_inv,i.left_inv]
  right_inv x := by rw [i.right_inv,j.right_inv]
  map_add x y := by rw [i.map_add,j.map_add]
  map_lsmul a x := by rw [i.map_lsmul,j.map_lsmul]

structure Hom (Y P : LeftMod A) where
  f : Y.Carrier → P.Carrier
  add : ∀ x y, f (x+y) = f x + f y
  sm : ∀ a x, f (Y.inst.lsmul a x) = P.inst.lsmul a (f x)
lemma Hom.z (i : Hom Y P) : i.f 0 = 0 := by
  have h := i.sm (fun _ => R.zero) 0
  rw [Y.inst.zero_lsmul,P.inst.zero_lsmul] at h
  exact h
def liftH (i : Hom Y P) : T X Y →+ T X P :=
  tlift X Y (fun x y => t X P x (i.f y))
    (by intros; rw [t1]) (by intros; rw [i.add,t2])
    (by intros; rw [t3]) (by intros; rw [i.z,t4])
    (by intros; rw [t5,i.sm])
lemma lh (i : Hom Y P) (x y) : liftH X i (t X Y x y) = t X P x (i.f y) := by
  unfold liftH; rw [tbeta]
lemma ls (i : Hom Y P) (a z) : liftH X i ((tensor X Y).inst.lsmul a z) =
    (tensor X P).inst.lsmul a (liftH X i z) := by
  induction z using tind X Y with
  | hz => erw [LeftModOn.lsmul_zero,map_zero,LeftModOn.lsmul_zero]
  | hp => rw [tp,lh,lh,tp]
  | ha _ _ h j => erw [LeftModOn.lsmul_add,ma,map_add,map_add,h,j,LeftModOn.lsmul_add]
def push (i : Iso Y P) : Iso (tensor X Y) (tensor X P) := by
  let f : Hom Y P := ⟨i.toFun,i.map_add,i.map_lsmul⟩
  have inj := Function.LeftInverse.injective (show Function.LeftInverse i.invFun i.toFun from i.left_inv)
  let g : Hom P Y := ⟨i.invFun, by
    intro x y; apply inj; erw [i.right_inv,i.map_add,i.right_inv,i.right_inv]; rfl, by
    intro a x; apply inj; rw [i.right_inv,i.map_lsmul,i.right_inv]⟩
  refine ⟨liftH X f,liftH X g,?_,?_,map_add _,ls X f⟩
  · intro z
    induction z using tind X Y with
    | hz => simp
    | hp x y => rw [lh,lh]; exact congrArg (t X Y x) (i.left_inv y)
    | ha _ _ h j => rw [map_add,map_add,h,j]
  · intro z
    induction z using tind X P with
    | hz => simp
    | hp x y => rw [lh,lh]; exact congrArg (t X P x) (i.right_inv y)
    | ha _ _ h j => rw [map_add,map_add,h,j]

abbrev prod (Y P : LeftMod A) : LeftMod A where
  Carrier := Y.Carrier × P.Carrier
  inst := {
    toLeftAct := DirectSumAct Y.inst.toLeftAct P.inst.toLeftAct
    add_assoc _ _ _ := Prod.ext (Y.inst.add_assoc _ _ _) (P.inst.add_assoc _ _ _)
    zero_add _ := Prod.ext (Y.inst.zero_add _) (P.inst.zero_add _)
    add_comm _ _ := Prod.ext (Y.inst.add_comm _ _) (P.inst.add_comm _ _)
    lsmul_add _ _ _ := Prod.ext (Y.inst.lsmul_add _ _ _) (P.inst.lsmul_add _ _ _)
    add_lsmul _ _ _ := Prod.ext (Y.inst.add_lsmul _ _ _) (P.inst.add_lsmul _ _ _)
    lsmul_zero _ := Prod.ext (Y.inst.lsmul_zero _) (P.inst.lsmul_zero _)
    zero_lsmul _ := Prod.ext (Y.inst.zero_lsmul _) (P.inst.zero_lsmul _)
    lsmul_mul _ _ _ := Prod.ext (Y.inst.lsmul_mul _ _ _) (P.inst.lsmul_mul _ _ _)
    one_lsmul _ := Prod.ext (Y.inst.one_lsmul _) (P.inst.one_lsmul _)
  }

def splitT (Y P : LeftMod A) : Iso (tensor X (prod Y P)) (prod (tensor X Y) (tensor X P)) := by
  let f : Hom (prod Y P) Y := ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
  let g : Hom (prod Y P) P := ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩
  let u : Hom Y (prod Y P) := ⟨fun y => (y,0), fun _ _ => Prod.ext rfl (zero_add _).symm,
    fun _ _ => Prod.ext rfl (P.inst.lsmul_zero _).symm⟩
  let v : Hom P (prod Y P) := ⟨fun p => (0,p), fun _ _ => Prod.ext (zero_add _).symm rfl,
    fun _ _ => Prod.ext (Y.inst.lsmul_zero _).symm rfl⟩
  refine ⟨fun z => (liftH X f z,liftH X g z), fun z => liftH X u z.1 + liftH X v z.2,
    ?_,?_,fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _),
    fun _ _ => Prod.ext (ls X f _ _) (ls X g _ _)⟩
  · intro z
    induction z using tind X (prod Y P) with
    | hz => simp
    | hp x y =>
      rw [lh,lh,lh,lh,← t2]
      exact congrArg (t X (prod Y P) x) (Prod.ext (add_zero y.1) (zero_add y.2))
    | ha _ _ h j => rw [map_add,map_add,map_add,map_add,add_add_add_comm,h,j]
  · have aux (z : T X Y) :
        liftH X f (liftH X u z) = z ∧ liftH X g (liftH X u z) = 0 := by
      induction z using tind X Y with
      | hz => simp
      | hp x y => rw [lh,lh,lh]; exact ⟨rfl,t4 X P x⟩
      | ha _ _ h j => simp only [map_add,h.1,h.2,j.1,j.2,zero_add,and_self]
    have aux' (z : T X P) :
        liftH X f (liftH X v z) = 0 ∧ liftH X g (liftH X v z) = z := by
      induction z using tind X P with
      | hz => simp
      | hp x y => rw [lh,lh,lh]; exact ⟨t4 X Y x,rfl⟩
      | ha _ _ h j => simp only [map_add,h.1,h.2,j.1,j.2,zero_add,and_self]
    intro z
    apply Prod.ext
    · exact (map_add (liftH X f) _ _).trans ((congrArg₂ (· + ·) (aux z.1).1 (aux' z.2).1).trans (add_zero _))
    · exact (map_add (liftH X g) _ _).trans ((congrArg₂ (· + ·) (aux z.1).2 (aux' z.2).2).trans (zero_add _))
def right : RightModOn A (NuAe A X) where
  toRightAct := (B X).toRightAct
  add_assoc := (B X).add_assoc
  zero_add := (B X).zero_add
  add_comm := (B X).add_comm
  rsmul_add := (B X).rsmul_add
  add_rsmul := (B X).add_rsmul
  rsmul_zero := (B X).rsmul_zero
  zero_rsmul := (B X).zero_rsmul
  rsmul_mul := (B X).rsmul_mul
  rsmul_one := (B X).rsmul_one

abbrev reg (A : FinFreeAlg R d) : Bimod A where
  Carrier := V R d
  zero := 0
  add := (· + ·)
  lsmul := A.mul
  rsmul := A.mul
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  lsmul_add := A.mul_add
  add_lsmul := A.add_mul
  lsmul_zero a := map_zero (ml A a)
  zero_lsmul x := map_zero (mr A x)
  lsmul_mul := A.mul_assoc
  one_lsmul := A.one_mul
  rsmul_add := A.add_mul
  add_rsmul := A.mul_add
  rsmul_zero a := map_zero (mr A a)
  zero_rsmul x := map_zero (ml A x)
  rsmul_mul x a b := (A.mul_assoc _ _ _).symm
  rsmul_one := A.mul_one
  lr_assoc _ _ _ := (A.mul_assoc _ _ _).symm
  r_central r x := by rw [A.smul_mul,A.mul_smul,A.one_mul,A.mul_one]
def unitIso : Iso (tensor (reg A) M) M := by
  let f : T (reg A) M →+ M.Carrier :=
    tlift (reg A) M M.inst.lsmul M.inst.add_lsmul M.inst.lsmul_add
      M.inst.zero_lsmul M.inst.lsmul_zero M.inst.lsmul_mul
  have e (x m) : f (t (reg A) M x m) = M.inst.lsmul x m := by unfold f; erw [tbeta]
  refine ⟨f,t (reg A) M A.one,?_,fun m => (e _ _).trans (M.inst.one_lsmul m),map_add _,?_⟩
  · intro z
    induction z using tind (reg A) M with
    | hz => erw [map_zero,t4]
    | hp x m =>
      rw [e,← t5]
      exact congrArg (fun y => t (reg A) M y m) (A.one_mul x)
    | ha _ _ h j => erw [map_add,t2,h,j]
  · intro a z
    induction z using tind (reg A) M with
    | hz => erw [LeftModOn.lsmul_zero,map_zero,LeftModOn.lsmul_zero]; rfl
    | hp => rw [tp,e,e]; exact M.inst.lsmul_mul _ _ _
    | ha _ _ h j => erw [LeftModOn.lsmul_add,ma,map_add,map_add,h,j,LeftModOn.lsmul_add]; rfl

def C : CommRingData where
  Carrier := ZMod 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  mul_add := mul_add
abbrev Q := V C 4
def mm (a b : Q) : Q := ![a 0*b 0,a 1*b 1,a 0*b 2+a 2*b 1,a 1*b 3+a 3*b 0]
lemma va (a b : Q) (i) : vecAdd C a b i = a i + b i := rfl
lemma vs (r : C.Carrier) (a : Q) (i) : vecSmul C r a i = r * a i := rfl
def alg : FinFreeAlg C 4 where
  one := ![1,1,0,0]
  mul := mm
  mul_assoc := by intros; funext i; fin_cases i <;> simp [mm] <;> ring
  one_mul := by intros; funext i; fin_cases i <;> simp [mm]
  mul_one := by intros; funext i; fin_cases i <;> simp [mm]
  mul_add := by intros; funext i; fin_cases i <;> simp [mm,va] <;> ring
  add_mul := by intros; funext i; fin_cases i <;> simp [mm,va] <;> ring
  mul_smul := by intros; funext i; fin_cases i <;> simp [mm,vs] <;> ring
  smul_mul := by intros; funext i; fin_cases i <;> simp [mm,vs] <;> ring
def swap (a : Q) : Q := ![a 1,a 0,a 3,a 2]
def F (a : Q) : Q := ![a 2,a 3,a 1,a 0]
def G (a : Q) : Q := ![a 3,a 2,a 0,a 1]
lemma am (a b : Q) : alg.mul a b = mm a b := rfl
lemma sw (a b : Q) : swap (alg.mul a b) = alg.mul (swap a) (swap b) := by
  funext i; fin_cases i <;> rfl
lemma ss (a : Q) : swap (swap a) = a := by funext i; fin_cases i <;> rfl
lemma fg (a : Q) : F (G a) = a := by funext i; fin_cases i <;> rfl
lemma gf (a : Q) : G (F a) = a := by funext i; fin_cases i <;> rfl
lemma Fl (a x : Q) : F (alg.mul a x) = daLeftAct alg a (F x) := by
  funext i; fin_cases i <;> simp [daLeftAct,pair,Fin.sum_univ_succ,am,mm,F,stdBasis,
    show C.zero = 0 from rfl, show C.one = 1 from rfl] <;> ring
lemma Fr (x b : Q) : F (alg.mul x (swap b)) = daRightAct alg (F x) b := by
  funext i; fin_cases i <;> simp [daRightAct,pair,Fin.sum_univ_succ,am,mm,F,swap,stdBasis,
    show C.zero = 0 from rfl, show C.one = 1 from rfl] <;> ring

def ix (i : Bool) : Fin 4 := if i then 1 else 0
lemma diag (a b : Q) (i : Bool) : alg.mul a b (ix i) = a (ix i) * b (ix i) := by
  cases i <;> rfl
abbrev S (i : Bool) : LeftMod alg where
  Carrier := C.Carrier
  inst := {
    zero := 0
    add := (· + ·)
    lsmul := fun a m => a (ix i) * m
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    lsmul_add := fun _ _ _ => mul_add _ _ _
    add_lsmul := fun a b m => add_mul (a (ix i)) (b (ix i)) m
    lsmul_zero := fun _ => mul_zero _
    zero_lsmul := fun _ => zero_mul _
    lsmul_mul := by intros; rw [diag,mul_assoc]
    one_lsmul := by intro m; cases i <;> exact one_mul m }
def coeff (i : Bool) (p : Q) := G p (ix (!i))
lemma ca (i : Bool) (p q : Q) : coeff i (p+q) = coeff i p + coeff i q := by cases i <;> rfl
lemma cz (i : Bool) : coeff i 0 = 0 := by cases i <;> rfl
lemma cr (i : Bool) (p a : Q) : coeff i ((D alg).rsmul p a) = coeff i p * a (ix i) := by
  obtain ⟨x,rfl⟩ : ∃ x, F x = p := ⟨_,fg p⟩
  change coeff i (daRightAct alg (F x) a) = _
  rw [← Fr]
  unfold coeff
  rw [gf,gf,diag]
  cases i <;> rfl
lemma cl (i : Bool) (a p : Q) : coeff i ((D alg).lsmul a p) = a (ix (!i)) * coeff i p := by
  obtain ⟨x,rfl⟩ : ∃ x, F x = p := ⟨_,fg p⟩
  change coeff i (daLeftAct alg a (F x)) = _
  rw [← Fl]
  unfold coeff
  rw [gf,gf,diag]
def simple (i : Bool) : Iso (U (S i)) (S (!i)) := by
  let f : T (D alg) (S i) →+ C.Carrier :=
    tlift (D alg) (S i) (fun p m => coeff i p * m)
      (by intros; erw [ca,add_mul]) (fun p m n => mul_add (coeff i p) (m : C.Carrier) n)
      (by intros; erw [cz,zero_mul]) (by intros; erw [mul_zero])
      (by intros; rw [cr,mul_assoc])
  have e (p m) : f (t (D alg) (S i) p m) = coeff i p * m := by unfold f; erw [tbeta]
  refine ⟨f,t (D alg) (S i) (F alg.one),?_,?_,map_add _,?_⟩
  · intro z
    induction z using tind (D alg) (S i) with
    | hz => erw [map_zero,t4]
    | hp p m =>
      rw [e]
      have h : (D alg).rsmul (F alg.one) (swap (G p)) = p := by
        change daRightAct alg _ _ = _
        rw [← Fr,ss,alg.one_mul,fg]
      have j : coeff i p * m = (S i).inst.lsmul (swap (G p)) m := by cases i <;> rfl
      rw [j,← t5,h]
    | ha _ _ h j => erw [map_add,t2,h,j]
  · intro m
    erw [e]
    unfold coeff
    rw [gf]
    cases i <;> exact one_mul m
  · intro a z
    induction z using tind (D alg) (S i) with
    | hz => erw [LeftModOn.lsmul_zero,map_zero,LeftModOn.lsmul_zero]
    | hp => erw [tp,e,e,cl,mul_assoc]
    | ha _ _ h j => erw [LeftModOn.lsmul_add,ma,map_add,map_add,h,j,LeftModOn.lsmul_add]

lemma diff : ¬ Nonempty (Iso (S false) (S true)) := by
  rintro ⟨i⟩
  let a : Q := ![1,0,0,0]
  have z (m : C.Carrier) : i.toFun m = (0 : C.Carrier) := by
    have e := i.map_lsmul a m
    change i.toFun ((1 : C.Carrier) * m) = (0 : C.Carrier) * i.toFun m at e
    rw [one_mul,zero_mul] at e
    exact e
  have h : (0 : C.Carrier) = 1 :=
    (i.left_inv 0).symm.trans ((congrArg i.invFun ((z 0).trans (z 1).symm)).trans (i.left_inv 1))
  exact (by decide : (0 : ZMod 2) ≠ 1) h

def twice : Iso (L (reg alg) (S false)) (S false) :=
  comp (decomp (reg alg) (S false)) (comp (push (D alg) (Y := J (reg alg) (S false))
    (P := S true) (comp (unitIso (U (S false))) (simple false))) (simple true))

lemma pureL (a w x m) :
    (L X M).inst.lsmul a (t (B X) M (n X w x) m) =
      t (B X) M (n X (daeLeftAct A a A.one w) x) m :=
  (tp _ _ _ _ _).trans (congrArg (fun z => t (B X) M z m) (sp X a A.one w x))

end H
open H

theorem OMA.solution : type_of% @OMA.S_mo_356594.main := by
  constructor
  · intro R d A
    refine ⟨fun M => (U M).inst, fun X M => (tensor X M).inst, right,
      fun X M => (L X M).inst, fun M => tp (D A) M, fun X M => tp X M,
      fun X w x b => sp X A.one b w x, fun X M => pureL X M,
      fun X M => ⟨decomp X M⟩, ?_⟩
    rintro X M Y P ⟨i⟩
    exact ⟨comp (decomp X M) (comp (push (D A) (Y := J X M) (P := prod Y P) i)
      (splitT (D A) Y P))⟩
  · refine ⟨C,alg,H.swap,F,reg alg,S false,S true,fun M => (U M).inst,
      right (reg alg),fun M => (L (reg alg) M).inst,sw,ss,?_,
      fun x y h => (gf x).symm.trans ((congrArg G h).trans (gf y)),
      fun p => ⟨_,fg p⟩,Fl,Fr,⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
      fun M => tp (D alg) M, fun w x b => sp (reg alg) alg.one b w x,
      fun M => pureL (reg alg) M,⟨simple false⟩,⟨simple true⟩,⟨twice⟩,H.diff⟩
    refine ⟨![1,0,0,0], fun h => ?_⟩
    exact (by decide : (0 : ZMod 2) ≠ 1) (congrFun h 0)
