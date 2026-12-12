import OMAStatements.S_mo_337645
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_337645
namespace God
noncomputable section
universe u
variable {K X : Type u} {k : KField K} {T : TopSpace X}
variable {V W : KVec k} {F G H : Shv k T}



instance (V : KVec k) : Zero V.Carrier := ⟨V.zero⟩
instance (V : KVec k) : Add V.Carrier := ⟨V.add⟩
instance (V : KVec k) : Neg V.Carrier := ⟨V.neg⟩
instance grp (V : KVec k) : AddCommGroup V.Carrier where
  zero := V.zero
  add := V.add
  neg := V.neg
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero x := (V.add_comm _ _).trans (V.zero_add x)
  add_comm := V.add_comm
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

def addHom (f : KLin V W) : V.Carrier →+ W.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

lemma mz (f : KLin V W) : f.toFun V.zero = W.zero := (addHom f).map_zero

lemma split (f : KLin V W) (hf : Function.Injective f.toFun) :
    ∃ g : KLin W V, ∀ a, g.toFun (f.toFun a) = a := by
  classical
  let : Add K := ⟨k.add⟩
  let : Mul K := ⟨k.mul⟩
  let : Neg K := ⟨k.neg⟩
  let : Zero K := ⟨k.zero⟩
  let : One K := ⟨k.one⟩
  let : Inv K := ⟨fun a => if a = k.zero then k.zero else k.inv a⟩
  let : Field K := Field.ofMinimalAxioms K k.add_assoc k.zero_add k.add_left_neg
    k.mul_assoc k.mul_comm k.one_mul (fun a h => by
      change k.mul a (if a = k.zero then k.zero else k.inv a) = k.one
      change a ≠ k.zero at h
      rw [if_neg h, k.mul_inv_cancel _ h]) (if_pos rfl)
    k.left_distrib ⟨_, _, k.zero_ne_one⟩
  let : SMul K V.Carrier := ⟨V.smul⟩
  let : SMul K W.Carrier := ⟨W.smul⟩
  let : Module K V.Carrier := Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul
  let : Module K W.Carrier := Module.ofMinimalAxioms W.smul_add W.add_smul W.mul_smul W.one_smul
  let l : V.Carrier →ₗ[K] W.Carrier := ⟨⟨f.toFun, f.map_add⟩, f.map_smul⟩
  obtain ⟨g,hg⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨⟨g, g.map_add, g.map_smul⟩, fun a => LinearMap.congr_fun hg a⟩

lemma lext {f g : KLin V W} (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g; congr; exact funext h

lemma extHom {f g : ShvHom F G}
    (h : ∀ U s, (f.app U).toFun s = (g.app U).toFun s) : f = g := by
  have e : f.app = g.app := by
    funext U
    exact lext (h U)
  cases f; cases g; congr

variable {x : X} {U V' : OpenSet T}
abbrev Sec (F : Shv k T) (U : OpenSet T) := (F.sec U).Carrier
def germ (F : Shv k T) {U : OpenSet T} (h : U.val x) (s : Sec F U) : Stalk F x :=
  Quot.mk _ ⟨U,h,s⟩

lemma restrict (F : Shv k T) (i : ∀ y, V'.val y → U.val y) (h : V'.val x)
    (s : Sec F U) :
    germ F h ((F.res i).toFun s) = germ F (i x h) s :=
  Quot.sound ⟨V',h,fun _ a => a,i,F.res_id _ _⟩

lemma transR {a b c : GermRaw F x} (p : GermRel F x a b) (q : GermRel F x b c) :
    GermRel F x a c := by
  obtain ⟨U,u,i,j,e⟩ := p
  obtain ⟨V,v,l,m,d⟩ := q
  let r : ∀ y, (openInter U V).val y → U.val y := fun _ h => h.1
  let t : ∀ y, (openInter U V).val y → V.val y := fun _ h => h.2
  refine ⟨openInter U V,⟨u,v⟩,fun y h => i y h.1,fun y h => m y h.2,?_⟩
  rw [← F.res_comp i r, e, F.res_comp, ← F.res_comp m t, ← d, F.res_comp]

lemma soundR {a b : GermRaw F x} (e : (Quot.mk (GermRel F x) a) = Quot.mk _ b) :
    GermRel F x a b := by
  let r : Setoid (GermRaw F x) := ⟨GermRel F x,
    ⟨fun g => ⟨g.openSet,g.mem,fun _ h => h,fun _ h => h,rfl⟩,
     fun ⟨W,h,i,j,p⟩ => ⟨W,h,j,i,p.symm⟩,fun p q => transR p q⟩⟩
  exact @Quotient.exact _ r a b e

lemma together (a b : Stalk F x) :
    ∃ (U : OpenSet T) (h : U.val x) (s t : Sec F U), germ F h s = a ∧ germ F h t = b := by
  induction a using Quot.inductionOn with | _ a =>
    induction b using Quot.inductionOn with | _ b =>
      exact ⟨openInter a.openSet b.openSet,⟨a.mem,b.mem⟩,_,_,
        restrict F (V' := openInter a.openSet b.openSet) (fun _ h => h.1) _ a.val, restrict F (V' := openInter a.openSet b.openSet) (fun _ h => h.2) _ b.val⟩

lemma binary (op : ∀ U, Sec F U → Sec F U → Sec F U)
    (nat : ∀ {U V : OpenSet T} (i : ∀ y, V.val y → U.val y) s t,
      (F.res i).toFun (op U s t) = op V ((F.res i).toFun s) ((F.res i).toFun t))
    (a b : Stalk F x) :
    ∃ c : Stalk F x, ∀ (U : OpenSet T) (h : U.val x) (s t : Sec F U),
      germ F h s = a → germ F h t = b → c = germ F h (op U s t) := by
  obtain ⟨U,h,s,t,rfl,rfl⟩ := together a b
  refine ⟨germ F h (op U s t),?_⟩
  intro V v p q e d
  obtain ⟨A,u,i,j,E⟩ := soundR e
  obtain ⟨B,w,l,m,D⟩ := soundR d
  let r : ∀ y, (openInter A B).val y → A.val y := fun _ h => h.1
  let z : ∀ y, (openInter A B).val y → B.val y := fun _ h => h.2
  have E' := congrArg (F.res r).toFun E
  have D' := congrArg (F.res z).toFun D
  dsimp only at E' D'
  simp only [F.res_comp] at E' D'
  exact Quot.sound ⟨openInter A B,⟨u,w⟩,fun y a => j y a.1,fun y a => i y a.1,
    by dsimp only; rw [nat,nat,E',D']⟩

def plus (a b : Stalk F x) := (binary (fun U => (F.sec U).add)
  (fun i => (F.res i).map_add) a b).choose
lemma gp (h : U.val x) (s t : Sec F U) :
    plus (germ F h s) (germ F h t) = germ F h ((F.sec U).add s t) :=
  (binary (fun U => (F.sec U).add) (fun i => (F.res i).map_add) _ _).choose_spec U h s t rfl rfl

def times (c : K) (a : Stalk F x) := (binary (fun U s _ => (F.sec U).smul c s)
  (fun i s _ => (F.res i).map_smul c s) a a).choose
lemma gt (c : K) (h : U.val x) (s : Sec F U) :
    times c (germ F h s) = germ F h ((F.sec U).smul c s) :=
  (binary (fun U s _ => (F.sec U).smul c s)
    (fun i s _ => (F.res i).map_smul c s) _ _).choose_spec U h s s rfl rfl

lemma gz (F : Shv k T) (h : U.val x) : germ F h (F.sec U).zero = stalkZero F x := by
  exact Quot.sound ⟨U,h,fun _ a => a,fun _ _ => trivial, (mz _).trans (mz _).symm⟩

def sv (F : Shv k T) (x : X) : KVec k where
  Carrier := Stalk F x
  zero := stalkZero F x
  add := plus
  neg := Quot.lift (fun g => germ F g.mem ((F.sec g.openSet).neg g.val))
    (fun a b ⟨W,h,i,j,e⟩ => Quot.sound ⟨W,h,i,j,
      (map_neg (addHom (F.res i)) a.val).trans
        ((congrArg (F.sec W).neg e).trans (map_neg (addHom (F.res j)) b.val).symm)⟩)
  smul := times
  add_assoc a b c := by
    obtain ⟨U,h,s,t,rfl,rfl⟩ := together a b
    induction c using Quot.inductionOn with | _ c =>
      let V := openInter U c.openSet
      have v : V.val x := ⟨h,c.mem⟩
      let i : ∀ y, V.val y → U.val y := fun _ p => p.1
      let j : ∀ y, V.val y → c.openSet.val y := fun _ p => p.2
      change plus _ (germ F c.mem c.val) = plus _ (plus _ (germ F c.mem c.val))
      rw [← restrict F i v s, ← restrict F i v t, ← restrict F j v c.val,
        gp,gp,gp,gp,(F.sec V).add_assoc]
  zero_add a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together a a
    rw [← gz F h,gp,(F.sec U).zero_add]
  add_comm a b := by
    obtain ⟨U,h,s,t,rfl,rfl⟩ := together a b
    rw [gp,gp,(F.sec U).add_comm]
  add_left_neg a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together a a
    change plus (germ F h ((F.sec U).neg s)) _ = _
    rw [gp,(F.sec U).add_left_neg,gz]
  one_smul a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together a a
    rw [gt,(F.sec U).one_smul]
  mul_smul c d a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together a a
    rw [gt,gt,gt,(F.sec U).mul_smul]
  smul_add c a b := by
    obtain ⟨U,h,s,t,rfl,rfl⟩ := together a b
    rw [gp,gt,gt,gt,gp,(F.sec U).smul_add]
  add_smul c d a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together a a
    rw [gt,gt,gt,gp,(F.sec U).add_smul]

def sm (f : ShvHom F G) (x : X) : KLin (sv F x) (sv G x) where
  toFun := stalkMap f x
  map_add a b := by
    obtain ⟨U,h,s,t,rfl,rfl⟩ := together (F := F) (x := x) a b
    change stalkMap f x (plus _ _) = plus (germ G h ((f.app U).toFun s)) (germ G h ((f.app U).toFun t))
    rw [gp,gp]
    exact congrArg (germ G h) ((f.app U).map_add _ _)
  map_smul c a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together (F := F) (x := x) a a
    change stalkMap f x (times c _) = times c (germ G h ((f.app U).toFun s))
    rw [gt,gt]
    exact congrArg (germ G h) ((f.app U).map_smul _ _)

lemma gm (f : ShvHom F G) (h : U.val x) (s : Sec F U) :
    stalkMap f x (germ F h s) = germ G h ((f.app U).toFun s) := rfl
lemma zm (f : ShvHom F G) (x : X) :
    stalkMap f x (stalkZero F x) = stalkZero G x := mz (sm f x)

variable {Y : Type u}
def fam (T : TopSpace X) (p : Y → X) (A : Y → KVec k) : Shv k T where
  sec U := {
    Carrier := ∀ y, U.val (p y) → (A y).Carrier
    zero := fun y _ => (A y).zero
    add := fun s t y h => (A y).add (s y h) (t y h)
    neg := fun s y h => (A y).neg (s y h)
    smul := fun c s y h => (A y).smul c (s y h)
    add_assoc s t r := funext fun y => funext fun h => (A y).add_assoc _ _ _
    zero_add s := funext fun y => funext fun h => (A y).zero_add _
    add_comm s t := funext fun y => funext fun h => (A y).add_comm _ _
    add_left_neg s := funext fun y => funext fun h => (A y).add_left_neg _
    one_smul s := funext fun y => funext fun h => (A y).one_smul _
    mul_smul a b s := funext fun y => funext fun h => (A y).mul_smul _ _ _
    smul_add a s t := funext fun y => funext fun h => (A y).smul_add _ _ _
    add_smul a b s := funext fun y => funext fun h => (A y).add_smul _ _ _
  }
  res i := ⟨fun s y h => s y (i _ h),fun _ _ => rfl,fun _ _ => rfl⟩
  res_id _ _ := rfl
  res_comp _ _ _ := rfl
  locality U I c hc s t e := by
    funext y h
    obtain ⟨i,u⟩ := (hc _).mp h
    exact congrFun (congrFun (e i) y) u
  gluing U I c hc s e := by
    refine ⟨fun y h => s ((hc _).mp h).choose y ((hc _).mp h).choose_spec,?_⟩
    intro i
    funext y h
    have d := (hc (p y)).mp ((hc _).mpr ⟨i,h⟩)
    exact congrFun (congrFun (e d.choose i) y) ⟨d.choose_spec,h⟩

variable {p : Y → X} {A : Y → KVec k}
def ev (T : TopSpace X) (p : Y → X) (A : Y → KVec k) (y : Y) :
    KLin (sv (fam T p A) (p y)) (A y) where
  toFun := Quot.lift (fun g => g.val y g.mem)
    (fun a b ⟨W,h,i,j,e⟩ => congrFun (congrFun e y) h)
  map_add a b := by
    obtain ⟨U,h,s,t,rfl,rfl⟩ := together (F := fam T p A) (x := p y) a b
    dsimp only [sv]
    rw [gp]
    rfl
  map_smul c a := by
    obtain ⟨U,h,s,_,rfl,_⟩ := together (F := fam T p A) (x := p y) a a
    dsimp only [sv]
    rw [gt]
    rfl

def liftF (p : Y → X) (l : ∀ y, KLin (sv F (p y)) (A y)) :
    ShvHom F (fam T p A) where
  app _ := {
    toFun := fun s y h => (l y).toFun (germ F h s)
    map_add := fun s t => funext fun y => funext fun h =>
      (congrArg (l y).toFun (gp h s t).symm).trans ((l y).map_add _ _)
    map_smul := fun c s => funext fun y => funext fun h =>
      (congrArg (l y).toFun (gt c h s).symm).trans ((l y).map_smul _ _)
  }
  naturality i s := funext fun y => funext fun h => congrArg (l y).toFun (restrict F i h s)

lemma injFam (T : TopSpace X) (p : Y → X) (A : Y → KVec k) :
    IsInjectiveShv (fam T p A) := by
  intro F G f hf g
  choose r hr using fun y => split (sm f (p y)) (fun _ _ => hf (p y) _ _)
  refine ⟨liftF p (fun y => (ev T p A y).comp ((sm g (p y)).comp (r y))),extHom ?_⟩
  intro U s
  funext y h
  exact congrArg (fun a => (ev T p A y).toFun ((sm g (p y)).toFun a)) (hr y (germ F h s))

abbrev D (F : Shv k T) := fam T id (sv F)
abbrev E (F : Shv k T) (x : X) := ev T id (sv F) x
lemma good (F : Shv k T) : IsFlabby (D F) ∧ IsInjectiveShv (D F) := by
  classical
  refine ⟨?_,injFam _ _ _⟩
  intro U s
  refine ⟨fun x _ => if h : U.val x then s x h else stalkZero F x,?_⟩
  funext x h
  exact dif_pos h

def unitF (F : Shv k T) : ShvHom F (D F) :=
  liftF id (fun _ => ⟨id,fun _ _ => rfl,fun _ _ => rfl⟩)

lemma evalLift (l : ∀ x, KLin (sv F x) (sv G x)) (a : Stalk F x) :
    (E G x).toFun (stalkMap (liftF id l) x a) = (l x).toFun a := by
  induction a using Quot.inductionOn
  rfl

def diff (f : KLin V V) : KLin V V where
  toFun a := a - f.toFun a
  map_add a b := by
    rw [f.map_add]
    exact add_sub_add_comm _ _ _ _
  map_smul c a := by
    rw [f.map_smul]
    exact (map_sub (AddMonoidHom.mk' (V.smul c) (V.smul_add c)) a (f.toFun a)).symm

def step (f : ShvHom G (D G)) : ShvHom (D G) (D (D G)) :=
  liftF id (fun x => diff ((sm f x).comp (E G x)))

lemma contract (f : ShvHom G (D G)) (a : (sv (D G) x).Carrier) :
    (E (D G) x).toFun (stalkMap (step f) x a) =
      a - (sm f x).toFun ((E G x).toFun a) :=
  evalLift (G := D G) (fun y => diff ((sm f y).comp (E G y))) a

lemma eu (F : Shv k T) (a : Stalk F x) :
    (E F x).toFun (stalkMap (unitF F) x a) = a := by
  induction a using Quot.inductionOn
  rfl

def it (F : Shv k T) : Nat → Shv k T
  | 0 => F
  | n+1 => D (it F n)

def d (F : Shv k T) : ∀ n, ShvHom (it F n) (D (it F n))
  | 0 => unitF F
  | n+1 => step (d F n)

lemma square (F : Shv k T) (n : Nat) (x : X) (a : Stalk (it F n) x) :
    stalkMap (step (d F n)) x (stalkMap (d F n) x a) =
      stalkZero (D (D (it F n))) x := by
  induction n generalizing x with
  | zero =>
    induction a using Quot.inductionOn with | _ a =>
      change germ _ a.mem _ = _
      refine Eq.trans (congrArg (germ (D (D F)) a.mem) ?_) (gz _ _)
      funext y h
      exact sub_self ((sm (unitF F) y).toFun (germ F h a.val))
  | succ n ih =>
    induction a using Quot.inductionOn with | _ a =>
      let B := it F n
      let f := d F n
      let g := step f
      change germ (D (D (D B))) a.mem ((step g |>.app a.openSet).toFun ((g.app a.openSet).toFun a.val)) = _
      refine Eq.trans (congrArg (germ _ a.mem) ?_) (gz _ _)
      funext y h
      let b : (sv (D B) y).Carrier := germ (D B) h a.val
      change (sm g y).toFun b - (sm g y).toFun ((E (D B) y).toFun (stalkMap (step f) y b)) =
        (sv (D (D B)) y).zero
      rw [contract]
      have m := map_sub (addHom (sm g y)) b ((sm f y).toFun ((E B y).toFun b))
      have z : (addHom (sm g y)) ((sm f y).toFun ((E B y).toFun b)) = 0 :=
        ih y ((E B y).toFun b)
      rw [z, sub_zero] at m
      exact sub_eq_zero.mpr m.symm

def resolution (F : Shv k T) : ShvResolution F where
  obj n := D (it F n)
  aug := unitF F
  d n := step (d F n)
  mono_aug x a b e := (eu F a).symm.trans ((congrArg (E F x).toFun e).trans (eu F b))
  exact_zero x := ⟨square F 0 x, fun b h => by
    refine ⟨(E F x).toFun b,?_⟩
    have e := contract (d F 0) (x := x) b
    erw [h] at e
    exact (sub_eq_zero.mp (e.symm.trans (mz (E (D F) x)))).symm⟩
  exact_succ n x := ⟨square F (n+1) x, fun b h => by
    refine ⟨(E (D (it F n)) x).toFun b,?_⟩
    have e := contract (d F (n+1)) (x := x) b
    erw [h] at e
    exact (sub_eq_zero.mp (e.symm.trans (mz (E (D (it F (n+1))) x)))).symm⟩

lemma resolved (F : Shv k T) : IsFlabbyInjectiveRes (resolution F) :=
  fun n => good (it F n)

def dm (f : ShvHom F G) : ShvHom (D F) (D G) where
  app _ := {
    toFun := fun s x h => stalkMap f x (s x h)
    map_add := fun s t => funext fun x => funext fun h => (sm f x).map_add (s x h) (t x h)
    map_smul := fun c s => funext fun x => funext fun h => (sm f x).map_smul c (s x h)
  }
  naturality _ _ := rfl

lemma enat (f : ShvHom F G) (a : Stalk (D F) x) :
    (E G x).toFun (stalkMap (dm f) x a) = stalkMap f x ((E F x).toFun a) := by
  induction a using Quot.inductionOn
  rfl

lemma commuting {B : Shv k T} (a : ShvHom F G) (b : ShvHom H B)
    (c : ShvHom F H) (e : ShvHom G B) (h : e.comp a = b.comp c) (s : Stalk F x) :
    stalkMap e x (stalkMap a x s) = stalkMap b x (stalkMap c x s) := by
  induction s using Quot.inductionOn with | _ s =>
    exact congrArg (fun f : ShvHom F B => germ B s.mem ((f.app s.openSet).toFun s.val)) h

lemma nextNat (a : ShvHom F (D F)) (b : ShvHom G (D G)) (f : ShvHom F G)
    (h : (dm f).comp a = b.comp f) :
    (dm (dm f)).comp (step a) = (step b).comp (dm f) := by
  apply extHom
  intro U s
  funext x u
  let t : (sv (D F) x).Carrier := germ (D F) u s
  have e := map_sub (addHom (sm (dm f) x)) t ((sm a x).toFun ((E F x).toFun t))
  refine e.trans ?_
  apply congrArg (fun z : (sv (D G) x).Carrier => (sm (dm f) x).toFun t - z)
  exact (commuting a b f (dm f) h ((E F x).toFun t)).trans
    (congrArg (stalkMap b x) (enat f t).symm)

def imap (f : ShvHom F G) : ∀ n, ShvHom (it F n) (it G n)
  | 0 => f
  | n+1 => dm (imap f n)

lemma natural (f : ShvHom F G) (n : Nat) :
    (dm (imap f n)).comp (d F n) = (d G n).comp (imap f n) := by
  induction n with
  | zero => exact extHom fun _ _ => rfl
  | succ n ih => exact nextNat _ _ _ ih

def row (f : ShvHom F G) (g : ShvHom G H) (U : OpenSet T) : Prop :=
  Function.Injective (f.app U).toFun ∧
  (∀ a, (g.app U).toFun ((f.app U).toFun a) = (H.sec U).zero) ∧
  (∀ b, (g.app U).toFun b = (H.sec U).zero → ∃ a, (f.app U).toFun a = b) ∧
  Function.Surjective (g.app U).toFun

def ses (f : ShvHom F G) (g : ShvHom G H) :=
  IsMonoShv f ∧ IsExactAt f g ∧ IsEpiShv g

lemma monoSec (f : ShvHom F G) (h : ∀ U, Function.Injective (f.app U).toFun) :
    IsMonoShv f := by
  intro x a b
  induction a using Quot.inductionOn with | _ a =>
    induction b using Quot.inductionOn with | _ b =>
      intro e
      obtain ⟨W,w,i,j,d⟩ := soundR e
      refine Quot.sound ⟨W,w,i,j,h W ?_⟩
      rw [f.naturality,f.naturality]
      exact d

lemma kernelSec (f : ShvHom F G) (g : ShvHom G H)
    (h : ∀ U a, (g.app U).toFun ((f.app U).toFun a) = (H.sec U).zero)
    (l : ∀ U b, (g.app U).toFun b = (H.sec U).zero → ∃ a, (f.app U).toFun a = b) :
    IsExactAt f g := by
  intro x
  constructor
  · intro a
    induction a using Quot.inductionOn with | _ a =>
      exact (congrArg (germ H a.mem) (h _ a.val)).trans (gz H a.mem)
  · intro b
    induction b using Quot.inductionOn with | _ b =>
      intro e
      obtain ⟨W,w,i,j,d⟩ := soundR e
      obtain ⟨s,r⟩ := l W ((G.res i).toFun b.val)
        ((g.naturality i b.val).trans (d.trans (mz _)))
      exact ⟨germ F w s,(congrArg (germ G w) r).trans (restrict G i w b.val)⟩

lemma rows (f : ShvHom F G) (g : ShvHom G H) (h : ses f g) (U : OpenSet T) :
    row (dm f) (dm g) U := by
  refine ⟨fun a b e => funext fun x => funext fun u =>
    h.1 x _ _ (congrFun (congrFun e x) u),
    fun a => funext fun x => funext fun u => (h.2.1 x).1 (a x u),?_,?_⟩
  · intro b e
    have l := fun x (u : U.val x) => (h.2.1 x).2 (b x u) (congrFun (congrFun e x) u)
    exact ⟨fun x u => (l x u).choose,funext fun x => funext fun u => (l x u).choose_spec⟩
  · intro c
    exact ⟨fun x u => (h.2.2 x (c x u)).choose,
      funext fun x => funext fun u => (h.2.2 x (c x u)).choose_spec⟩

lemma iterSes (f : ShvHom F G) (g : ShvHom G H) (h : ses f g) (n : Nat) :
    ses (imap f n) (imap g n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have r := rows _ _ ih
    refine ⟨monoSec (dm (imap f n)) (fun U => (r U).1),
      kernelSec (dm (imap f n)) (dm (imap g n)) (fun U => (r U).2.1)
        (fun U => (r U).2.2.1),?_⟩
    intro x c
    induction c using Quot.inductionOn with | _ c =>
      obtain ⟨b,e⟩ := (r c.openSet).2.2.2 c.val
      exact ⟨germ _ c.mem b,congrArg (germ _ c.mem) e⟩

section Push
variable {P : X → Prop} {A B C : Shv k (subspaceTop T P)}

def push (f : ShvHom A B) : ShvHom (pushforwardShv P A) (pushforwardShv P B) where
  app U := f.app (preimageOpen P U)
  naturality i s := f.naturality (fun z h => i z.val h) s

def down (A : Shv k (subspaceTop T P)) (z : Subtype P) :
    Stalk (pushforwardShv P A) z.val → Stalk A z :=
  Quot.lift (fun a => germ A (U := preimageOpen P a.openSet) a.mem a.val)
    (fun _ _ ⟨W,w,i,j,e⟩ => Quot.sound ⟨preimageOpen P W,w,
      fun y h => i y.val h,fun y h => j y.val h,e⟩)

lemma downInj (A : Shv k (subspaceTop T P)) (z : Subtype P) :
    Function.Injective (down A z) := by
  intro a b
  induction a using Quot.inductionOn with | _ a =>
    induction b using Quot.inductionOn with | _ b =>
      intro e
      obtain ⟨W,w,i,j,d⟩ := soundR e
      obtain ⟨V,hV⟩ := W.property
      let L := openInter V (openInter a.openSet b.openSet)
      let r : ∀ y, (preimageOpen P L).val y → W.val y := fun y h => (hV y).mpr h.1
      refine Quot.sound ⟨L,⟨(hV z).mp w,a.mem,b.mem⟩,fun _ h => h.2.1,fun _ h => h.2.2,?_⟩
      exact (A.res_comp i r _).symm.trans
        ((congrArg (A.res r).toFun d).trans (A.res_comp j r _))

lemma downSurj (A : Shv k (subspaceTop T P)) (z : Subtype P) :
    Function.Surjective (down A z) := by
  intro a
  induction a using Quot.inductionOn with | _ a =>
    obtain ⟨V,hV⟩ := a.openSet.property
    let r : ∀ y, (preimageOpen P V).val y → a.openSet.val y := fun y => (hV y).mpr
    exact ⟨germ (pushforwardShv P A) (U := V) ((hV z).mp a.mem) ((A.res r).toFun a.val),
      restrict A r ((hV z).mp a.mem) _⟩

lemma dn (f : ShvHom A B) (z : Subtype P) (a : Stalk (pushforwardShv P A) z.val) :
    down B z (stalkMap (push f) z.val a) = stalkMap f z (down A z a) := by
  induction a using Quot.inductionOn
  rfl

lemma outside (U : OpenSet T) (A : Shv k (subspaceTop T (fun x => ¬ U.val x)))
    (h : U.val x) (a b : Stalk (pushforwardShv (fun x => ¬ U.val x) A) x) : a = b := by
  induction a using Quot.inductionOn with | _ a =>
    induction b using Quot.inductionOn with | _ b =>
      let W := openInter U (openInter a.openSet b.openSet)
      refine Quot.sound ⟨W,⟨h,a.mem,b.mem⟩,fun _ u => u.2.1,fun _ u => u.2.2,?_⟩
      exact A.locality (preimageOpen _ W) PEmpty (fun _ => openUniv _)
        (fun z => ⟨fun u => (z.property u.1).elim,fun ⟨i,_⟩ => nomatch i⟩) _ _ (fun i => nomatch i)

variable (U : OpenSet T)
variable {L M N : Shv k (subspaceTop T (fun x => ¬ U.val x))}

lemma pushMono (f : ShvHom L M) (h : IsMonoShv f) : IsMonoShv (push f) := by
  intro x a b e
  by_cases u : U.val x
  · exact outside U L u a b
  let z : {x // ¬ U.val x} := ⟨x,u⟩
  exact downInj L z (h z _ _ ((dn f z a).symm.trans
    ((congrArg (down M z) e).trans (dn f z b))))

lemma pushExact (f : ShvHom L M) (g : ShvHom M N) (h : IsExactAt f g) :
    IsExactAt (push f) (push g) := by
  intro x
  by_cases u : U.val x
  · exact ⟨fun _ => outside U N u _ _,fun _ _ => ⟨stalkZero _ x,outside U M u _ _⟩⟩
  let z : {x // ¬ U.val x} := ⟨x,u⟩
  constructor
  · intro a
    apply downInj N z
    exact (dn g z _).trans ((congrArg (stalkMap g z) (dn f z a)).trans ((h z).1 _))
  · intro b e
    obtain ⟨a,r⟩ := (h z).2 (down M z b) ((dn g z b).symm.trans (congrArg (down N z) e))
    obtain ⟨c,w⟩ := downSurj L z a
    exact ⟨c,downInj M z ((dn f z c).trans ((congrArg (stalkMap f z) w).trans r))⟩

def pushed (J : ShvResolution L) : ShvResolution (pushforwardShv _ L) where
  obj n := pushforwardShv _ (J.obj n)
  aug := push J.aug
  d n := push (J.d n)
  mono_aug := pushMono U _ J.mono_aug
  exact_zero := pushExact U _ _ J.exact_zero
  exact_succ n := pushExact U _ _ (J.exact_succ n)

lemma pushGood (A : Shv k (subspaceTop T P)) (h : IsInjectiveShv A) :
    IsInjectiveShv (pushforwardShv P A) := by
  let i : ShvHom A A := ⟨fun _ => ⟨id,fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨r,e⟩ := h A (D A) (unitF A) (resolution A).mono_aug i
  intro F G f hf g
  obtain ⟨l,w⟩ := injFam T (Subtype.val : Subtype P → X) (sv A) F G f hf
    ((push (unitF A)).comp g)
  refine ⟨(push r).comp l,extHom ?_⟩
  intro V s
  exact (congrArg ((push r).app V).toFun
    (congrArg (fun m => (ShvHom.app m V).toFun s) w)).trans
    (congrArg (fun m : ShvHom A A => (m.app (preimageOpen P V)).toFun ((g.app V).toFun s)) e)

end Push

lemma basic (k : KField K) (U : OpenSet T) :
    ses (openToConstHom k T U) (constToClosedHom k T U) := by
  refine ⟨monoSec _ (fun _ _ _ e => Subtype.ext e),kernelSec _ _ ?_ ?_,?_⟩
  · intro V s
    exact Subtype.ext (funext fun z => s.property ⟨z.val.val,z.property⟩ z.val.property)
  · intro V s e
    exact ⟨⟨s,fun y h => congrFun (congrArg Subtype.val e) ⟨⟨y.val,h⟩,y.property⟩⟩,rfl⟩
  · intro x b
    by_cases h : U.val x
    · exact ⟨stalkZero _ x,outside U (ConstShv k _) h _ _⟩
    induction b using Quot.inductionOn with | _ b =>
      let P := fun y => ¬ U.val y
      let z : Subtype P := ⟨x,h⟩
      let s : (ConstSec k (subspaceTop T P) (preimageOpen P b.openSet)).Carrier := b.val
      let a := s.val ⟨z,b.mem⟩
      obtain ⟨W,w,i,e⟩ := s.property ⟨z,b.mem⟩
      obtain ⟨V,v⟩ := W.property
      let t : Sec (ConstShv k T) b.openSet :=
        ⟨fun _ => a,fun y => ⟨b.openSet,y.property,fun _ p => p,fun _ _ => rfl⟩⟩
      refine ⟨germ (ConstShv k T) b.mem t,Quot.sound
        ⟨openInter V b.openSet,⟨(v z).mp w,b.mem⟩,fun _ u => u.2,fun _ u => u.2,?_⟩⟩
      exact Subtype.ext (funext fun y => (e y.val ((v y.val).mpr y.property.1)).symm)

def pt : TopSpace (ULift.{u} Bool) where
  IsOpen V := V ⟨false⟩ → V ⟨true⟩
  isOpen_univ := id
  isOpen_inter _ _ a b h := ⟨a h.1,b h.2⟩
  isOpen_sUnion _ _ a := fun ⟨i,h⟩ => ⟨i,a i h⟩

def single : OpenSet pt.{u} := ⟨fun x => x.down = true,fun _ => rfl⟩

lemma fail (k : KField K) : ¬ IsFlabby (ConstOpenShv k pt single) := by
  intro h
  let s : Sec (ConstOpenShv k pt single) single :=
    ⟨⟨fun _ => k.one,fun x => ⟨single,x.property,fun _ a => a,fun _ _ => rfl⟩⟩,
      fun x a => (a x.property).elim⟩
  obtain ⟨g,e⟩ := h single s
  obtain ⟨W,w,i,d⟩ := g.val.property ⟨⟨false⟩,trivial⟩
  apply k.zero_ne_one
  exact (g.property ⟨⟨false⟩,trivial⟩ (by change false ≠ true; decide)).symm.trans
    ((d ⟨true⟩ (W.property w)).symm.trans
      (congrArg (fun t : Sec (ConstOpenShv k pt single) single => t.val.val ⟨⟨true⟩,rfl⟩) e))

def ident (V : KVec k) : KLin V V := ⟨id,fun _ _ => rfl,fun _ _ => rfl⟩
end
end God

open God
universe u

theorem OMA.solution : type_of% @OMA.S_mo_337645.main := by
  refine ⟨fun _ _ _ _ F => ⟨resolution F,resolved F⟩,?_,?_,?_⟩
  · intro K k X T U J h
    refine ⟨pushed U J,fun n => ⟨?_,pushGood _ (h n).2⟩,fun _ => rfl,
      fun _ => ident _,fun _ => ident _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    exact fun V s => (h n).1 (preimageOpen _ V) s
  · intro K k X T U
    let f := openToConstHom k T U
    let g := constToClosedHom k T U
    have h := basic k U
    exact ⟨h.1,h.2.1,h.2.2,resolution _,resolution _,resolution _,
      fun n => dm (imap f n),fun n => dm (imap g n),
      resolved _,resolved _,resolved _,natural f 0,natural g 0,
      fun n => natural f (n+1),fun n => natural g (n+1),
      fun n => rows _ _ (iterSes f g h n) (openUniv T)⟩
  · exact ⟨ULift Bool,pt,single,⟨⟨true⟩,rfl⟩,⟨⟨false⟩,by change false ≠ true; decide⟩,fun _ k => God.fail k⟩
