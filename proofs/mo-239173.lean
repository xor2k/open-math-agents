import OMAStatements.S_mo_239173
import Mathlib

open OMA.S_mo_239173
namespace MV


instance (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩
instance (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A B D : AbGroup}
def hom (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

abbrev C (X : ChainComplex) (n : ℕ) := (X.grp n).Carrier
abbrev H (X : ChainComplex) (n : ℕ) := (homologyAb X n).Carrier
abbrev d (X : ChainComplex) (n : ℕ) := hom (X.d n)

structure Model (X : ChainComplex) (T : ℕ → AbGroup) where
  R : ∀ n, C X n → (T n).Carrier → Prop
  add : ∀ {n x y a b}, R n x a → R n y b → R n (x+y) (a+b)
  neg : ∀ {n x a}, R n x a → R n (-x) (-a)
  single : ∀ {n x a b}, R n x a → R n x b → a = b
  ker : ∀ {n x}, R n x 0 ↔ ∃ y, d X n y = x
  rep : ∀ {n} a, ∃ x, R n x a
  cyc : ∀ {n x}, (∃ a, R n x a) ↔ isCycle X n x

variable {X Y Z : ChainComplex} {n : ℕ}
def rel (X : ChainComplex) (n : ℕ) (x : C X n) (a : H X n) :=
  ∃ h : isCycle X n x, Quot.mk (Homologous X n) ⟨x,h⟩ = a

lemma eqH (u v : Cycle X n) :
    Quot.mk (Homologous X n) u = Quot.mk (Homologous X n) v ↔
    ∃ b, d X n b = u.val - v.val := by
  have e : Equivalence (Homologous X n) := by
    constructor
    · intro a
      exact ⟨0, show d X n 0 = a.val - a.val by simp⟩
    · rintro a b ⟨x,h⟩
      change d X n x = a.val - b.val at h
      exact ⟨-x, show d X n (-x) = b.val - a.val by rw [map_neg,h,neg_sub]⟩
    · rintro a b c ⟨x,h⟩ ⟨y,k⟩
      change d X n x = a.val - b.val at h
      change d X n y = b.val - c.val at k
      exact ⟨x+y, show d X n (x+y) = a.val - c.val by rw [map_add,h,k,sub_add_sub_cancel]⟩
  exact ⟨fun h => e.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound (show Homologous X n u v from h)⟩

def standard (X : ChainComplex) : Model X (homologyAb X) where
  R := rel X
  add := by
    rintro n x y a b ⟨hx,rfl⟩ ⟨hy,rfl⟩
    refine ⟨?_,rfl⟩
    cases n with
    | zero => trivial
    | succ k => exact (map_add (d X k) x y).trans (by rw [show d X k x = 0 from hx, show d X k y = 0 from hy,zero_add]; rfl)
  neg := by
    rintro n x a ⟨hx,rfl⟩
    refine ⟨?_,rfl⟩
    cases n with
    | zero => trivial
    | succ k => exact (map_neg (d X k) x).trans (by rw [show d X k x = 0 from hx,neg_zero]; rfl)
  rep := by
    intro n a
    induction a using Quot.ind with | _ z => exact ⟨_,z.2,rfl⟩
  cyc := by
    exact fun {n x} => ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_,h,rfl⟩⟩
  single := by rintro n x a b ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
  ker := by
    intro n x
    have hz : isCycle X n 0 := by cases n with
      | zero => trivial
      | succ k => exact map_zero (d X k)
    constructor
    · rintro ⟨h,e⟩
      simpa using (eqH ⟨x,h⟩ (⟨0,hz⟩ : Cycle X n)).mp e
    · rintro ⟨y,rfl⟩
      have h : isCycle X n (d X n y) := by cases n with
        | zero => trivial
        | succ k => exact X.d_comp_d k y
      exact ⟨h,(eqH ⟨_,h⟩ (⟨0,hz⟩ : Cycle X n)).mpr ⟨y,(sub_zero _).symm⟩⟩

variable {S T W : ℕ → AbGroup}
lemma Model.sub (M : Model X S) {x y : C X n} {a b}
    (h : M.R n x a) (k : M.R n y b) : M.R n (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using M.add h (M.neg k)

lemma Model.bound (M : Model X S) (y : C X (n+1)) :
    M.R n (d X n y) 0 := M.ker.mpr ⟨y,rfl⟩

lemma Model.closed (M : Model X S) {x : C X (n+1)} {a}
    (h : M.R (n+1) x a) : d X n x = 0 := M.cyc.mp ⟨a,h⟩

def SES (i : A.Carrier →+ B.Carrier) (p : B.Carrier →+ D.Carrier) :=
  Function.Injective i ∧ (∀ b, p b = 0 ↔ ∃ a, i a = b) ∧ Function.Surjective p

structure Seq (L : Model X S) (M : Model Y T) (N : Model Z W) where
  i : ∀ n, C X n →+ C Y n
  p : ∀ n, C Y n →+ C Z n
  ses : ∀ n, SES (i n) (p n)
  di : ∀ n x, d Y n (i (n+1) x) = i n (d X n x)
  dp : ∀ n x, d Z n (p (n+1) x) = p n (d Y n x)
  f : ∀ n, (S n).Carrier →+ (T n).Carrier
  g : ∀ n, (T n).Carrier →+ (W n).Carrier
  fi : ∀ {n x a}, L.R n x a → M.R n (i n x) (f n a)
  gp : ∀ {n x a}, M.R n x a → N.R n (p n x) (g n a)

namespace Seq
variable {L : Model X S} {M : Model Y T} {N : Model Z W} (s : Seq L M N)
lemma pi (x : C X n) : s.p n (s.i n x) = 0 :=
  ((s.ses n).2.1 _).mpr ⟨x,rfl⟩

lemma liftCycle (x : C X n) {a} (h : M.R n (s.i n x) a) : ∃ c, L.R n x c := by
  apply L.cyc.mpr
  cases n with
  | zero => trivial
  | succ k =>
    change d X k x = 0
    apply (s.ses k).1
    rw [← s.di,M.closed h,map_zero]

def R (n : ℕ) (w : (W (n+1)).Carrier) (c : (S n).Carrier) :=
  ∃ (y : C Y (n+1)) (x : C X n), N.R (n+1) (s.p (n+1) y) w ∧
    s.i n x = d Y n y ∧ L.R n x c

lemma total (w : (W (n+1)).Carrier) : ∃ c, s.R n w c := by
  obtain ⟨z,h⟩ := N.rep w
  obtain ⟨y,rfl⟩ := (s.ses _).2.2 z
  obtain ⟨x,e⟩ := ((s.ses n).2.1 (d Y n y)).mp (by rw [← s.dp,N.closed h])
  obtain ⟨c,k⟩ := s.liftCycle x (a := 0) (by rw [e]; exact M.bound y)
  exact ⟨c,y,x,h,e,k⟩

lemma uniq {w : (W (n+1)).Carrier} {a b} (h : s.R n w a) (k : s.R n w b) : a = b := by
  obtain ⟨y,x,hy,e,hx⟩ := h
  obtain ⟨v,u,hv,f,hu⟩ := k
  have t := N.sub hy hv
  rw [sub_self,← map_sub] at t
  obtain ⟨z,hz⟩ := N.ker.mp t
  obtain ⟨r,rfl⟩ := (s.ses _).2.2 z
  rw [s.dp] at hz
  obtain ⟨q,hq⟩ := ((s.ses _).2.1 (y-v-d Y (n+1) r)).mp (by rw [map_sub,hz,sub_self])
  have eq : d X n q = x-u := by
    apply (s.ses n).1
    rw [← s.di,hq,map_sub,map_sub,show d Y n (d Y (n+1) r) = 0 from Y.d_comp_d n r,
      sub_zero,map_sub,e,f]
  exact sub_eq_zero.mp (L.single (L.sub hx hu) (L.ker.mpr ⟨q,eq⟩))

noncomputable def conn (n : ℕ) : AbHom (W (n+1)) (S n) where
  toFun w := (s.total w).choose
  map_add a b := by
    apply s.uniq (s.total _).choose_spec
    obtain ⟨y,x,h,e,k⟩ := (s.total a).choose_spec
    obtain ⟨v,u,l,f,m⟩ := (s.total b).choose_spec
    exact ⟨y+v,x+u,by rw [map_add]; exact N.add h l,by rw [map_add,map_add,e,f],L.add k m⟩

lemma spec (w : (W (n+1)).Carrier) : s.R n w ((s.conn n).toFun w) :=
  (s.total w).choose_spec

lemma middle (b : (T n).Carrier) : s.g n b = 0 ↔ ∃ a, s.f n a = b := by
  constructor
  · intro e
    obtain ⟨y,h⟩ := M.rep b
    have t := s.gp h
    rw [e] at t
    obtain ⟨z,hz⟩ := N.ker.mp t
    obtain ⟨r,rfl⟩ := (s.ses _).2.2 z
    rw [s.dp] at hz
    obtain ⟨x,hx⟩ := ((s.ses n).2.1 (y-d Y n r)).mp (by rw [map_sub,hz,sub_self])
    have u := M.sub h (M.bound r)
    rw [sub_zero,← hx] at u
    obtain ⟨a,k⟩ := s.liftCycle x u
    exact ⟨a,M.single (s.fi k) u⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,h⟩ := L.rep a
    have t := s.gp (s.fi h)
    rw [s.pi] at t
    exact N.single t (N.ker.mpr ⟨0,map_zero _⟩)

lemma right (w : (W (n+1)).Carrier) :
    (s.conn n).toFun w = 0 ↔ ∃ b, s.g (n+1) b = w := by
  constructor
  · intro e
    obtain ⟨y,x,h,f,k⟩ := s.spec w
    rw [e] at k
    obtain ⟨q,rfl⟩ := L.ker.mp k
    obtain ⟨b,t⟩ := (M.cyc (n := n+1) (x := y-s.i _ q)).mpr
      (show d Y n _ = 0 by rw [map_sub,s.di,f,sub_self])
    have u := s.gp t
    rw [map_sub,s.pi,sub_zero] at u
    exact ⟨b,N.single u h⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨y,h⟩ := M.rep b
    exact s.uniq (s.spec _) ⟨y,0,s.gp h,by rw [map_zero,M.closed h],L.ker.mpr ⟨0,map_zero _⟩⟩

lemma left (a : (S n).Carrier) : s.f n a = 0 ↔ ∃ w, (s.conn n).toFun w = a := by
  constructor
  · intro e
    obtain ⟨x,h⟩ := L.rep a
    have t := s.fi h
    rw [e] at t
    obtain ⟨y,k⟩ := M.ker.mp t
    obtain ⟨w,u⟩ := (N.cyc (n := n+1) (x := s.p _ y)).mpr
      (show d Z n _ = 0 by rw [s.dp,k,s.pi])
    exact ⟨w,s.uniq (s.spec w) ⟨y,x,u,k.symm,h⟩⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨y,x,_,e,h⟩ := s.spec w
    exact M.single (s.fi h) (M.ker.mpr ⟨y,e.symm⟩)

lemma last (w : (W 0).Carrier) : ∃ b, s.g 0 b = w := by
  obtain ⟨z,h⟩ := N.rep w
  obtain ⟨y,rfl⟩ := (s.ses _).2.2 z
  obtain ⟨b,k⟩ := (M.cyc (n := 0) (x := y)).mpr trivial
  exact ⟨b,N.single (s.gp k) h⟩
end Seq

def pair (X Y : ChainComplex) : ChainComplex where
  grp n := prodAb (X.grp n) (Y.grp n)
  d n := ⟨fun p => (d X n p.1,d Y n p.2),fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩
  d_comp_d n p := Prod.ext (X.d_comp_d n p.1) (Y.d_comp_d n p.2)

def both (X Y : ChainComplex) :
    Model (pair X Y) (fun n => prodAb (homologyAb X n) (homologyAb Y n)) where
  R n p a := (standard X).R n p.1 a.1 ∧ (standard Y).R n p.2 a.2
  add h k := ⟨(standard X).add h.1 k.1,(standard Y).add h.2 k.2⟩
  neg h := ⟨(standard X).neg h.1,(standard Y).neg h.2⟩
  single h k := Prod.ext ((standard X).single h.1 k.1) ((standard Y).single h.2 k.2)
  rep := by
    intro n a
    obtain ⟨x,h⟩ := (standard X).rep (n := n) a.1
    obtain ⟨y,k⟩ := (standard Y).rep (n := n) a.2
    exact ⟨(x,y),h,k⟩
  ker := by
    intro n p
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨x,hx⟩ := (standard X).ker.mp h
      obtain ⟨y,hy⟩ := (standard Y).ker.mp k
      exact ⟨(x,y),Prod.ext hx hy⟩
    · rintro ⟨q,rfl⟩
      exact ⟨(standard X).bound q.1,(standard Y).bound q.2⟩
  cyc := by
    intro n p
    constructor
    · rintro ⟨a,h,k⟩
      cases n with
      | zero => trivial
      | succ m => exact Prod.ext ((standard X).closed h) ((standard Y).closed k)
    · intro h
      have e : isCycle X n p.1 ∧ isCycle Y n p.2 := by
        cases n with
        | zero => exact ⟨trivial,trivial⟩
        | succ m => exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
      obtain ⟨a,ha⟩ := (standard X).cyc.mpr e.1
      obtain ⟨b,hb⟩ := (standard Y).cyc.mpr e.2
      exact ⟨(a,b),ha,hb⟩

lemma induced (f : ChainMap X Y) {x : C X n} {a} (h : (standard X).R n x a) :
    (standard Y).R n (hom (f.f n) x) ((inducedHomologyHom f n).toFun a) := by
  obtain ⟨hx,rfl⟩ := h
  refine ⟨?_,rfl⟩
  cases n with
  | zero => trivial
  | succ k =>
    exact (f.comm k x).trans (show hom (f.f k) (d X k x) = 0 by rw [show d X k x = 0 from hx,map_zero])

variable {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G)
abbrev O (U : SaturatedSubgroupoid G) (A : AbGroup) :=
  orbifoldChainComplex (restrictDeltaGroupoid G U) A

def sequenceMV (A : AbGroup) (h : ∀ n, SES (hom (mvChainAlpha U V A n)) (hom (mvChainBeta U V A n))) :
    Seq (standard (O (interSubgroupoid U V) A)) (both (O U A) (O V A))
      (standard (orbifoldChainComplex G A)) where
  i n := hom (mvChainAlpha U V A n)
  p n := hom (mvChainBeta U V A n)
  ses := h
  di n x := Prod.ext ((deltaChainMap (inclInterLeft U V) A).comm n x)
    ((map_neg (d (O V A) n) _).trans (congrArg (O V A |>.grp n |>.neg)
      ((deltaChainMap (inclInterRight U V) A).comm n x)))
  dp n y := (map_add (d (orbifoldChainComplex G A) n) _ _).trans
    (congrArg₂ ((orbifoldChainComplex G A).grp n).add
      ((deltaChainMap (inclToTotal U) A).comm n y.1) ((deltaChainMap (inclToTotal V) A).comm n y.2))
  f n := hom (mvHomologyAlpha U V A n)
  g n := hom (mvHomologyBeta U V A n)
  fi h := ⟨induced (deltaChainMap (inclInterLeft U V) A) h,
    (standard (O V A)).neg (induced (deltaChainMap (inclInterRight U V) A) h)⟩
  gp h := (standard _).add (induced (deltaChainMap (inclToTotal U) A) h.1)
    (induced (deltaChainMap (inclToTotal V) A) h.2)

section
variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
abbrev F (α : Type) [DecidableEq α] (A : AbGroup) := (freeChainAb α A).Carrier
abbrev push (A : AbGroup) (f : α → β) := hom (mapFreeChain A f)
def unitC (x : α) (a : A.Carrier) : F α A := Quot.mk (listEq A) [(x,a)]

lemma inductionF {P : F α A → Prop} (x : F α A) (z : P 0)
    (step : ∀ i a y, P y → P (unitC i a + y)) : P x := by
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => exact z
  | cons p l ih => exact step p.1 p.2 _ ih

def ev (A : AbGroup) (i : α) : F α A →+ A.Carrier :=
  AddMonoidHom.mk' (Quot.lift (fun l => listCoeff A l i) (fun _ _ h => h i)) (by
    intro x y
    induction x using Quot.ind with | _ l =>
    induction y using Quot.ind with | _ r =>
    change listCoeff A (l ++ r) i = A.add (listCoeff A l i) (listCoeff A r i)
    induction l with
    | nil => exact (A.zero_add _).symm
    | cons p l ih =>
      simp only [listCoeff,List.cons_append,List.foldr_cons] at *
      split <;> rw [ih]
      try rw [A.add_assoc])

lemma extF {x y : F α A} (h : ∀ i, ev A i x = ev A i y) : x = y := by
  induction x using Quot.ind with | _ l =>
  induction y using Quot.ind with | _ r =>
  exact Quot.sound h

lemma evU (i j : α) (a : A.Carrier) : ev A i (unitC j a) = if j = i then a else 0 := by
  change (if j = i then A.add a A.zero else A.zero) = _
  rw [A.add_zero]
  rfl

lemma pu (f : α → β) (i : α) (a : A.Carrier) : push A f (unitC i a) = unitC (f i) a := rfl

lemma inside {f : α → β} (hf : Function.Injective f) (i : α) (x : F α A) :
    ev A (f i) (push A f x) = ev A i x := by
  induction x using inductionF with
  | z => simp
  | step j a y ih => simp only [map_add,pu,evU,ih,hf.eq_iff]

lemma outside {f : α → β} {i : β} (h : ¬ ∃ j, f j = i) (x : F α A) :
    ev A i (push A f x) = 0 := by
  induction x using inductionF with
  | z => simp
  | step j a y ih => rw [map_add,pu,map_add,evU,if_neg (fun e => h ⟨j,e⟩),ih,zero_add]

lemma injF {f : α → β} (hf : Function.Injective f) : Function.Injective (push A f) := by
  intro x y h
  exact extF fun i => by rw [← inside hf i x,h,inside hf]

lemma liftF (f : α → β) (x : F β A) :
    ∃ y, ∀ i, (∃ j, f j = i) → ev A i (push A f y) = ev A i x := by
  classical
  induction x using inductionF with
  | z => exact ⟨0,by simp⟩
  | step j a x ih =>
    obtain ⟨y,h⟩ := ih
    by_cases t : ∃ k, f k = j
    · obtain ⟨k,rfl⟩ := t
      exact ⟨unitC k a + y, fun i e => by rw [map_add,pu,map_add,map_add,h i e]⟩
    · exact ⟨y,fun i e => by
        have ne : j ≠ i := fun eq => t (eq.symm ▸ e)
        rw [map_add,evU,if_neg ne,zero_add,h i e]⟩

lemma compF {i : δ → α} {j : δ → β} {k : α → γ} {l : β → γ}
    (h : ∀ x, k (i x) = l (j x)) (x : F δ A) :
    push A k (push A i x) = push A l (push A j x) := by
  induction x using inductionF with
  | z => simp
  | step x a y ih => simp only [map_add,pu,ih,h]

lemma square (A : AbGroup) (i : δ → α) (j : δ → β) (k : α → γ) (l : β → γ)
    (hk : Function.Injective k) (hl : Function.Injective l)
    (hi : Function.Injective i) (comm : ∀ x, k (i x) = l (j x))
    (cover : ∀ x, (∃ u, k u = x) ∨ ∃ v, l v = x)
    (meet : ∀ u v, k u = l v → ∃ x, i x = u) :
    Function.Injective (fun x : F δ A => (push A i x,-push A j x)) ∧
    (∀ p : F α A × F β A, push A k p.1 + push A l p.2 = 0 ↔
      ∃ x, (push A i x,-push A j x) = p) ∧
    ∀ w : F γ A, ∃ p : F α A × F β A, push A k p.1 + push A l p.2 = w := by
  refine ⟨fun _ _ e => injF hi (congrArg Prod.fst e),?_,?_⟩
  · intro p
    constructor
    · intro e
      obtain ⟨x,h⟩ := liftF i p.1
      have ex : push A i x = p.1 := by
        apply extF
        intro u
        by_cases t : ∃ a, i a = u
        · exact h u t
        have ne : ¬ ∃ v, l v = k u := fun ⟨v,hv⟩ => t (meet u v hv.symm)
        rw [outside t,← inside hk u p.1,eq_neg_of_add_eq_zero_left e,map_neg,outside ne,neg_zero]
      refine ⟨x,Prod.ext ex (injF hl ?_)⟩
      rw [map_neg,← compF comm,ex]
      exact (neg_eq_of_add_eq_zero_right e)
    · rintro ⟨x,rfl⟩
      change push A k (push A i x) + push A l (-push A j x) = 0
      rw [map_neg,compF comm,add_neg_cancel]
  · intro w
    induction w using inductionF with
    | z => exact ⟨(0,0),by simp⟩
    | step x a y ih =>
      obtain ⟨⟨u,v⟩,h⟩ := ih
      change push A k u + push A l v = y at h
      subst y
      rcases cover x with ⟨r,rfl⟩ | ⟨r,rfl⟩
      · exact ⟨(unitC r a + u,v),by simp only [map_add,pu,add_assoc]⟩
      · exact ⟨(u,unitC r a + v),by simp only [map_add,pu]; rw [add_left_comm]⟩
end

section
variable {K : SmallGroupoid} {P Q : K.Obj → Bool}
def forgetF (K : SmallGroupoid) (P : K.Obj → Bool) :
    GroupoidFunctor (restrictSmallGroupoid K P) K :=
  ⟨fun x => x.val,fun f => f,fun _ => rfl,fun _ _ => rfl⟩

lemma forgetInj (K : SmallGroupoid) (P : K.Obj → Bool) (n : ℕ) :
    Function.Injective (mapNerve (n := n) (forgetF K P)) := by
  have aux : ∀ {x : (restrictSmallGroupoid K P).Obj}
      (a b : NerveChain (restrictSmallGroupoid K P) n x),
      mapNerveChain (forgetF K P) a = mapNerveChain (forgetF K P) b → a = b := by
    induction n with
    | zero => intro x a b; cases a; cases b; intros; rfl
    | succ n ih =>
      intro x a b
      cases a with | @cons _ _ y f r =>
      cases b with | @cons _ _ z g t =>
      intro h
      obtain ⟨e,_,_⟩ := NerveChain.cons.inj h
      have yz : y = z := Subtype.ext e
      subst z
      obtain ⟨_,hf,hr⟩ := NerveChain.cons.inj h
      have fg : f = g := eq_of_heq hf
      exact congrArg₂ (fun (u : (restrictSmallGroupoid K P).Mor x y) v => NerveChain.cons u v)
        fg (ih r t (eq_of_heq hr))
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have e : x = y := Subtype.ext (congrArg Sigma.fst h)
  subst y
  exact congrArg (Sigma.mk x) (aux a b (eq_of_heq (Sigma.mk.inj h).2))

lemma forgetSurj (sat : ∀ {x y}, K.Mor x y → P x = P y)
    (a : NerveSimplex K n) (h : P a.1 = true) :
    ∃ b, mapNerve (forgetF K P) b = a := by
  have aux : ∀ {x : K.Obj} (r : NerveChain K n x) (hx : P x = true),
      ∃ t : NerveChain (restrictSmallGroupoid K P) n ⟨x,hx⟩, mapNerveChain (forgetF K P) t = r := by
    clear h a
    induction n with
    | zero => intro x r hx; cases r; exact ⟨.nil _,rfl⟩
    | succ n ih =>
      intro x r hx
      cases r with | @cons _ _ y f t =>
      have hy := (sat f).symm.trans hx
      obtain ⟨u,hu⟩ := ih t hy
      let g : (restrictSmallGroupoid K P).Mor ⟨x,hx⟩ ⟨y,hy⟩ := f
      exact ⟨.cons (y := ⟨y,hy⟩) g u,congrArg (NerveChain.cons f) hu⟩
  obtain ⟨t,ht⟩ := aux a.2 h
  exact ⟨⟨⟨a.1,h⟩,t⟩,congrArg (Sigma.mk a.1) ht⟩

def incF (K : SmallGroupoid) (P Q : K.Obj → Bool) (h : ∀ x, P x = true → Q x = true) :
    GroupoidFunctor (restrictSmallGroupoid K P) (restrictSmallGroupoid K Q) :=
  ⟨fun x => ⟨x.val,h _ x.property⟩,fun f => f,fun _ => rfl,fun _ _ => rfl⟩

lemma forgetInc (h : ∀ x, P x = true → Q x = true)
    (a : NerveSimplex (restrictSmallGroupoid K P) n) :
    mapNerve (forgetF K Q) (mapNerve (incF K P Q h) a) = mapNerve (forgetF K P) a := by
  have aux : ∀ {x} (r : NerveChain (restrictSmallGroupoid K P) n x),
      mapNerveChain (forgetF K Q) (mapNerveChain (incF K P Q h) r) =
      mapNerveChain (forgetF K P) r := by
    clear a
    induction n with
    | zero => intro x r; cases r; rfl
    | succ n ih =>
      intro x r
      cases r with | cons f t =>
      exact congrArg (NerveChain.cons ((forgetF K P).map f)) (ih t)
  exact congrArg (Sigma.mk _) (aux a.2)
end

lemma chains (cov : IsOrbifoldCover G U V) (A : AbGroup) (n : ℕ) :
    SES (hom (mvChainAlpha U V A n)) (hom (mvChainBeta U V A n)) := by
  let i := (inclInterLeft U V).map n
  let j := (inclInterRight U V).map n
  let k := (inclToTotal U).map n
  let l := (inclToTotal V).map n
  let m := (inclToTotal (interSubgroupoid U V)).map n
  have ei : ∀ x, k (i x) = m x := fun x =>
    forgetInc (K := G.level n) (P := (interSubgroupoid U V).mem n) (Q := U.mem n)
      (fun _ h => (Bool.and_eq_true _ _ |>.mp h).1) x
  have ej : ∀ x, l (j x) = m x := fun x =>
    forgetInc (K := G.level n) (P := (interSubgroupoid U V).mem n) (Q := V.mem n)
      (fun _ h => (Bool.and_eq_true _ _ |>.mp h).2) x
  have inj (W : SaturatedSubgroupoid G) : Function.Injective ((inclToTotal W).map n) :=
    forgetInj (G.level n) (W.mem n) n
  have sur (W : SaturatedSubgroupoid G) (x : NerveSimplex (G.level n) n) (h : W.mem n x.1 = true) :
      ∃ y, (inclToTotal W).map n y = x := forgetSurj (P := W.mem n) (W.saturated n) x h
  apply square A i j k l (inj U) (inj V) _ (fun x => (ei x).trans (ej x).symm)
  · intro x
    exact (cov n x.1).imp (sur U x) (sur V x)
  · intro u v e
    have hv : V.mem n (k u).1 = true := by rw [e]; exact v.1.2
    obtain ⟨x,hx⟩ := sur (interSubgroupoid U V) (k u) ((Bool.and_eq_true _ _).mpr ⟨u.1.2,hv⟩)
    exact ⟨x,inj U ((ei x).trans hx)⟩
  · intro x y e
    exact inj (interSubgroupoid U V) ((ei x).symm.trans ((congrArg k e).trans (ei y)))

lemma les (cov : IsOrbifoldCover G U V) (A : AbGroup) :
    ∃ conn, IsMayerVietorisLES G U V A conn := by
  let s := sequenceMV U V A (chains U V cov A)
  exact ⟨s.conn,fun _ => s.middle,fun _ => s.right,fun _ => s.left,s.last⟩

def satSub {Γ : SmallGroup} {act : DeltaGroupAction Γ} (u : InvariantSubDelta act) :
    SaturatedSubgroupoid (actionDeltaGroupoid Γ act) where
  mem := u.mem
  closed_face := u.closed_face
  saturated n {x _y} f := (u.invariant n f.val x).symm.trans (congrArg (u.mem n) f.property)

section
variable {α : Type} [DecidableEq α]
abbrev I (α : Type) [DecidableEq α] := F α intAb
def atom (x : α) (a : ℤ) : I α := unitC (A := intAb) x a
def coeff (x : α) : I α →+ ℤ := AddMonoidHom.mk' (ev intAb x) (ev intAb x).map_add
lemma ca (x y : α) (a : ℤ) : coeff x (atom y a) = if y = x then a else 0 :=
  evU (A := intAb) x y a
lemma indI {P : I α → Prop} (x : I α) (z : P 0)
    (step : ∀ i (a : ℤ) y, P y → P (atom i a + y)) : P x := inductionF x z step
lemma extI {x y : I α} (h : ∀ i, coeff i x = coeff i y) : x = y := extF h
end

abbrev DC (E : DeltaSet) := deltaChainComplex E intAb
abbrev bd (E : DeltaSet) (n : ℕ) : I (E.Simplex (n+1)) →+ I (E.Simplex n) := hom (deltaBoundary E intAb n)
lemma edge (E : DeltaSet) (x : E.Simplex 1) (a : ℤ) :
    bd E 0 (atom x a) = atom (E.face 0 x) a - atom (E.face 1 x) a := by
  change (0 : I (E.Simplex 0)) + atom (E.face 0 x) a + -atom (E.face 1 x) a = _
  rw [zero_add,sub_eq_add_neg]
lemma tri (E : DeltaSet) (x : E.Simplex 2) (a : ℤ) :
    bd E 1 (atom x a) =
      atom (E.face 0 x) a - atom (E.face 1 x) a + atom (E.face 2 x) a := by
  change (0 : I (E.Simplex 1)) + atom (E.face 0 x) a + -atom (E.face 1 x) a +
    atom (E.face 2 x) a = _
  rw [zero_add,sub_eq_add_neg]

lemma coarse (a : H (DC ptDeltaSet) 1) : a = 0 := by
  obtain ⟨x,h⟩ := (standard _).rep a
  apply (standard _).single h
  apply (standard _).ker.mpr
  change ∃ y, bd ptDeltaSet 1 y = (x : I (ptDeltaSet.Simplex 1))
  change I (ptDeltaSet.Simplex 1) at x
  clear h
  induction x using indI with
  | z => exact ⟨0,map_zero _⟩
  | step i b y ih =>
    obtain ⟨r,rfl⟩ := ih
    refine ⟨atom (α := ptDeltaSet.Simplex 2) PUnit.unit b + r,?_⟩
    erw [map_add,tri,sub_self,zero_add]
    cases i
    rfl

abbrev E := classifyingDeltaSet (actionDeltaGroupoid z2Group ptZ2Action)
def line (b : Bool) : E.Simplex 1 :=
  ⟨PUnit.unit,.cons (y := PUnit.unit) ⟨b,rfl⟩ (.nil _)⟩
def triangle (b c : Bool) : E.Simplex 2 :=
  ⟨PUnit.unit,.cons (y := PUnit.unit) ⟨b,rfl⟩ (.cons (y := PUnit.unit) ⟨c,rfl⟩ (.nil _))⟩
lemma lines (x : E.Simplex 1) : x = line false ∨ x = line true := by
  rcases x with ⟨x,r⟩
  cases r with | cons f t =>
  cases t
  rcases f with ⟨b,h⟩
  change Bool at b
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma tris (x : E.Simplex 2) : ∃ b c, x = triangle b c := by
  rcases x with ⟨x,r⟩
  cases r with | cons f t =>
  cases t with | cons g u =>
  cases u
  exact ⟨f.val,g.val,rfl⟩

lemma diff : line false ≠ line true := by decide
abbrev wt := coeff (line true)
lemma evenB (x : I (E.Simplex 1)) :
    (∃ y, bd E 1 y = x) ↔ wt x % 2 = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    induction y using indI with
    | z => simp
    | step i a y ih =>
      obtain ⟨b,c,rfl⟩ := tris i
      rw [map_add,tri,map_add,map_add,map_sub]
      change (wt (atom (line c) a) - wt (atom (line (xor c b)) a) +
        wt (atom (line b) a) + wt (bd E 1 y)) % 2 = 0
      cases b <;> cases c <;> simp only [wt,ca,Bool.false_xor,Bool.true_xor,
        Bool.not_true,Bool.not_false,diff,if_false,if_true] at * <;> omega
  · intro h
    let a := wt x / 2
    let b := coeff (line false) x + a
    refine ⟨atom (triangle true true) a + atom (triangle false false) b,?_⟩
    rw [map_add,tri,tri]
    change atom (line true) a - atom (line false) a + atom (line true) a +
      (atom (line false) b - atom (line false) b + atom (line false) b) = x
    apply extI
    intro i
    rcases lines i with rfl | rfl <;>
      simp only [map_add,map_sub,ca,diff,Ne.symm diff,if_false,if_true,b,a,wt] at * <;> omega

lemma parity {x : I (E.Simplex 1)} {a : H (DC E) 1}
    (h : (standard (DC E)).R 1 x a) : a = 0 ↔ wt x % 2 = 0 := by
  rw [← evenB]
  exact ⟨fun e => (standard (DC E)).ker.mp (e ▸ h),
    fun t => (standard (DC E)).single h ((standard (DC E)).ker.mpr t)⟩

lemma point : ∃ a : H (DC E) 1, a ≠ 0 ∧ a+a = 0 ∧ ∀ b : H (DC E) 1, b = 0 ∨ b = a := by
  let x := atom (line true) 1
  have hx : bd E 0 x = 0 := by
    unfold x
    rw [edge]
    exact sub_self _
  obtain ⟨a,h⟩ := ((standard (DC E)).cyc (n := 1) (x := x)).mpr hx
  have e : wt x = 1 := (ca _ _ _).trans (if_pos rfl)
  refine ⟨a,fun t => ?_,?_,?_⟩
  · have u := (parity h).mp t
    rw [e] at u
    contradiction
  · apply (parity ((standard (DC E)).add h h)).mpr
    change wt (x+x) % 2 = 0
    rw [map_add,e]
    decide
  · intro b
    obtain ⟨y,k⟩ := (standard (DC E)).rep b
    by_cases t : b = 0
    · exact Or.inl t
    right
    apply sub_eq_zero.mp
    apply (parity ((standard (DC E)).sub k h)).mpr
    have ne := mt (parity k).mpr t
    change I (E.Simplex 1) at y
    change wt (y-x) % 2 = 0
    rw [map_sub,e]
    omega

abbrev Gc := actionDeltaGroupoid z2Group circleZ2Action
abbrev J := interSubgroupoid circleCoverU circleCoverV
abbrev Rset (u : SaturatedSubgroupoid Gc) := classifyingDeltaSet (restrictDeltaGroupoid Gc u)
def vertex (b : Bool) : (Rset J).Simplex 0 := ⟨⟨b,rfl⟩,.nil _⟩
def pathU : (Rset circleCoverU).Simplex 1 :=
  ⟨⟨false,rfl⟩,.cons (y := ⟨false,rfl⟩) ⟨false,rfl⟩ (.nil _)⟩
def pathV : (Rset circleCoverV).Simplex 1 :=
  ⟨⟨true,rfl⟩,.cons (y := ⟨true,rfl⟩) ⟨false,rfl⟩ (.nil _)⟩
def gap := atom (vertex true) 1 - atom (vertex false) 1

lemma nonzeroGap : ¬ ∃ y, bd (Rset J) 0 y = gap := by
  rintro ⟨y,h⟩
  have z : y = 0 := by
    clear h
    induction y using indI with
    | z => rfl
    | step i a y ih =>
      have t : (! (i.1.val : Bool) && (i.1.val : Bool)) = true := i.1.property
      generalize (i.1.val : Bool) = b at t
      cases b <;> contradiction
  rw [z,map_zero] at h
  have q := congrArg (coeff (vertex true)) h
  have ne : vertex false ≠ vertex true := by decide
  simp [gap,ca,ne] at q

lemma kill {u : SaturatedSubgroupoid Gc} (f : DeltaMap (Rset J) (Rset u))
    (p : (Rset u).Simplex 1)
    (e : (Rset u).face 0 p = f.map 0 (vertex true))
    (k : (Rset u).face 1 p = f.map 0 (vertex false))
    {a} (h : (standard (O J intAb)).R 0 gap a) :
    (inducedHomologyHom (deltaChainMap f intAb) 0).toFun a = 0 := by
  apply (standard (O u intAb)).single (induced (deltaChainMap f intAb) h)
  apply (standard (O u intAb)).ker.mpr
  refine ⟨atom p 1,?_⟩
  change bd (Rset u) 0 (atom p 1) = push intAb (f.map 0) gap
  rw [edge,e,k,gap,map_sub]
  rfl

lemma circleCov : IsOrbifoldCover Gc circleCoverU circleCoverV := by
  intro n x
  match n with
  | 0 => exact Or.inl rfl
  | 1 => change Bool at x; cases x <;> decide
  | _+2 => exact Or.inl rfl

lemma circle {conn} (h : IsMayerVietorisLES Gc circleCoverU circleCoverV intAb conn) :
    ∃ z, (conn 0).toFun z ≠ 0 := by
  obtain ⟨a,t⟩ := ((standard (O J intAb)).cyc (n := 0) (x := gap)).mpr trivial
  have u := kill (u := circleCoverU) (inclInterLeft circleCoverU circleCoverV) pathU rfl rfl t
  have v := kill (u := circleCoverV) (inclInterRight circleCoverU circleCoverV) pathV rfl rfl t
  obtain ⟨z,e⟩ := (h.2.2.1 0 a).mp (Prod.ext u ((congrArg Neg.neg v).trans neg_zero))
  exact ⟨z,fun hz => nonzeroGap ((standard (O J intAb)).ker.mp ((e.symm.trans hz) ▸ t))⟩
end MV

open MV

theorem OMA.solution : type_of% @OMA.S_mo_239173.main := by
  refine ⟨?_,?_,⟨coarse,point⟩,circleCov,fun _ => circle⟩
  · intro G U V cov A
    refine ⟨?_,les U V cov A⟩
    intro n
    obtain ⟨i,e,p⟩ := chains U V cov A n
    exact ⟨fun _ _ h => i h,e,p⟩
  · intro Γ act U V cov A
    exact ⟨satSub U,satSub V,fun _ _ => rfl,fun _ _ => rfl,cov,les (satSub U) (satSub V) cov A⟩
