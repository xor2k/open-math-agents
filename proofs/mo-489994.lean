import OMAStatements.S_mo_489994
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_489994

namespace TwistedProof

variable {G A B E X : Type} {D : GroupData G}
  {a : AbGroup A} {b : AbGroup B} {e : AbGroup E} {u : AbGroup X}
  {M : GMod D a} {N : GMod D b} {P : GMod D e} {U : GMod D u}
  {C : GChainComplex D} {n : Nat}

private abbrev Z (C : GChainComplex D) (M : GMod D a) (n : Nat) :=
  {f : GHom (C.mod n) M // isCocycle C M n f}

private abbrev groupOf (a : AbGroup A) : AddCommGroup A where
  add := a.add
  zero := a.zero
  neg := a.neg
  add_assoc := a.add_assoc
  zero_add := a.zero_add
  add_zero := a.add_zero
  neg_add_cancel := a.neg_add_cancel
  add_comm := a.add_comm
  nsmul := @nsmulRec A ⟨a.zero⟩ ⟨a.add⟩
  zsmul := @zsmulRec A ⟨a.zero⟩ ⟨a.add⟩ ⟨a.neg⟩ (@nsmulRec A ⟨a.zero⟩ ⟨a.add⟩)

private theorem preservesZero (a : AbGroup A) (b : AbGroup B) (f : A → B)
    (h : ∀ x y, f (a.add x y) = b.add (f x) (f y)) : f a.zero = b.zero := by
  let _ := groupOf b
  apply add_left_cancel (a := f a.zero)
  change b.add (f a.zero) (f a.zero) = b.add (f a.zero) b.zero
  rw [← h, a.zero_add, b.add_zero]

private theorem preservesNeg (a : AbGroup A) (b : AbGroup B) (f : A → B)
    (h : ∀ x y, f (a.add x y) = b.add (f x) (f y)) (x : A) :
    f (a.neg x) = b.neg (f x) := by
  let _ := groupOf b
  apply add_right_cancel (b := f x)
  change b.add (f (a.neg x)) (f x) = b.add (b.neg (f x)) (f x)
  rw [← h, a.neg_add_cancel, b.neg_add_cancel, preservesZero a b f h]

private theorem mz (f : GHom M N) : f.toFun a.zero = b.zero :=
  preservesZero a b _ f.map_add

private theorem mn (f : GHom M N) (x : A) : f.toFun (a.neg x) = b.neg (f.toFun x) :=
  preservesNeg a b _ f.map_add x

private def zeroHom (M : GMod D a) (N : GMod D b) : GHom M N where
  toFun _ := b.zero
  map_add _ _ := (b.zero_add _).symm
  map_act g _ := (preservesZero b b _ (N.act_add g)).symm

private def diff (f g : GHom M N) : GHom M N where
  toFun x := b.add (f.toFun x) (b.neg (g.toFun x))
  map_add x y := by
    let _ := groupOf b
    rw [f.map_add, g.map_add]
    exact add_sub_add_comm (f.toFun x) (f.toFun y) (g.toFun x) (g.toFun y)
  map_act s x := by
    rw [f.map_act, g.map_act, N.act_add, preservesNeg b b _ (N.act_add s)]

private def comp (g : GHom N P) (f : GHom M N) : GHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_act s x := by rw [f.map_act, g.map_act]

private theorem exactRel {x y : Z C M n}
    (h : Quot.mk (cohomRel C M n) x = Quot.mk _ y) : cohomRel C M n x y := by
  let _ := groupOf a
  have re : ∀ f, cohomRel C M n f f := by
    cases n with
    | zero => exact fun _ _ => rfl
    | succ k => exact fun f => ⟨zeroHom (C.mod k) M, fun t => sub_self (f.val.toFun t)⟩
  have eu : ∀ f g l, cohomRel C M n f l → cohomRel C M n g l → cohomRel C M n f g := by
    cases n with
    | zero => exact fun _ _ _ p q t => (p t).trans (q t).symm
    | succ k =>
      rintro f g l ⟨v,hv⟩ ⟨w,hw⟩
      refine ⟨diff v w, fun t => ?_⟩
      dsimp only [diff]
      rw [← hv, ← hw]
      exact (sub_sub_sub_cancel_right (f.val.toFun t) (g.val.toFun t) (l.val.toFun t)).symm
  let s : Setoid (Z C M n) :=
    ⟨cohomRel C M n, re, fun {f g} p => eu g f g (re g) p,
      fun {f g l} p q => eu f l g p (eu l g l (re l) q)⟩
  exact @Quotient.exact _ s x y h

private theorem descend {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (g : β → α) (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (rel : ∀ x y, r x y ↔ s (f x) (f y)) :
    ∃ F : Quot r → Quot s, IsBijection F ∧ ∀ x, F (Quot.mk _ x) = Quot.mk _ (f x) := by
  let F : Quot r → Quot s := Quot.lift (fun x => Quot.mk s (f x))
    (fun x y h => Quot.sound ((rel x y).mp h))
  let H : Quot s → Quot r := Quot.lift (fun y => Quot.mk r (g y)) (by
    intro x y h
    apply Quot.sound
    rwa [rel, fg, fg])
  have left : ∀ x, H (F x) = x := by
    intro x
    induction x using Quot.ind with
    | _ v => exact congrArg (Quot.mk r) (gf v)
  refine ⟨F, ⟨fun x y h => (left x).symm.trans ((congrArg H h).trans (left y)), ?_⟩,
    fun _ => rfl⟩
  intro y
  induction y using Quot.ind with
  | _ v => exact ⟨Quot.mk r (g v), congrArg (Quot.mk s) (fg v)⟩

private def concentrate (f : Z C M n) : GChainMap C (emComplex M n) where
  f k :=
    { toFun := fun x h => f.val.toFun (h ▸ x)
      map_add := fun x y => funext fun h => by subst k; exact f.val.map_add x y
      map_act := fun g x => funext fun h => by subst k; exact f.val.map_act g x }
  comm k x := funext fun h => by subst k; exact (f.property x).symm

private def evaluate (φ : GChainMap C (emComplex M n)) : Z C M n :=
  ⟨{ toFun := fun x => (φ.f n).toFun x rfl
     map_add := fun x y => congrFun ((φ.f n).map_add x y) rfl
     map_act := fun g x => congrFun ((φ.f n).map_act g x) rfl },
   fun x => (congrFun (φ.comm n x) rfl).symm⟩

private theorem recover (φ : GChainMap C (emComplex M n)) :
    concentrate (evaluate φ) = φ := by
  have ext : ∀ p q : GChainMap C (emComplex M n), p.f = q.f → p = q := by
    rintro ⟨p,h⟩ ⟨q,l⟩ eq
    cases eq
    rfl
  apply ext
  funext k
  have he : ∀ p q : GHom (C.mod k) ((emComplex M n).mod k),
      p.toFun = q.toFun → p = q := by
    rintro ⟨p,_,_⟩ ⟨q,_,_⟩ eq
    cases eq
    rfl
  apply he
  funext x h
  subst k
  rfl

private theorem homotopy (f g : Z C M n) :
    cohomRel C M n f g ↔ GChainHomotopic (concentrate f) (concentrate g) := by
  let _ := groupOf a
  cases n with
  | zero =>
    constructor
    · intro p
      refine ⟨fun k => zeroHom (C.mod k) _, fun x => ?_, fun k x => ?_⟩
      · funext h
        exact sub_eq_zero.mpr (p x)
      · funext h
        exact absurd h (Nat.succ_ne_zero k)
    · rintro ⟨_,h,_⟩ x
      exact sub_eq_zero.mp (congrFun (h x) rfl)
  | succ m =>
    constructor
    · rintro ⟨v,hv⟩
      let H : ∀ k, GHom (C.mod k) ((emComplex M (m+1)).mod (k+1)) := fun k =>
        { toFun := fun x h => v.toFun (Nat.succ.inj h ▸ x)
          map_add := fun x y => funext fun h => by
            have hk : k = m := Nat.succ.inj h
            subst k
            exact v.map_add x y
          map_act := fun s x => funext fun h => by
            have hk : k = m := Nat.succ.inj h
            subst k
            exact v.map_act s x }
      refine ⟨H, fun x => ?_, fun k x => ?_⟩
      · funext h
        exact absurd h (Ne.symm (Nat.succ_ne_zero m))
      · funext h
        have hk : k = m := Nat.succ.inj h
        subst k
        exact (hv x).trans (a.zero_add _).symm
    · rintro ⟨H,_,h⟩
      refine ⟨{ toFun := fun x => (H m).toFun x rfl
                map_add := fun x y => congrFun ((H m).map_add x y) rfl
                map_act := fun s x => congrFun ((H m).map_act s x) rfl }, fun x => ?_⟩
      exact (congrFun (h m x) rfl).trans (a.zero_add _)

private theorem represent (C : GChainComplex D) (M : GMod D a) (n : Nat) :
    ∃ F : TwistedCohom C M n → TwistedHomotopy C M n, IsBijection F ∧
      ∀ f : Z C M n, ∃ φ : GChainMap C (emComplex M n),
        F (Quot.mk _ f) = Quot.mk _ φ ∧ ∀ x, (φ.f n).toFun x rfl = f.val.toFun x := by
  obtain ⟨F,hF,h⟩ := descend concentrate evaluate (fun _ => rfl) recover
    (homotopy (C := C) (M := M) (n := n))
  exact ⟨F,hF,fun f => ⟨concentrate f,h f,fun _ => rfl⟩⟩

private abbrev Cross (M : GMod D a) := {c : G → A // isCrossedHom M c}

private def sectionOf (c : Cross M) : SemidirectSection M where
  toFun g := (c.val g,g)
  is_section _ := rfl
  map_mul g h := Prod.ext (c.property g h) rfl

private def crossOf (s : SemidirectSection M) : Cross M :=
  ⟨fun g => (s.toFun g).1, fun g h => by
    have p := congrArg Prod.fst (s.map_mul g h)
    dsimp only [semidirectMul] at p
    rw [s.is_section] at p
    exact p⟩

private theorem recoverSection (s : SemidirectSection M) :
    sectionOf (crossOf s) = s := by
  have ext : ∀ p q : SemidirectSection M, p.toFun = q.toFun → p = q := by
    rintro ⟨p,_,_⟩ ⟨q,_,_⟩ eq
    cases eq
    rfl
  apply ext
  exact funext fun g => Prod.ext rfl (s.is_section g).symm

private theorem conjugacy (c d : Cross M) :
    cohom1Rel M c d ↔ sectionConjRel M (sectionOf c) (sectionOf d) := by
  have hi := D.inv_mul_cancel D.one
  rw [D.mul_one] at hi
  unfold cohom1Rel sectionConjRel
  apply exists_congr
  intro t
  apply forall_congr'
  intro g
  simp only [sectionOf, semidirectMul, semidirectInv, hi, M.act_one, D.one_mul,
    D.mul_one, preservesNeg a a _ (M.act_add g), Prod.mk.injEq, and_true]
  let _ := groupOf a
  change c.val g - d.val g = M.act g t - t ↔ d.val g = t + c.val g - M.act g t
  rw [sub_eq_sub_iff_add_eq_add, eq_sub_iff_add_eq, add_comm t, add_comm (d.val g), eq_comm]

private theorem sections (M : GMod D a) :
    ∃ F : GroupH1 M → SemidirectSectionClasses M, IsBijection F ∧
      ∀ c : Cross M, ∃ s : SemidirectSection M,
        F (Quot.mk _ c) = Quot.mk _ s ∧ ∀ g, s.toFun g = (c.val g,g) := by
  obtain ⟨F,hF,h⟩ := descend sectionOf crossOf (fun _ => rfl) recoverSection
    (conjugacy (M := M))
  exact ⟨F,hF,fun c => ⟨sectionOf c,h c,fun _ => rfl⟩⟩

section Connecting

variable (S : ShortExactGMod M P N)

private def Lifts (C : GChainComplex D) :=
  ∀ k (f : GHom (C.mod k) N), ∃ g : GHom (C.mod k) P,
    ∀ x, S.q.toFun (g.toFun x) = f.toFun x

private theorem qi (x : A) : S.q.toFun (S.ι.toFun x) = b.zero :=
  (S.exact _).mpr ⟨x,rfl⟩

private theorem kernelLift (f : GHom U P) (h : ∀ x, S.q.toFun (f.toFun x) = b.zero) :
    ∃ g : GHom U M, ∀ x, S.ι.toFun (g.toFun x) = f.toFun x := by
  let g := fun x => Classical.choose ((S.exact _).mp (h x))
  have hg : ∀ x, S.ι.toFun (g x) = f.toFun x :=
    fun x => Classical.choose_spec ((S.exact _).mp (h x))
  refine ⟨⟨g,fun x y => S.ι_inj _ _ ?_,fun s x => S.ι_inj _ _ ?_⟩,hg⟩
  · rw [S.ι.map_add, hg, hg, hg, f.map_add]
  · rw [S.ι.map_act, hg, hg, f.map_act]

private def Vanish (C : GChainComplex D) (P : GMod D e) (n : Nat) :=
  ∀ x y : TwistedCohom C P n, x = y

private theorem boundary (h : Vanish C P (n+1)) (v : Z C P (n+1)) :
    ∃ w : GHom (C.mod n) P, ∀ x, v.val.toFun x = w.toFun ((C.d n).toFun x) := by
  let z : Z C P (n+1) := ⟨zeroHom _ _,fun _ => rfl⟩
  obtain ⟨w,hw⟩ := exactRel (h (Quot.mk _ v) (Quot.mk _ z))
  let _ := groupOf e
  exact ⟨w,fun x => (sub_zero (v.val.toFun x)).symm.trans (hw x)⟩

private theorem liftRelation (L : Lifts S C) (h : Vanish C P n) (x y : Z C N n) :
    cohomRel C N n x y ↔
      ∃ w : Z C P n, ∀ t, S.q.toFun (w.val.toFun t) = (diff x.val y.val).toFun t := by
  let _ := groupOf b
  cases n with
  | zero =>
    constructor
    · intro r
      refine ⟨⟨zeroHom _ _,fun _ => rfl⟩,fun t => ?_⟩
      exact (mz S.q).trans (sub_eq_zero.mpr (r t)).symm
    · rintro ⟨w,hw⟩ t
      let z : Z C P 0 := ⟨zeroHom _ _,fun _ => rfl⟩
      have p := exactRel (h (Quot.mk _ w) (Quot.mk _ z))
      exact sub_eq_zero.mp ((hw t).symm.trans ((congrArg S.q.toFun (p t)).trans (mz S.q)))
  | succ k =>
    constructor
    · rintro ⟨g,hg⟩
      obtain ⟨v,hv⟩ := L k g
      refine ⟨⟨comp v (C.d k),fun t => ?_⟩, fun t => (hv _).trans (hg t).symm⟩
      dsimp only [comp]
      rw [C.d_comp_d, mz]
    · rintro ⟨w,hw⟩
      obtain ⟨v,hv⟩ := boundary h w
      exact ⟨comp S.q v,fun t => (hw t).symm.trans (congrArg S.q.toFun (hv t))⟩

private def Linked (x : Z C N n) (y : Z C M (n+1)) :=
  ∃ v : GHom (C.mod n) P, (∀ t, S.q.toFun (v.toFun t) = x.val.toFun t) ∧
    ∀ t, S.ι.toFun (y.val.toFun t) = v.toFun ((C.d n).toFun t)

private theorem forward (L : Lifts S C) (x : Z C N n) :
    ∃ y : Z C M (n+1), Linked S x y := by
  obtain ⟨v,hv⟩ := L n x.val
  obtain ⟨g,hg⟩ := kernelLift S (comp v (C.d n)) (fun t => (hv _).trans (x.property t))
  refine ⟨⟨g,fun t => S.ι_inj _ _ ?_⟩,v,hv,hg⟩
  rw [hg, mz S.ι]
  dsimp only [comp]
  rw [C.d_comp_d, mz]

private theorem backward (h : Vanish C P (n+1)) (y : Z C M (n+1)) :
    ∃ x : Z C N n, Linked S x y := by
  have hc : isCocycle C P (n+1) (comp S.ι y.val) := fun t =>
    (congrArg S.ι.toFun (y.property t)).trans (mz S.ι)
  obtain ⟨v,hv⟩ := boundary h ⟨_,hc⟩
  refine ⟨⟨comp S.q v,fun t => ?_⟩,v,fun _ => rfl,hv⟩
  exact (congrArg S.q.toFun (hv t).symm).trans (qi S _)

private theorem linkedRel (L : Lifts S C) (h : Vanish C P n)
    {x x' : Z C N n} {y y' : Z C M (n+1)}
    (p : Linked S x y) (p' : Linked S x' y') :
    cohomRel C N n x x' ↔ cohomRel C M (n+1) y y' := by
  obtain ⟨v,hv,iv⟩ := p
  obtain ⟨v',hv',iv'⟩ := p'
  let _ := groupOf b
  let _ := groupOf e
  rw [liftRelation S L h]
  constructor
  · rintro ⟨w,hw⟩
    have ker : ∀ t, S.q.toFun ((diff (diff v v') w.val).toFun t) = b.zero := by
      intro t
      dsimp only [diff]
      rw [S.q.map_add, S.q.map_add, mn, mn, hv, hv', hw]
      exact sub_self ((diff x.val x'.val).toFun t)
    obtain ⟨g,hg⟩ := kernelLift S _ ker
    refine ⟨g,fun t => S.ι_inj _ _ ?_⟩
    rw [S.ι.map_add, mn, iv, iv', hg]
    dsimp only [diff]
    rw [w.property t]
    exact (sub_zero _).symm
  · rintro ⟨g,hg⟩
    let w := diff (diff v v') (comp S.ι g)
    have hw : isCocycle C P n w := by
      intro t
      dsimp only [w, diff, comp]
      rw [← hg, S.ι.map_add, mn, iv, iv']
      exact sub_self _
    refine ⟨⟨w,hw⟩,fun t => ?_⟩
    dsimp only [w, diff, comp]
    rw [S.q.map_add, S.q.map_add, mn, mn, hv, hv', qi]
    exact sub_zero _

private theorem connecting (C : GChainComplex D) (n : Nat)
    (L : Lifts S C) (h : Vanish C P n) (h' : Vanish C P (n+1)) :
    ∃ F : TwistedCohom C N n → TwistedCohom C M (n+1), IsBijection F ∧
      ∀ x : Z C N n, ∃ (y : Z C M (n+1)) (v : GHom (C.mod n) P),
        F (Quot.mk _ x) = Quot.mk _ y ∧
        (∀ t, S.q.toFun (v.toFun t) = x.val.toFun t) ∧
        ∀ t, S.ι.toFun (y.val.toFun t) = v.toFun ((C.d n).toFun t) := by
  let f := fun x : Z C N n => Classical.choose (forward S L x)
  have hf : ∀ x, Linked S x (f x) := fun x => Classical.choose_spec (forward S L x)
  let F : TwistedCohom C N n → TwistedCohom C M (n+1) :=
    Quot.lift (fun x => Quot.mk _ (f x))
      (fun x y p => Quot.sound ((linkedRel S L h (hf x) (hf y)).mp p))
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro x y
    induction x using Quot.ind with
    | _ v =>
      induction y using Quot.ind with
      | _ w =>
        intro p
        apply Quot.sound
        apply (linkedRel S L h (hf v) (hf w)).mpr
        exact exactRel p
  · intro y
    induction y using Quot.ind with
    | _ w =>
      obtain ⟨x,hx⟩ := backward S h' w
      refine ⟨Quot.mk _ x,Quot.sound ((linkedRel S L h (hf x) hx).mp ?_)⟩
      exact exactRel rfl
  · intro x
    obtain ⟨v,p,q⟩ := hf x
    exact ⟨f x,v,rfl,p,q⟩

end Connecting

section Resolution

variable {W : GMod z2Group intAb}

private abbrev FreeHom (W : GMod z2Group intAb) := GHom (z2FreeRes.mod 0) W

private def ev (f : FreeHom W) : Int := f.toFun (1,0)

private theorem determined (f g : FreeHom W) (h : ev f = ev g) :
    ∀ x, f.toFun x = g.toFun x := by
  have axis : ∀ i : Int, f.toFun (i,0) = g.toFun (i,0) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact (mz f).trans (mz g).symm
    | succ i ih =>
      exact (f.map_add (i,0) (1,0)).trans
        ((congrArg₂ intAb.add ih h).trans (g.map_add (i,0) (1,0)).symm)
    | pred i ih =>
      have hn : f.toFun (-1,0) = g.toFun (-1,0) :=
        (mn f (1,0)).trans ((congrArg intAb.neg h).trans (mn g (1,0)).symm)
      exact (f.map_add (-↑i,0) (-1,0)).trans
        ((congrArg₂ intAb.add ih hn).trans (g.map_add (-↑i,0) (-1,0)).symm)
  rintro ⟨i,j⟩
  have other : f.toFun (0,j) = g.toFun (0,j) :=
    (f.map_act true (j,0)).trans
      ((congrArg (W.act true) (axis j)).trans (g.map_act true (j,0)).symm)
  have p : (z2FreeRes.ab 0).add (i,0) (0,j) = (i,j) :=
    Prod.ext (Int.add_zero i) (Int.zero_add j)
  rw [← p]
  exact (f.map_add (i,0) (0,j)).trans
    ((congrArg₂ intAb.add (axis i) other).trans (g.map_add (i,0) (0,j)).symm)

private theorem singleton (n : Nat)
    (hd : ∀ f : FreeHom W, f.toFun ((z2FreeRes.d n).toFun (1,0)) = 2 * ev f) :
    ∀ x y : TwistedCohom z2FreeRes W n, x = y := by
  have hz : ∀ f : Z z2FreeRes W n, ev f.val = 0 := by
    intro f
    have hc : f.val.toFun ((z2FreeRes.d n).toFun (1,0)) = (0 : Int) := f.property (1,0)
    have p : 2 * ev f.val = 0 := (hd f.val).symm.trans hc
    omega
  intro x y
  induction x using Quot.ind with
  | _ f =>
    induction y using Quot.ind with
    | _ g =>
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      have eq := funext (determined f.val g.val ((hz f).trans (hz g).symm))
      exact GHom.mk.injEq .. |>.mpr eq

private theorem twoClasses (k : Nat)
    (hd : ∀ f : FreeHom W, f.toFun ((z2FreeRes.d k).toFun (1,0)) = 2 * ev f)
    (c : Int → Z z2FreeRes W (k+1)) (hc : ∀ i, ev (c i).val = i) :
    ∃ x y : TwistedCohom z2FreeRes W (k+1), x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  let r := cohomRel z2FreeRes W (k+1)
  have same (f : Z z2FreeRes W (k+1)) (i : Int) (hi : ev f.val % 2 = i) :
      Quot.mk r f = Quot.mk r (c i) := by
    let j := ev f.val / 2
    apply Quot.sound
    refine ⟨(c j).val,?_⟩
    apply determined (diff f.val (c i).val) (comp (c j).val (z2FreeRes.d k))
    change ev f.val + -ev (c i).val = (c j).val.toFun ((z2FreeRes.d k).toFun (1,0))
    refine Eq.trans ?_ (hd (c j).val).symm
    rw [hc, hc]
    unfold j
    omega
  refine ⟨Quot.mk r (c 0),Quot.mk r (c 1),?_,?_⟩
  · intro p
    obtain ⟨g,hg⟩ := exactRel p
    have q := (hg (1,0)).trans (hd g)
    change ev (c 0).val + -ev (c 1).val = 2 * ev g at q
    rw [hc, hc] at q
    omega
  · intro z
    induction z using Quot.ind with
    | _ f =>
      have p : ev f.val % 2 = 0 ∨ ev f.val % 2 = 1 := by omega
      exact p.imp (same f 0) (same f 1)

private theorem minusEval (f : FreeHom z2SignMod) :
    f.toFun (1,-1) = 2 * ev f := by
  have ht : f.toFun (0,1) = -ev f := f.map_act true (1,0)
  have hn : f.toFun (0,-1) = -f.toFun (0,1) := mn f (0,1)
  have hp : (z2FreeRes.ab 0).add (1,0) (0,-1) = (1,-1) :=
    Prod.ext (Int.add_zero 1) (Int.zero_add (-1))
  have ha : f.toFun (1,-1) = ev f + f.toFun (0,-1) :=
    (congrArg f.toFun hp.symm).trans (f.map_add (1,0) (0,-1))
  omega

private theorem plusEval (f : FreeHom z2TrivMod) :
    f.toFun (1,1) = 2 * ev f := by
  have ht : f.toFun (0,1) = ev f := f.map_act true (1,0)
  have ha : f.toFun (1,1) = ev f + f.toFun (0,1) := f.map_add (1,0) (0,1)
  omega

private def sign (i : Int) : Z z2FreeRes z2SignMod 1 := by
  refine ⟨⟨fun p => (p.1 - p.2) * i,?_,?_⟩,?_⟩
  · intro p q
    change (p.1 + q.1 - (p.2 + q.2)) * i = (p.1 - p.2) * i + (q.1 - q.2) * i
    rw [← Int.add_mul]
    exact congrArg (· * i) (by omega)
  · intro s p
    cases s
    · rfl
    · change (p.2 - p.1) * i = -((p.1 - p.2) * i)
      rw [← Int.neg_mul]
      exact congrArg (· * i) (by omega)
  · intro p
    change (p.1 + p.2 - (p.1 + p.2)) * i = 0
    rw [Int.sub_self, Int.zero_mul]

private def trivial (i : Int) : Z z2FreeRes z2TrivMod 2 := by
  refine ⟨⟨fun p => (p.1 + p.2) * i,?_,?_⟩,?_⟩
  · intro p q
    change (p.1 + q.1 + (p.2 + q.2)) * i = (p.1 + p.2) * i + (q.1 + q.2) * i
    rw [← Int.add_mul]
    exact congrArg (· * i) (by omega)
  · intro s p
    cases s
    · rfl
    · change (p.2 + p.1) * i = (p.1 + p.2) * i
      rw [Int.add_comm]
  · intro p
    change (p.1 - p.2 + (p.2 - p.1)) * i = 0
    rw [show p.1 - p.2 + (p.2 - p.1) = 0 by omega, Int.zero_mul]

end Resolution

end TwistedProof

open TwistedProof

theorem OMA.solution : type_of% @OMA.S_mo_489994.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro G D A a C M n
    exact represent C M n
  · intro G D A a M
    exact sections M
  · intro G D A E B a e b M P N S C n
    exact connecting S C n
  · exact twoClasses 0 (W := z2SignMod) minusEval sign (fun i => Int.one_mul i)
  · exact singleton 1 (W := z2TrivMod) plusEval
  · exact singleton 2 (W := z2SignMod) minusEval
  · exact twoClasses 1 (W := z2TrivMod) plusEval trivial (fun i => Int.one_mul i)
