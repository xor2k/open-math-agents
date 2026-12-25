import OMAStatements.S_mo_41508
import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

open OMA.S_mo_41508

namespace OMA.P_mo_41508

theorem mapExt {X Y : TopSp} {f g : ContMap X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; exact funext h

def pairTop {T X Y : TopSp} (a : ContMap T X) (b : ContMap T Y) : ContMap T (prodTop X Y) where
  fn x := (a.fn x, b.fn x)
  continuous U hU := by
    let S (V : T.Carrier → Prop) := ∃ A B, X.IsOpen A ∧ Y.IsOpen B ∧
      (∀ p : X.Carrier × Y.Carrier, A p.1 → B p.2 → U p) ∧
      V = fun x => A (a.fn x) ∧ B (b.fn x)
    have e : (fun x => U (a.fn x, b.fn x)) = (fun x => ∃ V, S V ∧ V x) := by
      funext x
      apply propext
      constructor
      · intro hx
        obtain ⟨A,B,hA,hB,ha,hb,h⟩ := hU (a.fn x,b.fn x) hx
        exact ⟨_, ⟨A,B,hA,hB,h,rfl⟩, ha,hb⟩
      · rintro ⟨_, ⟨A,B,_,_,h,rfl⟩, hx⟩
        exact h _ hx.1 hx.2
    rw [e]
    apply T.isOpen_sUnion
    rintro V ⟨A,B,hA,hB,_,rfl⟩
    exact T.isOpen_inter _ _ (a.continuous _ hA) (b.continuous _ hB)

def diagTop (X : TopSp) : ContMap X (prodTop X X) := pairTop (idCont X) (idCont X)
def toPoint (X : TopSp) : ContMap X ptTop := ⟨fun _ => PUnit.unit, fun U _ => by
  classical
  by_cases h : U PUnit.unit
  · convert X.isOpen_univ using 1; exact funext fun _ => propext (iff_true_intro h)
  · convert X.isOpen_sUnion (fun _ => False) (fun _ h' => h'.elim) using 1
    funext x
    exact propext ⟨fun hx => (h hx).elim, fun ⟨_, hx, _⟩ => hx.elim⟩⟩

@[local simp] theorem pairComp (B : CartCat) {W Z X Y : B.Obj}
    (a : B.Hom Z X) (b : B.Hom Z Y) (f : B.Hom W Z) :
    B.comp (B.pair a b) f = B.pair (B.comp a f) (B.comp b f) := by
  apply B.pair_uniq <;> rw [B.comp_assoc] <;> simp [B.fst_pair, B.snd_pair]

def cartLift (B : CartCat) {X Y : B.Obj} (a : B.Hom Y X) : CartLeftComod B X Y where
  coact := B.pair a (B.id Y)
  counit_act := B.snd_pair ..
  coassoc_act := by
    simp [CartCat.diag, ← B.comp_assoc, B.fst_pair, B.snd_pair, B.id_comp, B.comp_id]

def move {I : Type} (F : I → AbGrp) {x y : I} (h : x = y) (a : (F x).Carrier) :
    (F y).Carrier := h ▸ a

theorem moveAdd {I : Type} (F : I → AbGrp) {x y : I} (h : x = y) (a b : (F x).Carrier) :
    move F h ((F x).add a b) = (F y).add (move F h a) (move F h b) := by
  cases h
  rfl

def diagFst (T : TotMonoid) (x : T.space.Carrier) : x = (T.comul.fn x).1 :=
  (congrArg (fun f => f.fn x) T.right_counit).symm

def diagSnd (T : TotMonoid) (x : T.space.Carrier) : x = (T.comul.fn x).2 :=
  (congrArg (fun f => f.fn x) T.left_counit).symm

def coactSnd {R : RingedTopSp} (T : TotLeftMod R) (y : T.space.Carrier) :
    y = (T.coact.fn y).2 := (congrArg (fun f => f.fn y) T.counit_act).symm

def ringed (T : TotMonoid) : RingedTopSp where
  space := T.space
  ring x := {
    toAbGrp := T.fiber x
    one := T.one x
    mul := fun a b => T.mul x (move T.fiber (diagFst T x) a) (move T.fiber (diagSnd T x) b)
    mul_assoc := fun a b c => T.mul_assoc x a b c (diagFst T x) (diagSnd T x)
    one_mul := fun a => T.one_mul x a (diagFst T x) (diagSnd T x)
    mul_one := fun a => T.mul_one x a (diagFst T x) (diagSnd T x)
    mul_add := fun a b c => by
      rw [moveAdd]
      apply T.mul_add
    add_mul := fun a b c => by
      rw [moveAdd]
      apply T.add_mul }


def totRing (R : RingedTopSp) : TotMonoid where
  space := R.space
  fiber x := (R.ring x).toAbGrp
  comul := diagTop R.space
  counit := toPoint R.space
  left_counit := rfl
  right_counit := rfl
  mul x := (R.ring x).mul
  one x := (R.ring x).one
  mul_assoc x a b c _ _ := (R.ring x).mul_assoc a b c
  one_mul x a _ _ := (R.ring x).one_mul a
  mul_one x a _ _ := (R.ring x).mul_one a
  mul_add x := (R.ring x).mul_add
  add_mul x := (R.ring x).add_mul

theorem ringRound (T : TotMonoid) : totRing (ringed T) = T := by
  obtain ⟨X,F,d,e,hd,he,m,u,ha,hl,hr,hab,hba⟩ := T
  have h : d = diagTop X := mapExt fun x => Prod.ext
    (congrArg (fun f => f.fn x) he) (congrArg (fun f => f.fn x) hd)
  subst d
  have h : e = toPoint X := mapExt fun _ => @Subsingleton.elim PUnit _ _ _
  subst e
  rfl

def varOf {R : RingedTopSp} (T : TotLeftMod R) : VarMod R where
  space := T.space
  baseMap := compCont (fstTop R.space T.space) T.coact
  mod y := {
    toAbGrp := T.fiber y
    smul := fun r m => T.act y r (move T.fiber (coactSnd T y) m)
    one_smul := fun m => T.one_act y m (coactSnd T y)
    mul_smul := fun r s m => T.mul_act y r s m (coactSnd T y)
    smul_add := fun r m n => by
      rw [moveAdd]
      apply T.act_add
    add_smul := fun r s m => T.add_act y r s _ }


def totMod {R : RingedTopSp} (M : VarMod R) : TotLeftMod R where
  space := M.space
  fiber y := (M.mod y).toAbGrp
  coact := pairTop M.baseMap (idCont M.space)
  counit_act := rfl
  act y := (M.mod y).smul
  one_act y m _ := (M.mod y).one_smul m
  mul_act y r s m _ := (M.mod y).mul_smul r s m
  act_add y := (M.mod y).smul_add
  add_act y := (M.mod y).add_smul

theorem varRound {R : RingedTopSp} (T : TotLeftMod R) : totMod (varOf T) = T := by
  obtain ⟨Y,F,d,hd,m,hu,ha,hab,hba⟩ := T
  generalize hb : compCont (fstTop R.space Y) d = b
  have h : d = pairTop b (idCont Y) := mapExt fun x => Prod.ext
    (congrArg (fun f => f.fn x) hb) (congrArg (fun f => f.fn x) hd)
  subst d
  rfl

def castMod {A B : AssocRing} (e : A = B) (M : LeftMod A) : LeftMod B := e ▸ M

def mid {A : AssocRing} (M : LeftMod A) : LeftModHom M M :=
  ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def mcomp {A B C : AssocRing} (e : B = A) (d : C = B)
    {M : LeftMod A} {N : LeftMod B} {P : LeftMod C}
    (g : LeftModHom N (castMod d P)) (f : LeftModHom M (castMod e N)) :
    LeftModHom M (castMod (d.trans e) P) := by
  cases e; cases d
  refine ⟨fun a => g.fn (f.fn a), ?_, ?_⟩
  · intro a b
    change g.fn (f.fn (M.add a b)) = P.add (g.fn (f.fn a)) (g.fn (f.fn b))
    exact (congrArg g.fn (f.map_add a b)).trans (g.map_add _ _)
  · intro r a
    change g.fn (f.fn (M.smul r a)) = P.smul r (g.fn (f.fn a))
    exact (congrArg g.fn (f.map_smul r a)).trans (g.map_smul _ _)

@[local simp] theorem midL {A B : AssocRing} (e : B = A) {M : LeftMod A} {N : LeftMod B}
    (f : LeftModHom M (castMod e N)) : mcomp e rfl (mid N) f = f := by cases e; cases f; rfl

@[local simp] theorem midR {A B : AssocRing} (e : B = A) {M : LeftMod A} {N : LeftMod B}
    (f : LeftModHom M (castMod e N)) : mcomp rfl e f (mid M) = f := by cases e; cases f; rfl

theorem massoc {A B C D : AssocRing} (e : B = A) (d : C = B) (c : D = C)
    {M : LeftMod A} {N : LeftMod B} {P : LeftMod C} {Q : LeftMod D}
    (h : LeftModHom P (castMod c Q)) (g : LeftModHom N (castMod d P))
    (f : LeftModHom M (castMod e N)) :
    mcomp (d.trans e) c h (mcomp e d g f) = mcomp e (c.trans d) (mcomp d c h g) f := by
  cases e; cases d; cases c; rfl

def vrEq {R : RingedTopSp} {M N : VarMod R} (f : VarModHom M N) (y : M.space.Carrier) :
    R.ring (N.baseMap.fn (f.map.fn y)) = R.ring (M.baseMap.fn y) :=
  congrArg (fun h => R.ring (h.fn y)) f.overBase

def vId {R : RingedTopSp} (M : VarMod R) : VarModHom M M :=
  ⟨idCont _, rfl, fun y => mid (M.mod y)⟩

def vComp {R : RingedTopSp} {M N P : VarMod R} (g : VarModHom N P) (f : VarModHom M N) :
    VarModHom M P :=
  ⟨compCont g.map f.map, show compCont (compCont P.baseMap g.map) f.map = M.baseMap by
    rw [g.overBase, f.overBase],
    fun y => mcomp (vrEq f y) (vrEq g (f.map.fn y)) (g.fiberHom _) (f.fiberHom y)⟩

def vCat (R : RingedTopSp) : CatOn (VarMod R) VarModHom where
  id := vId
  comp := vComp
  id_comp f := by
    unfold vComp vId
    congr 1
    funext y
    exact midL (vrEq f y) (f.fiberHom y)
  comp_id f := by
    unfold vComp vId
    congr 1
    funext y
    exact midR (vrEq f y) (f.fiberHom y)
  comp_assoc h g f := by
    unfold vComp
    congr 1
    funext y
    apply massoc

def abGroup (G : AbGrp) : AddCommGroup G.Carrier := by
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  exact { AddGroup.ofLeftAxioms G.add_assoc G.zero_add (fun a => by
    change G.add (G.neg a) a = G.zero
    rw [G.add_comm, G.add_neg]) with add_comm := G.add_comm }

theorem additiveZero {G H : AbGrp} (f : G.Carrier → H.Carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  letI := abGroup G
  letI := abGroup H
  have e : f (0 + 0) = f 0 + f 0 := hf _ _
  rw [zero_add] at e
  change f (0 : G.Carrier) = (0 : H.Carrier)
  apply add_left_cancel (a := f 0)
  rw [add_zero]
  exact e.symm

theorem additiveNeg {G H : AbGrp} (f : G.Carrier → H.Carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a : G.Carrier) :
    f (G.neg a) = H.neg (f a) := by
  letI := abGroup G
  letI := abGroup H
  have e : f (a + -a) = f a + f (-a) := hf _ _
  have hz : f (0 : G.Carrier) = (0 : H.Carrier) := additiveZero f hf
  rw [add_neg_cancel, hz] at e
  exact eq_neg_of_add_eq_zero_right e.symm

@[local simp] theorem hamZero {A : AssocRing} {M N : LeftMod A} (f : LeftModHom M N) :
    f.fn M.zero = N.zero := additiveZero f.fn f.map_add

@[local simp] theorem hamNeg {A : AssocRing} {M N : LeftMod A} (f : LeftModHom M N) (a : M.Carrier) :
    f.fn (M.neg a) = N.neg (f.fn a) := additiveNeg f.fn f.map_add a

@[local simp] theorem actZero {A : AssocRing} (M : LeftMod A) (r : A.Carrier) :
    M.smul r M.zero = M.zero := additiveZero (M.smul r) (M.smul_add r)

@[local simp] theorem actNeg {A : AssocRing} (M : LeftMod A) (r : A.Carrier) (a : M.Carrier) :
    M.smul r (M.neg a) = M.neg (M.smul r a) := additiveNeg (M.smul r) (M.smul_add r) a

theorem mext {A : AssocRing} {M N : LeftMod A} {f g : LeftModHom M N}
    (h : ∀ m, f.fn m = g.fn m) : f = g := by
  cases f; cases g; congr; exact funext h

def mzero {A : AssocRing} (M N : LeftMod A) : LeftModHom M N :=
  ⟨fun _ => N.zero, fun _ _ => (N.zero_add _).symm, fun _ _ => (actZero N _).symm⟩

def madd {A : AssocRing} {M N : LeftMod A} (f g : LeftModHom M N) : LeftModHom M N :=
  ⟨fun a => N.add (f.fn a) (g.fn a), fun a b => by
    rw [f.map_add, g.map_add]
    letI := abGroup N.toAbGrp
    exact add_add_add_comm (f.fn a) (f.fn b) (g.fn a) (g.fn b),
    fun r a => by rw [f.map_smul, g.map_smul, N.smul_add]⟩

def mneg {A : AssocRing} {M N : LeftMod A} (f : LeftModHom M N) : LeftModHom M N :=
  ⟨fun a => N.neg (f.fn a), fun a b => by
    rw [f.map_add]
    letI := abGroup N.toAbGrp
    exact neg_add (f.fn a) (f.fn b),
    fun r a => by rw [f.map_smul, actNeg]⟩

def zMod (A : AssocRing) : LeftMod A where
  toAbGrp := ⟨PUnit, PUnit.unit, fun _ _ => PUnit.unit, fun _ => PUnit.unit,
    fun _ _ _ => rfl, fun _ _ => rfl, fun a => by cases a; rfl, fun _ => rfl⟩
  smul := fun _ _ => PUnit.unit
  one_smul := fun _ => Subsingleton.elim (α := PUnit) _ _
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

theorem fext {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space} {M N : FiberModObj R a}
    {f g : FiberModHom M N} (h : ∀ y m, (f.fiberHom y).fn m = (g.fiberHom y).fn m) :
    f = g := by cases f; cases g; congr; exact funext fun y => mext (h y)

def fCat (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    CatOn (FiberModObj R a) FiberModHom where
  id M := ⟨fun y => mid (M.mod y)⟩
  comp g f := ⟨fun y => mcomp rfl rfl (g.fiberHom y) (f.fiberHom y)⟩
  id_comp := fun _ => fext fun _ _ => rfl
  comp_id := fun _ => fext fun _ _ => rfl
  comp_assoc := fun _ _ _ => fext fun _ _ => rfl

def fPre (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    PreadditiveCat (fCat R a) where
  zero M N := ⟨fun y => mzero (M.mod y) (N.mod y)⟩
  add f g := ⟨fun y => madd (f.fiberHom y) (g.fiberHom y)⟩
  neg f := ⟨fun y => mneg (f.fiberHom y)⟩
  add_assoc := fun {_ N} _ _ _ => fext fun y _ => (N.mod y).add_assoc ..
  add_comm := fun {_ N} _ _ => fext fun y _ => (N.mod y).add_comm ..
  zero_add := fun {_ N} _ => fext fun y _ => (N.mod y).zero_add ..
  add_neg := fun {_ N} _ => fext fun y _ => (N.mod y).add_neg ..
  comp_zero := fun g => fext fun y _ => hamZero (g.fiberHom y)
  zero_comp := fun _ => fext fun _ _ => rfl
  comp_add := fun g _ _ => fext fun y _ => (g.fiberHom y).map_add ..
  add_comp := fun _ _ _ => fext fun _ _ => rfl

def emptyTop : TopSp := ⟨Empty, fun _ => True, trivial,
  fun _ _ _ _ => trivial, fun _ _ => trivial⟩

def ptVar (X : TopSp) : VarMod ptIntRingedSp := ⟨X, toPoint X, fun _ => zMod intRing⟩

theorem noPtEmpty (f : VarModHom (ptVar ptTop) (ptVar emptyTop)) : False :=
  (f.map.fn PUnit.unit).elim

def ptRing (A : AssocRing) : { R : RingedTopSp // R.space = ptTop } :=
  ⟨⟨ptTop, fun _ => A⟩, rfl⟩

def atPtRing (R : { R : RingedTopSp // R.space = ptTop }) : AssocRing :=
  R.val.ring (R.property.symm ▸ PUnit.unit)

def ptBimod {A B : AssocRing} (M : ClassicalBimodule A B) :
    { N : SpaceBimodule (ptRing A).val (ptRing B).val // N.space = ptTop } :=
  ⟨⟨ptTop, toPoint ptTop, toPoint ptTop, fun _ => M⟩, rfl⟩

def atPtBimod {A B : AssocRing}
    (M : { N : SpaceBimodule (ptRing A).val (ptRing B).val // N.space = ptTop }) :
    ClassicalBimodule A B := M.val.bimod (M.property.symm ▸ PUnit.unit)

def pullLift {W Z X T : TopSp} {a : ContMap W X} {b : ContMap Z X}
    {f : ContMap T W} {g : ContMap T Z} (e : compCont a f = compCont b g) :
    ContMap T (fiberProdTop a b) where
  fn t := ⟨(f.fn t, g.fn t), congrArg (fun k => k.fn t) e⟩
  continuous U := by
    rintro ⟨V,hV,h⟩
    have hEq : (fun t => U ⟨(f.fn t,g.fn t), congrArg (fun k => k.fn t) e⟩) =
        (fun t => V ((pairTop f g).fn t)) := funext fun t => propext (h _)
    rw [hEq]
    exact (pairTop f g).continuous V hV

end OMA.P_mo_41508

open OMA.P_mo_41508

theorem OMA.solution : type_of% @OMA.S_mo_41508.main := by
  refine ⟨⟨?_, ?_, ⟨ringed, totRing, ringRound, fun ⟨_, _⟩ => rfl⟩,
    fun R => ⟨varOf, totMod, varRound, fun ⟨_, _, _⟩ => rfl⟩⟩, ?_, ?_, ?_⟩
  · exact fun B X C => ⟨B.pair_uniq _ _ _ C.right_counit C.left_counit, B.term_uniq _⟩
  · intro B X Y
    refine ⟨fun M => B.comp (B.fst X Y) M.coact, cartLift B, ?_, fun a => B.fst_pair ..⟩
    rintro ⟨m, hm, hc⟩
    dsimp [cartLift] at *
    have e := B.pair_uniq _ _ m rfl hm
    congr 1 <;> exact e.symm
  · refine ⟨?_, ⟨vCat _, ⟨ptVar ptTop, ptVar emptyTop, noPtEmpty⟩, ?_, ?_⟩⟩
    · intro R C M N h
      exact ⟨fun f => h ⟨f.map, f.overBase⟩, fun P => h ⟨(P.zero M N).map, (P.zero M N).overBase⟩⟩
    · exact fun P => noPtEmpty (P.zero _ _)
    · rintro ⟨Z, h⟩
      obtain ⟨f, _⟩ := h.2 (ptVar ptTop)
      obtain ⟨g, _⟩ := h.1 (ptVar emptyTop)
      exact noPtEmpty (vComp g f)
  · intro R Y a
    let Z : FiberModObj R a := ⟨fun y => zMod (R.ring (a.fn y))⟩
    refine ⟨fCat R a, ⟨fPre R a⟩, Z, ?_⟩
    constructor
    · intro M
      refine ⟨⟨fun y => mzero (Z.mod y) (M.mod y)⟩, fun g => fext fun y m => ?_⟩
      have h : m = (Z.mod y).zero := @Subsingleton.elim PUnit _ _ _
      rw [h]
      exact hamZero (g.fiberHom y)
    · exact fun M => ⟨⟨fun y => mzero (M.mod y) (Z.mod y)⟩,
        fun g => fext fun _ _ => @Subsingleton.elim PUnit _ _ _⟩
  · refine ⟨⟨atPtRing, ptRing, ?_, fun _ => rfl⟩, ?_, ?_, ?_⟩
    · rintro ⟨⟨X, A⟩, h⟩
      change X = ptTop at h
      subst X
      congr
    · intro A B
      refine ⟨atPtBimod, ptBimod, ?_, fun _ => rfl⟩
      rintro ⟨⟨X, f, g, M⟩, h⟩
      change X = ptTop at h
      subst X
      have hf : f = toPoint ptTop := mapExt fun _ => @Subsingleton.elim PUnit _ _ _
      have hg : g = toPoint ptTop := mapExt fun _ => @Subsingleton.elim PUnit _ _ _
      subst f; subst g
      congr
    · intro W Z X T a b f g e
      refine ⟨pullLift e, rfl, rfl, ?_⟩
      intro k hk hl
      exact mapExt fun x => Subtype.ext (Prod.ext
        (congrArg (fun f => f.fn x) hk) (congrArg (fun f => f.fn x) hl))
    · refine ⟨toPoint _, pullLift (f := idCont ptTop) (g := idCont ptTop)
        (a := idCont ptTop) (b := idCont ptTop) rfl, ?_, ?_⟩
      · exact mapExt fun _ => Subtype.ext (Prod.ext
          (@Subsingleton.elim PUnit _ _ _) (@Subsingleton.elim PUnit _ _ _))
      · exact mapExt fun _ => @Subsingleton.elim PUnit _ _ _
