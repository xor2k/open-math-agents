import OMAStatements.S_mo_41508

open OMA.S_mo_41508
namespace Sp

lemma pairComp (B : CartCat) {W X Y Z : B.Obj}
    (f : B.Hom Z X) (g : B.Hom Z Y) (h : B.Hom W Z) :
    B.comp (B.pair f g) h = B.pair (B.comp f h) (B.comp g h) :=
  B.pair_uniq _ _ _ (by rw [B.comp_assoc, B.fst_pair])
    (by rw [B.comp_assoc, B.snd_pair])

def comod (B : CartCat) (X Y : B.Obj) (f : B.Hom Y X) : CartLeftComod B X Y :=
  ⟨B.pair f (B.id Y), B.snd_pair _ _, by
    simp only [CartCat.diag, pairComp, ← B.comp_assoc, B.fst_pair, B.snd_pair,
      B.id_comp, B.comp_id]⟩

lemma ce {X Y : TopSp} {f g : ContMap X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  exact congrArg (fun k => k) (by congr 1; exact funext h)

lemma ev {X Y : TopSp} {f g : ContMap X Y} (h : f = g) (x : X.Carrier) :
    f.fn x = g.fn x := congrArg (fun k => k.fn x) h

def cp {T X Y : TopSp} (f : ContMap T X) (g : ContMap T Y) :
    ContMap T (prodTop X Y) where
  fn t := (f.fn t, g.fn t)
  continuous U hu := by
    let S := fun V => T.IsOpen V ∧ ∀ t, V t → U (f.fn t, g.fn t)
    have e : (fun t => U (f.fn t, g.fn t)) = (fun t => ∃ V, S V ∧ V t) := by
      funext t
      apply propext
      constructor
      · intro ht
        obtain ⟨A,B,ha,hb,h,k,l⟩ := hu _ ht
        exact ⟨_, ⟨T.isOpen_inter _ _ (f.continuous _ ha) (g.continuous _ hb),
          fun x hx => l (f.fn x, g.fn x) hx.1 hx.2⟩, h, k⟩
      · rintro ⟨V,h,hv⟩
        exact h.2 t hv
    rw [e]
    exact T.isOpen_sUnion S fun _ h => h.1

def term (X : TopSp) : ContMap X ptTop where
  fn _ := PUnit.unit
  continuous U _ := by
    let S := fun V : X.Carrier → Prop => V = (fun _ => True) ∧ U PUnit.unit
    have e : (fun _ : X.Carrier => U PUnit.unit) = (fun t => ∃ V, S V ∧ V t) :=
      funext fun _ => propext ⟨fun h => ⟨_, ⟨rfl,h⟩, trivial⟩, fun ⟨_,h,_⟩ => h.2⟩
    rw [e]
    exact X.isOpen_sUnion S fun V h => h.1.symm ▸ X.isOpen_univ

def mon (R : RingedTopSp) : TotMonoid :=
  ⟨R.space, fun x => (R.ring x).toAbGrp, cp (idCont _) (idCont _), term _,
   rfl, rfl, fun x => (R.ring x).mul, fun x => (R.ring x).one,
   fun x a b c _ _ => (R.ring x).mul_assoc a b c,
   fun x a _ _ => (R.ring x).one_mul a, fun x a _ _ => (R.ring x).mul_one a,
   fun x => (R.ring x).mul_add, fun x => (R.ring x).add_mul⟩

def ringed (T : TotMonoid) : RingedTopSp := by
  obtain ⟨X,F,d,e,l,r,m,u,ma,om,mo,md,dm⟩ := T
  have hd : d = cp (idCont X) (idCont X) :=
    ce fun x => Prod.ext (ev r x) (ev l x)
  subst d
  exact ⟨X, fun x => ⟨F x, u x, m x, fun a b c => ma x a b c rfl rfl,
    fun a => om x a rfl rfl, fun a => mo x a rfl rfl, md x, dm x⟩⟩

lemma mon_inv (T : TotMonoid) : mon (ringed T) = T := by
  obtain ⟨X,F,d,e,l,r,m,u,ma,om,mo,md,dm⟩ := T
  have hd : d = cp (idCont X) (idCont X) :=
    ce fun x => Prod.ext (ev r x) (ev l x)
  have he : e = term X := ce fun x => by cases e.fn x; rfl
  subst d e
  rfl

def tot {R : RingedTopSp} (M : VarMod R) : TotLeftMod R :=
  ⟨M.space, fun y => (M.mod y).toAbGrp, cp M.baseMap (idCont _), rfl,
    fun y => (M.mod y).smul, fun y m _ => (M.mod y).one_smul m,
    fun y r s m _ => (M.mod y).mul_smul r s m,
    fun y => (M.mod y).smul_add, fun y => (M.mod y).add_smul⟩

def varying {R : RingedTopSp} (T : TotLeftMod R) : VarMod R := by
  obtain ⟨Y,F,d,h,m,o,p,s,t⟩ := T
  let a := compCont (fstTop R.space Y) d
  have hd : d = cp a (idCont Y) := ce fun y => Prod.ext rfl (ev h y)
  revert h m o p s t
  rw [hd]
  intro _ m o p s t
  exact ⟨Y,a,fun y => ⟨F y,m y,fun x => o y x rfl,
    fun r u x => p y r u x rfl,s y,t y⟩⟩

lemma tot_inv {R : RingedTopSp} (T : TotLeftMod R) : tot (varying T) = T := by
  obtain ⟨Y,F,d,h,m,o,p,s,t⟩ := T
  have hd : d = cp (compCont (fstTop R.space Y) d) (idCont Y) :=
    ce fun y => Prod.ext rfl (ev h y)
  revert h m o p s t
  rw [hd]
  intros
  rfl

section
variable {A : AssocRing} {M N P : LeftMod A}

def lid (M : LeftMod A) : LeftModHom M M :=
  ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def lc (g : LeftModHom N P) (f : LeftModHom M N) : LeftModHom M P :=
  ⟨fun x => g.fn (f.fn x), fun x y => by rw [f.map_add, g.map_add],
    fun r x => by rw [f.map_smul, g.map_smul]⟩

def trivialMod (A : AssocRing) : LeftMod A :=
  ⟨⟨Unit, (), fun _ _ => (), fun _ => (), by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl⟩, fun _ _ => (), by intros; rfl,
    by intros; rfl, by intros; rfl, by intros; rfl⟩

def vc : CatOn (VarMod ptIntRingedSp) VarModHom where
  id X := ⟨idCont _, rfl, fun y => lid (X.mod y)⟩
  comp g f := ⟨compCont g.map f.map, ce fun x => by
    apply @Subsingleton.elim PUnit _,
    fun y => lc (g.fiberHom (f.map.fn y)) (f.fiberHom y)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def sample (X : TopSp) : VarMod ptIntRingedSp :=
  ⟨X,term X,fun _ => trivialMod intRing⟩

def emptyTop : TopSp :=
  ⟨Empty, fun _ => True, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

lemma missing (f : VarModHom (sample ptTop) (sample emptyTop)) : False :=
  Empty.elim (f.map.fn PUnit.unit)

lemma cancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c := by
  have e := congrArg (G.add (G.neg a)) h
  rwa [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a), G.add_neg,
    G.zero_add, G.zero_add] at e

lemma shuffle (G : AbGrp) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, G.add_assoc]

lemma negSum (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply cancel G (a := G.add a b)
  rw [G.add_neg, shuffle, G.add_neg, G.add_neg, G.zero_add]

lemma mapZero (G H : AbGrp) (f : G.Carrier → H.Carrier)
    (h : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  apply cancel H (a := f G.zero)
  rw [← h, G.zero_add, H.add_comm _ H.zero, H.zero_add]

lemma smZero (M : LeftMod A) (r : A.Carrier) : M.smul r M.zero = M.zero :=
  mapZero M.toAbGrp M.toAbGrp _ (M.smul_add r)

def lz (M N : LeftMod A) : LeftModHom M N :=
  ⟨fun _ => N.zero, fun _ _ => (N.zero_add _).symm, fun r _ => (smZero N r).symm⟩

def la (f g : LeftModHom M N) : LeftModHom M N :=
  ⟨fun x => N.add (f.fn x) (g.fn x), fun x y => by
    rw [f.map_add,g.map_add,shuffle], fun r x => by rw [f.map_smul,g.map_smul,N.smul_add]⟩

def ln (f : LeftModHom M N) : LeftModHom M N :=
  ⟨fun x => N.neg (f.fn x), fun x y => by rw [f.map_add,negSum], fun r x => by
    rw [f.map_smul]
    apply cancel N.toAbGrp (a := N.smul r (f.fn x))
    rw [N.add_neg, ← N.smul_add, N.add_neg, smZero]⟩

lemma lext {f g : LeftModHom M N} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h
end

section
variable {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space}

lemma fe {M N : FiberModObj R a} {f g : FiberModHom M N}
    (h : ∀ y x, (f.fiberHom y).fn x = (g.fiberHom y).fn x) : f = g :=
  congrArg FiberModHom.mk (funext fun y => lext (h y))

def fc (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    CatOn (FiberModObj R a) FiberModHom where
  id M := ⟨fun y => lid (M.mod y)⟩
  comp g f := ⟨fun y => lc (g.fiberHom y) (f.fiberHom y)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def pre (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    PreadditiveCat (fc R a) where
  zero M N := ⟨fun y => lz (M.mod y) (N.mod y)⟩
  add f g := ⟨fun y => la (f.fiberHom y) (g.fiberHom y)⟩
  neg f := ⟨fun y => ln (f.fiberHom y)⟩
  add_assoc := fun {_ N} _ _ _ => fe fun y _ => (N.mod y).add_assoc _ _ _
  add_comm := fun {_ N} _ _ => fe fun y _ => (N.mod y).add_comm _ _
  zero_add := fun {_ N} _ => fe fun y _ => (N.mod y).zero_add _
  add_neg := fun {_ N} _ => fe fun y _ => (N.mod y).add_neg _
  comp_zero := fun {_ M N} g => fe fun y _ =>
    mapZero (M.mod y).toAbGrp (N.mod y).toAbGrp _ (g.fiberHom y).map_add
  zero_comp _ := rfl
  comp_add g _ _ := fe fun y _ => (g.fiberHom y).map_add _ _
  add_comp _ _ _ := rfl

lemma hasZero (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) :
    ∃ Z, IsZeroObj (fc R a) Z := by
  let Z : FiberModObj R a := ⟨fun _ => trivialMod _⟩
  refine ⟨Z, fun M => ⟨(pre R a).zero Z M, fun g => fe fun y x => ?_⟩,
    fun M => ⟨(pre R a).zero M Z, fun g => fe fun y x => ?_⟩⟩
  · exact mapZero (Z.mod y).toAbGrp (M.mod y).toAbGrp _ (g.fiberHom y).map_add
  · rfl
end

def point (A : AssocRing) : RingedTopSp := ⟨ptTop, fun _ => A⟩

def atPoint (R : { R : RingedTopSp // R.space = ptTop }) : AssocRing := by
  obtain ⟨⟨X,F⟩,h⟩ := R
  change X = ptTop at h
  subst X
  exact F PUnit.unit

def bim {A B : AssocRing} (M : ClassicalBimodule A B) :
    { M : SpaceBimodule (point A) (point B) // M.space = ptTop } :=
  ⟨⟨ptTop,idCont _,idCont _,fun _ => M⟩,rfl⟩

def atBim {A B : AssocRing}
    (M : { M : SpaceBimodule (point A) (point B) // M.space = ptTop }) :
    ClassicalBimodule A B := by
  obtain ⟨⟨X,f,g,F⟩,h⟩ := M
  change X = ptTop at h
  subst X
  exact F PUnit.unit

def liftMap {W Z X T : TopSp} (a : ContMap W X) (p : ContMap Z X)
    (f : ContMap T W) (g : ContMap T Z) (e : compCont a f = compCont p g) :
    ContMap T (fiberProdTop a p) where
  fn t := ⟨(f.fn t,g.fn t),ev e t⟩
  continuous U hu := by
    obtain ⟨V,hV,k⟩ := hu
    have eq : (fun t => U ⟨(f.fn t,g.fn t),ev e t⟩) = (fun t => V ((cp f g).fn t)) := by
      funext t
      exact propext (k _)
    rw [eq]
    exact (cp f g).continuous V hV

end Sp
open Sp

theorem OMA.solution : type_of% @OMA.S_mo_41508.main := by
  refine ⟨⟨?_,?_,⟨ringed,mon,mon_inv,fun _ => rfl⟩,
    fun R => ⟨varying,tot,tot_inv,fun _ => rfl⟩⟩,⟨?_,?_⟩,
    fun R Y a => ⟨fc R a,⟨pre R a⟩,hasZero R a⟩,?_,?_,?_,?_⟩
  · intro B X C
    exact ⟨B.pair_uniq _ _ _ C.right_counit C.left_counit,B.term_uniq _⟩
  · intro B X Y
    refine ⟨fun M => B.comp (B.fst X Y) M.coact,comod B X Y,?_,fun a => B.fst_pair _ _⟩
    intro M
    have e := B.pair_uniq _ _ M.coact rfl M.counit_act
    cases M
    unfold comod
    congr 1
    exact e.symm
  · intro R C M N h
    exact ⟨fun f => h ⟨f.map,f.overBase⟩,fun P =>
      h ⟨(P.zero M N).map,(P.zero M N).overBase⟩⟩
  · refine ⟨vc,⟨_,_,missing⟩,fun P => missing (P.zero _ _),?_⟩
    rintro ⟨Z,i,t⟩
    exact missing (vc.comp (i (sample emptyTop)).choose (t (sample ptTop)).choose)
  · refine ⟨atPoint,fun A => ⟨point A,rfl⟩,?_,fun _ => rfl⟩
    rintro ⟨⟨X,F⟩,h⟩
    change X = ptTop at h
    subst X
    apply Subtype.ext
    change RingedTopSp.mk ptTop (fun _ => F PUnit.unit) = RingedTopSp.mk ptTop F
    exact congrArg (RingedTopSp.mk ptTop) (funext fun x => by cases x; rfl)
  · intro A B
    refine ⟨@atBim A B,@bim A B,?_,fun _ => rfl⟩
    rintro ⟨⟨X,f,g,F⟩,h⟩
    change X = ptTop at h
    subst X
    have hf : f = idCont ptTop := ce fun _ => @Subsingleton.elim PUnit _ _ _
    have hg : g = idCont ptTop := ce fun _ => @Subsingleton.elim PUnit _ _ _
    subst f g
    apply Subtype.ext
    exact congrArg (fun H : ptTop.Carrier → ClassicalBimodule A B =>
      SpaceBimodule.mk (R := point A) (S := point B) ptTop (idCont _) (idCont _) H)
      (show (fun _ => F PUnit.unit) = F from funext fun x => by cases x; rfl)
  · intro W Z X T a p f g e
    exact ⟨liftMap a p f g e,rfl,rfl,fun _ u v =>
      ce fun t => Subtype.ext (Prod.ext (ev u t) (ev v t))⟩
  · let i := idCont ptTop
    refine ⟨fiberProdFst i i,liftMap i i i i rfl,ce fun x => ?_,rfl⟩
    exact Subtype.ext (Prod.ext rfl x.property)
