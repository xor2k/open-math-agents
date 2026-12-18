import OMAStatements.S_mo_429229

open OMA.S_mo_429229
namespace Aux429
variable {A B C : StableCat} {F : ExactFunctor A B} {G : ExactFunctor B A}
open ExactFunctor

def rev {X Y : A.Ob} (e : CatIso A X Y) : CatIso A Y X :=
  ⟨e.inv,e.hom,e.hom_inv,e.inv_hom⟩

lemma cancel {X Y Z : A.Ob} (e : CatIso A Y Z) {f g : A.Hom X Y}
    (h : A.comp e.hom f = A.comp e.hom g) : f = g := by
  have t := congrArg (A.comp e.inv) h
  simpa only [A.comp_assoc,e.inv_hom,A.id_comp] using t

lemma flip {H : ExactFunctor A B} (h : FunctorEquiv F H) : FunctorEquiv H F := by
  obtain ⟨e⟩ := h
  refine ⟨fun X => rev (e.app X), ?_⟩
  intro X Y f
  apply cancel (e.app Y)
  dsimp only [rev]
  erw [B.comp_assoc, (e.app Y).hom_inv, B.id_comp, B.comp_assoc,
      e.naturality, ← B.comp_assoc, (e.app X).hom_inv, B.comp_id]

lemma chain {H K : ExactFunctor A B} (h : FunctorEquiv F H) (k : FunctorEquiv H K) :
    FunctorEquiv F K := by
  obtain ⟨e⟩ := h
  obtain ⟨d⟩ := k
  refine ⟨fun X => ⟨B.comp (d.app X).hom (e.app X).hom,
    B.comp (e.app X).inv (d.app X).inv, ?_, ?_⟩, ?_⟩
  · erw [B.comp_assoc, ← B.comp_assoc (e.app X).inv, (d.app X).inv_hom,
        B.comp_id, (e.app X).inv_hom]
  · erw [B.comp_assoc, ← B.comp_assoc (d.app X).hom, (e.app X).hom_inv,
        B.comp_id, (d.app X).hom_inv]
  · intro X Y f
    dsimp only
    erw [← B.comp_assoc,e.naturality,B.comp_assoc,d.naturality,← B.comp_assoc]

lemma ffId {H : ExactFunctor A A} (e : NatIso H (ExactFunctor.id A)) :
    IsFullyFaithful H := by
  intro X Y
  have n (f : A.Hom X Y) : A.comp (e.app Y).hom (H.map f) =
      A.comp f (e.app X).hom := e.naturality f
  constructor
  · intro f g h
    have t := congrArg (fun u => A.comp u (e.app X).inv) ((n f).symm.trans
      ((congrArg (A.comp (e.app Y).hom) h).trans (n g)))
    erw [← A.comp_assoc,← A.comp_assoc,(e.app X).hom_inv,A.comp_id,A.comp_id] at t
    exact t
  · intro g
    refine ⟨A.comp (A.comp (e.app Y).hom g) (e.app X).inv, cancel (e.app Y) ?_⟩
    erw [n,← A.comp_assoc,(e.app X).inv_hom,A.comp_id]
    rfl

lemma equivAdj (e : NatIso (comp G F) (ExactFunctor.id A))
    (d : NatIso (comp F G) (ExactFunctor.id B)) : IsFullyFaithful F ∧ Nonempty (Adjunction F G) := by
  have inj := fun X Y => (ffId e X Y).1
  have gi {X Y : B.Ob} (f g : B.Hom X Y) (h : G.map f = G.map g) :=
    (ffId d X Y).1 f g (congrArg F.map h)
  have ff : IsFullyFaithful F := by
    intro X Y
    refine ⟨fun f g h => inj X Y f g (congrArg G.map h), ?_⟩
    intro g
    obtain ⟨f,h⟩ := (ffId e X Y).2 (G.map g)
    exact ⟨f,gi _ _ h⟩
  let u := fun X => ((ff X _).2 (d.app (F.obj X)).inv).choose
  have hu (X) : F.map (u X) = (d.app (F.obj X)).inv :=
    ((ff X _).2 (d.app (F.obj X)).inv).choose_spec
  have n {X Y} (f : B.Hom X Y) : B.comp (d.app Y).hom (F.map (G.map f)) =
      B.comp f (d.app X).hom := d.naturality f
  have l (X) : B.comp (d.app (F.obj X)).hom (F.map (u X)) = B.id _ := by
    erw [hu,CatIso.hom_inv]
  refine ⟨ff, ⟨u,fun Y => (d.app Y).hom,?_,fun g => (n g).symm,l,?_⟩⟩
  · intro X Y f
    apply (ff _ _).1
    apply cancel (d.app (F.obj Y))
    erw [F.map_comp,F.map_comp,B.comp_assoc,n,← B.comp_assoc,l,B.comp_id,
      B.comp_assoc,l,B.id_comp]
  · intro Y
    apply (ff _ _).1
    apply cancel (d.app Y)
    erw [F.map_comp,F.map_id,B.comp_assoc,n,← B.comp_assoc,l,B.comp_id]

lemma ffComp {H : ExactFunctor B C} (a : IsFullyFaithful F) (b : IsFullyFaithful H) :
    IsFullyFaithful (comp H F) := by
  intro X Y
  refine ⟨fun f g h => (a X Y).1 _ _ ((b _ _).1 _ _ h), ?_⟩
  intro g
  obtain ⟨u,rfl⟩ := (b (F.obj X) (F.obj Y)).2 g
  obtain ⟨v,rfl⟩ := (a X Y).2 u
  exact ⟨v,rfl⟩

def adjComp {H : ExactFunctor B C} {K : ExactFunctor C B}
    (a : Adjunction F G) (b : Adjunction H K) : Adjunction (comp H F) (comp G K) where
  unit X := A.comp (G.map (b.unit (F.obj X))) (a.unit X)
  counit Y := C.comp (b.counit Y) (H.map (a.counit (K.obj Y)))
  unit_nat f := by
    dsimp only [comp]
    erw [A.comp_assoc,← G.map_comp,b.unit_nat,G.map_comp,← A.comp_assoc,a.unit_nat,A.comp_assoc]
  counit_nat g := by
    dsimp only [comp]
    erw [C.comp_assoc,b.counit_nat,← C.comp_assoc,← H.map_comp,a.counit_nat,H.map_comp,C.comp_assoc]
  triangle_left X := by
    dsimp only [comp]
    erw [F.map_comp,← C.comp_assoc,← H.map_comp, B.comp_assoc,← a.counit_nat,← B.comp_assoc,a.triangle_left,
      B.comp_id,b.triangle_left]
  triangle_right Y := by
    dsimp only [comp]
    erw [K.map_comp,A.comp_assoc,← G.map_comp,← B.comp_assoc,b.unit_nat,
      B.comp_assoc,b.triangle_right,B.id_comp,a.triangle_right]

def Z {D : StableCat} (X : D.Ob) := D.id X = D.zeroMor X X

lemma ziso {X : A.Ob} (h : Z (D := A) X) : Nonempty (CatIso A X A.zero) :=
  ⟨A.toZero X,A.fromZero X,h.symm,
    (A.toZero_unique _).trans (A.toZero_unique _).symm⟩

lemma iz {X : A.Ob} (e : CatIso A X A.zero) : Z (D := A) X := by
  unfold Z StableCat.zeroMor
  rw [← e.inv_hom,A.fromZero_unique e.inv,A.toZero_unique e.hom]

lemma zfun (h : ∀ X, Z (D := B) (F.obj X)) : FunctorEquiv F (zeroFunctor A B) :=
  ⟨fun X => Classical.choice (ziso (h X)), fun _ =>
    (B.toZero_unique _).trans (B.toZero_unique _).symm⟩

lemma left {X Y W : A.Ob} {f : A.Hom X Y} {g : A.Hom Y W}
    (h : A.ExactSeq f g) (e : CatIso A X A.zero) :
    ∃ v, A.comp v g = A.id Y ∧ A.comp g v = A.id W := by
  apply A.exact_zero_left
  exact A.exact_iso e.hom e.inv (A.id Y) (A.id Y) (A.id W) (A.id W)
    e.inv_hom e.hom_inv (A.id_comp _) (A.id_comp _) (A.id_comp _) (A.id_comp _)
    (by rw [A.id_comp,← A.comp_id f,← e.inv_hom,A.comp_assoc,A.fromZero_unique (A.comp f _)])
    (by rw [A.id_comp,A.comp_id]) h

lemma right {X Y W : A.Ob} {f : A.Hom X Y} {g : A.Hom Y W}
    (h : A.ExactSeq f g) (e : CatIso A W A.zero) :
    ∃ v, A.comp v f = A.id X ∧ A.comp f v = A.id Y := by
  apply A.exact_zero_right
  exact A.exact_iso (A.id X) (A.id X) (A.id Y) (A.id Y) e.hom e.inv
    (A.id_comp _) (A.id_comp _) (A.id_comp _) (A.id_comp _) e.inv_hom e.hom_inv
    (by rw [A.id_comp,A.comp_id]) (by rw [A.comp_id,A.toZero_unique (A.comp _ _)]) h

lemma uniqueFac {P : ExactFunctor B C} {S : ExactFunctor C B}
    (s : FunctorEquiv (comp P S) (ExactFunctor.id C))
    {E : StableCat} {H : ExactFunctor B E} (U V : ExactFunctor C E)
    (u : FunctorEquiv (comp U P) H) (v : FunctorEquiv (comp V P) H) :
    FunctorEquiv U V := by
  obtain ⟨e⟩ := s
  have t (T : ExactFunctor C E) : FunctorEquiv (comp (comp T P) S) T := by
    refine ⟨fun X => ⟨T.map (e.app X).hom,T.map (e.app X).inv,?_,?_⟩,?_⟩
    · erw [← T.map_comp,CatIso.inv_hom,T.map_id]
      rfl
    · erw [← T.map_comp,CatIso.hom_inv,T.map_id]
    · intro X Y f
      exact (T.map_comp _ _).symm.trans
        ((congrArg T.map (e.naturality f)).trans (T.map_comp _ _))
  obtain ⟨d⟩ := chain u (flip v)
  exact chain (flip (t U)) (chain (H := comp (comp V P) S) ⟨fun X => d.app (S.obj X),
    fun f => d.naturality (S.map f)⟩ (t V))

lemma cof {i : ExactFunctor A B} {j : ExactFunctor C B}
    {r : ExactFunctor B A} {p : ExactFunctor B C}
    (a : Adjunction i r) (b : Adjunction p j)
    (fi : IsFullyFaithful i) (fj : IsFullyFaithful j)
    (o : ∀ x y (f : B.Hom (i.obj x) (j.obj y)), f = B.zeroMor _ _)
    (h : ∀ x, B.ExactSeq (a.counit x) (b.unit x)) :
    IsCofiberOf i p ∧ IsCofiberOf j r := by
  have mz {D : StableCat} (T : ExactFunctor B D) {X Y} (f : B.Hom X Y)
      (k : f = B.zeroMor X Y) : T.map f = D.zeroMor _ _ := by
    rw [k]
    unfold StableCat.zeroMor
    rw [T.map_comp,← D.comp_id (T.map (B.fromZero Y)),← T.presZero.inv_hom,D.comp_assoc,
      D.fromZero_unique (D.comp (T.map _) _),← D.comp_assoc,D.toZero_unique (D.comp _ _)]
  have zi (x) : Z (D := C) (p.obj (i.obj x)) := by
    unfold Z StableCat.zeroMor
    rw [← b.triangle_left,mz p _ (o _ _ (b.unit (i.obj x)))]
    unfold StableCat.zeroMor
    rw [C.comp_assoc,C.fromZero_unique (C.comp _ _)]
  have zr (x) : Z (D := A) (r.obj (j.obj x)) := by
    unfold Z StableCat.zeroMor
    rw [← a.triangle_right,mz r _ (o _ _ (a.counit (j.obj x)))]
    unfold StableCat.zeroMor
    rw [← A.comp_assoc,A.toZero_unique (A.comp _ _)]
  have si : FunctorEquiv (comp r i) (ExactFunctor.id A) := by
    apply flip
    have t (x) : ∃ v, A.comp v (a.unit x) = A.id x ∧ A.comp (a.unit x) v = A.id _ := by
      obtain ⟨v,hv⟩ := (fi _ _).2 (a.counit (i.obj x))
      refine ⟨v,(fi _ _).1 _ _ ?_,?_⟩
      · rw [i.map_comp,hv,a.triangle_left,i.map_id]
      · rw [← a.unit_nat,hv,a.triangle_right]
    exact ⟨fun x => ⟨_,(t x).choose,(t x).choose_spec.1,(t x).choose_spec.2⟩,
      fun f => (a.unit_nat f).symm⟩
  have sj : FunctorEquiv (comp p j) (ExactFunctor.id C) := by
    have t (x) : ∃ v, C.comp v (b.counit x) = C.id _ ∧ C.comp (b.counit x) v = C.id x := by
      obtain ⟨v,hv⟩ := (fj _ _).2 (b.unit (j.obj x))
      refine ⟨v,?_,(fj _ _).1 _ _ ?_⟩
      · rw [b.counit_nat,hv,b.triangle_left]
      · rw [j.map_comp,hv,b.triangle_right,j.map_id]
    exact ⟨fun x => ⟨_,(t x).choose,(t x).choose_spec.1,(t x).choose_spec.2⟩,
      fun f => (b.counit_nat f).symm⟩
  constructor
  · refine ⟨zfun zi, ?_⟩
    rintro E T ⟨e⟩
    have t (x) := left (T.map_exact (h x)) (e.app (r.obj x))
    refine ⟨⟨comp T j,flip ⟨fun x => ⟨_,(t x).choose,(t x).choose_spec.1,
      (t x).choose_spec.2⟩,?_⟩⟩,uniqueFac sj⟩
    intro X Y f
    exact (T.map_comp _ _).symm.trans
      ((congrArg T.map (b.unit_nat f).symm).trans (T.map_comp _ _))
  · refine ⟨zfun zr, ?_⟩
    rintro E T ⟨e⟩
    have t (x) := right (T.map_exact (h x)) (e.app (p.obj x))
    refine ⟨⟨comp T i,⟨fun x => ⟨_,(t x).choose,(t x).choose_spec.1,
      (t x).choose_spec.2⟩,?_⟩⟩,uniqueFac si⟩
    intro X Y f
    exact (T.map_comp _ _).symm.trans
      ((congrArg T.map (a.counit_nat f).symm).trans (T.map_comp _ _))

lemma toZ {X} (f g : A.Hom X A.zero) : f = g :=
  (A.toZero_unique f).trans (A.toZero_unique g).symm

lemma fromZ {X} (f g : A.Hom A.zero X) : f = g :=
  (A.fromZero_unique f).trans (A.fromZero_unique g).symm

def ident (D : StableCat) (x : D.Ob) : CatIso D x x :=
  ⟨D.id x,D.id x,D.id_comp _,D.id_comp _⟩

def fstP (A B : StableCat) : ExactFunctor (ProdCat A B) A where
  obj x := x.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl
  presZero := ident A _
  presShift _ := ident A _
  presShift_nat _ := (A.id_comp _).trans (A.comp_id _).symm
  presUnshift _ := ident A _
  presUnshift_nat _ := (A.id_comp _).trans (A.comp_id _).symm
  presSU _ := by dsimp only [ProdCat,ident]; rw [A.shiftMap_id,A.id_comp,A.comp_id]
  presUS _ := by dsimp only [ProdCat,ident]; rw [A.unshiftMap_id,A.id_comp,A.comp_id]
  map_exact h := h.1

def sndP (A B : StableCat) : ExactFunctor (ProdCat A B) B where
  obj x := x.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl
  presZero := ident B _
  presShift _ := ident B _
  presShift_nat _ := (B.id_comp _).trans (B.comp_id _).symm
  presUnshift _ := ident B _
  presUnshift_nat _ := (B.id_comp _).trans (B.comp_id _).symm
  presSU _ := by dsimp only [ProdCat,ident]; rw [B.shiftMap_id,B.id_comp,B.comp_id]
  presUS _ := by dsimp only [ProdCat,ident]; rw [B.unshiftMap_id,B.id_comp,B.comp_id]
  map_exact h := h.2

def src (A : StableCat) : ExactFunctor (ArrowCat A) A where
  obj x := x.src
  map f := f.hsrc
  map_id _ := rfl
  map_comp _ _ := rfl
  presZero := ident A _
  presShift _ := ident A _
  presShift_nat _ := (A.id_comp _).trans (A.comp_id _).symm
  presUnshift _ := ident A _
  presUnshift_nat _ := (A.id_comp _).trans (A.comp_id _).symm
  presSU _ := by dsimp only [ArrowCat,ident]; rw [A.shiftMap_id,A.id_comp,A.comp_id]
  presUS _ := by dsimp only [ArrowCat,ident]; rw [A.unshiftMap_id,A.id_comp,A.comp_id]
  map_exact h := h.1

def tgt (A : StableCat) : ExactFunctor (ArrowCat A) A where
  obj x := x.tgt
  map f := f.htgt
  map_id _ := rfl
  map_comp _ _ := rfl
  presZero := ident A _
  presShift _ := ident A _
  presShift_nat _ := (A.id_comp _).trans (A.comp_id _).symm
  presUnshift _ := ident A _
  presUnshift_nat _ := (A.id_comp _).trans (A.comp_id _).symm
  presSU _ := by dsimp only [ArrowCat,ident]; rw [A.shiftMap_id,A.id_comp,A.comp_id]
  presUS _ := by dsimp only [ArrowCat,ident]; rw [A.unshiftMap_id,A.id_comp,A.comp_id]
  map_exact h := h.2

lemma products (A B : StableCat) : IsSubtractionSeq (prodInl A B) (prodInr A B) := by
  let a : Adjunction (prodInl A B) (fstP A B) :=
    { unit := A.id
      counit := fun x => (A.id x.1,B.fromZero x.2)
      unit_nat := fun f => (A.comp_id f).trans (A.id_comp f).symm
      counit_nat := fun f => Prod.ext ((A.comp_id f.1).trans (A.id_comp f.1).symm) (fromZ _ _)
      triangle_left := fun _ => Prod.ext (A.id_comp _) (toZ _ _)
      triangle_right := fun _ => A.id_comp _ }
  let b : Adjunction (sndP A B) (prodInr A B) :=
    { unit := fun x => (A.toZero x.1,B.id x.2)
      counit := B.id
      unit_nat := fun f => Prod.ext (toZ _ _) ((B.comp_id f.2).trans (B.id_comp f.2).symm)
      counit_nat := fun f => (B.comp_id f).trans (B.id_comp f).symm
      triangle_left := fun _ => B.id_comp _
      triangle_right := fun _ => Prod.ext (toZ _ _) (B.id_comp _) }
  refine ⟨fun _ _ => ⟨fun _ _ h => congrArg Prod.fst h,
    fun g => ⟨g.1,Prod.ext rfl (toZ _ _)⟩⟩,
    fun _ _ => ⟨fun _ _ h => congrArg Prod.snd h,
    fun g => ⟨g.2,Prod.ext (toZ _ _) rfl⟩⟩,_,_,a,b,
    fun _ _ _ => Prod.ext (toZ _ _) (fromZ _ _),?_⟩
  exact fun x => ⟨A.exact_id_zero x.1,B.exact_zero_id x.2⟩

lemma sq {X Y : ArrowObj A} {f g : ArrowHom A X Y}
    (h : f.hsrc = g.hsrc) (k : f.htgt = g.htgt) : f = g := by
  cases f; cases g; dsimp only at h k; subst h; subst k; rfl

lemma arrows (A : StableCat) :
    IsCofibration (arrowI2 A) ∧ IsFibration (arrowJ1 A) ∧ IsCofibration (arrowDiag A) ∧
    IsSubtractionSeq (arrowI2 A) (arrowJ1 A) := by
  let a : Adjunction (arrowI2 A) (tgt A) :=
    { unit := A.id
      counit := fun x => ⟨A.fromZero x.src,A.id x.tgt,fromZ _ _⟩
      unit_nat := fun f => (A.comp_id f).trans (A.id_comp f).symm
      counit_nat := fun f => sq (fromZ _ _) ((A.comp_id f.htgt).trans (A.id_comp _).symm)
      triangle_left := fun _ => sq (toZ _ _) (A.id_comp _)
      triangle_right := fun _ => A.id_comp _ }
  let b : Adjunction (src A) (arrowJ1 A) :=
    { unit := fun x => ⟨A.id x.src,A.toZero x.tgt,toZ _ _⟩
      counit := A.id
      unit_nat := fun f => sq ((A.comp_id f.hsrc).trans (A.id_comp _).symm) (toZ _ _)
      counit_nat := fun f => (A.comp_id f).trans (A.id_comp f).symm
      triangle_left := fun _ => A.id_comp _
      triangle_right := fun _ => sq (A.id_comp _) (toZ _ _) }
  let d : Adjunction (arrowDiag A) (src A) :=
    { unit := A.id
      counit := fun x => ⟨A.id x.src,x.arr,rfl⟩
      unit_nat := fun f => (A.comp_id f).trans (A.id_comp f).symm
      counit_nat := fun f => sq ((A.comp_id f.hsrc).trans (A.id_comp _).symm) f.comm.symm
      triangle_left := fun _ => sq (A.id_comp _) (A.id_comp _)
      triangle_right := fun _ => A.id_comp _ }
  have i : IsFullyFaithful (arrowI2 A) := fun _ _ =>
    ⟨fun _ _ h => congrArg ArrowHom.htgt h,fun g => ⟨g.htgt,sq (toZ _ _) rfl⟩⟩
  have j : IsFullyFaithful (arrowJ1 A) := fun _ _ =>
    ⟨fun _ _ h => congrArg ArrowHom.hsrc h,fun g => ⟨g.hsrc,sq rfl (toZ _ _)⟩⟩
  refine ⟨⟨i,_,⟨a⟩⟩,⟨j,_,⟨b⟩⟩,⟨?_,_,⟨d⟩⟩,i,j,_,_,a,b,
    fun _ _ _ => sq (fromZ _ _) (toZ _ _),
    fun x => ⟨A.exact_zero_id x.src,A.exact_id_zero x.tgt⟩⟩
  intro X Y
  refine ⟨fun _ _ h => congrArg ArrowHom.hsrc h,fun g => ⟨g.hsrc,sq rfl ?_⟩⟩
  exact (A.id_comp g.hsrc).symm.trans (g.comm.trans (A.comp_id g.htgt))

lemma pb {T : ExactFunctor A B} (ff : IsFullyFaithful F)
    (z : ∀ x y, CatIso B (F.obj x) (T.obj y) → Z (D := A) y) :
    IsEquiv (zeroFunctor (IsoPullback F T) ZeroCat) := by
  let P := IsoPullback F T
  have t (X : PullbackObj F T) : Z (D := P) X := by
    let f : PullbackHom X X := P.id X
    let g : PullbackHom X X := P.zeroMor X X
    have k : f.snd = g.snd := z _ _ X.iso
    have l : f.fst = g.fst := (ff _ _).1 _ _ (cancel X.iso
      (f.comm.trans ((congrArg (fun u => B.comp (T.map u) X.iso.hom) k).trans g.comm.symm)))
    change f = g
    generalize f = u at l k ⊢
    generalize g = v at l k ⊢
    cases u; cases v; dsimp only at l k; subst l; subst k; rfl
  refine ⟨zeroFunctor ZeroCat P,flip ⟨fun X => Classical.choice (ziso (t X)),?_⟩,
    ⟨fun _ => ident ZeroCat ZeroCat.zero,fun _ => rfl⟩⟩
  exact fun _ => toZ (A := P) _ _

lemma ziD {x y : A.Ob} (e : CatIso (ArrowCat A) ((arrowI2 A).obj x)
    ((arrowDiag A).obj y)) : Z (D := A) y :=
  iz ⟨e.inv.hsrc,e.hom.hsrc,congrArg ArrowHom.hsrc e.hom_inv,
    congrArg ArrowHom.hsrc e.inv_hom⟩

lemma zjD {x y : A.Ob} (e : CatIso (ArrowCat A) ((arrowJ1 A).obj x)
    ((arrowDiag A).obj y)) : Z (D := A) y :=
  iz ⟨e.inv.htgt,e.hom.htgt,congrArg ArrowHom.htgt e.hom_inv,
    congrArg ArrowHom.htgt e.inv_hom⟩

lemma pulls (A : StableCat) :
    IsEquiv (zeroFunctor (IsoPullback (arrowI2 A) (arrowDiag A)) ZeroCat) ∧
    IsEquiv (zeroFunctor (IsoPullback (arrowJ1 A) (arrowDiag A)) ZeroCat) :=
  ⟨pb (arrows A).1.1 (fun _ _ => ziD),pb (arrows A).2.1.1 (fun _ _ => zjD)⟩

lemma fails (A : StableCat) (h : HasNonzeroObj A) :
    ¬ IsSubtractionSeq (pbSnd (arrowI2 A) (arrowDiag A)) (pbSnd (arrowJ1 A) (arrowDiag A)) ∧
    ¬ (∃ g : ExactFunctor A A, FunctorEquiv (comp (arrowJ1 A) g) (arrowDiag A)) := by
  obtain ⟨x,hx⟩ := h
  constructor
  · rintro ⟨_,_,r,p,a,b,_,ex⟩
    obtain ⟨e⟩ := ziso (ziD (r.obj x).iso)
    obtain ⟨d⟩ := ziso (zjD (p.obj x).iso)
    apply hx
    apply Eq.symm
    apply A.exact_zero_zero
    exact A.exact_iso e.hom e.inv (A.id x) (A.id x) d.hom d.inv
      e.inv_hom e.hom_inv (A.id_comp _) (A.id_comp _) d.inv_hom d.hom_inv
      (by erw [A.id_comp,← A.comp_id (a.counit x),← e.inv_hom,A.comp_assoc,
        A.fromZero_unique (A.comp (a.counit x) _)]; rfl)
      (by erw [A.comp_id,A.toZero_unique (A.comp _ _)]) (ex x)
  · rintro ⟨g,⟨e⟩⟩
    exact hx (zjD (x := g.obj x) (e.app x))

lemma nz : HasNonzeroObj GradedF2Vec := by
  refine ⟨fun _ => 1,fun h => ?_⟩
  have t : true = false := congrArg (fun f : GradedF2Hom (fun _ => 1) (fun _ => 1) =>
    f.toFun 0 (fun _ => true) ⟨0,by decide⟩) h
  cases t

end Aux429

open Aux429

theorem OMA.solution : type_of% @OMA.S_mo_429229.main := by
  refine ⟨?_,?_,?_,products,?_,arrows,pulls,fails,nz,?_,?_⟩
  · rintro A B F ⟨G,⟨e⟩,⟨d⟩⟩
    obtain ⟨ff,a⟩ := equivAdj e d
    exact ⟨⟨ff,G,a⟩,ff,G,(equivAdj d e).2⟩
  · rintro A B C F G ⟨f,R,⟨a⟩⟩ ⟨g,S,⟨b⟩⟩
    exact ⟨ffComp f g,_,⟨adjComp a b⟩⟩
  · rintro A B C F G ⟨f,R,⟨a⟩⟩ ⟨g,S,⟨b⟩⟩
    exact ⟨ffComp f g,_,⟨adjComp b a⟩⟩
  · rintro A B C i j ⟨fi,fj,r,p,a,b,o,h⟩
    exact ⟨r,p,⟨a⟩,⟨b⟩,cof a b fi fj o h⟩
  · intro h
    exact (fails _ nz).1 (h _ _ _ (arrows GradedF2Vec).2.2.2)
  · intro h
    have t := arrows GradedF2Vec
    exact (fails _ nz).2 (h _ _ _ t.2.2.2 t.2.2.1 (pulls GradedF2Vec).1)
