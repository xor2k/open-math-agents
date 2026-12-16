import OMAStatements.S_mo_483338
import Mathlib.Data.Quot

namespace EnrichmentProof
open OMA.S_mo_483338

variable {O : Type}

def toTwo (E : CatEnrichedOn O) : TwoCatOn O where
  Hom1 X Y := (E.HomCat X Y).Obj
  Hom2 {X Y} := (E.HomCat X Y).Hom
  id1 := E.idObj
  comp1 := E.compObj
  id1_comp1 := E.idObj_compObj
  comp1_id1 := E.compObj_idObj
  assoc1 := E.assocObj
  id2 {X Y} := (E.HomCat X Y).id
  vcomp {X Y} := (E.HomCat X Y).comp
  id2_vcomp {X Y} := (E.HomCat X Y).id_comp
  vcomp_id2 {X Y} := (E.HomCat X Y).comp_id
  vassoc {X Y} := (E.HomCat X Y).assoc
  hcomp := E.compMap
  hcomp_id2 := E.compMap_id
  interchange := E.compMap_comp
  id1_hcomp := E.idObj_compMap
  hcomp_id1 := E.compMap_idObj
  hassoc := E.assocMap

def fromTwo (T : TwoCatOn O) : CatEnrichedOn O where
  HomCat X Y :=
    ⟨T.Hom1 X Y, @T.Hom2 X Y, @T.id2 X Y, @T.vcomp X Y,
      @T.id2_vcomp X Y, @T.vcomp_id2 X Y, @T.vassoc X Y⟩
  idObj := T.id1
  compObj := T.comp1
  compMap := T.hcomp
  compMap_id := T.hcomp_id2
  compMap_comp := T.interchange
  idObj_compObj := T.id1_comp1
  compObj_idObj := T.comp1_id1
  assocObj := T.assoc1
  idObj_compMap := T.id1_hcomp
  compMap_idObj := T.hcomp_id1
  assocMap := T.hassoc

def chaotic (M : Type) (e : M) (op : M → M → M)
    (l : ∀ a, op e a = a) (r : ∀ a, op a e = a)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) : TwoCat where
  Obj := Unit
  Hom1 _ _ := M
  Hom2 _ _ := Unit
  id1 _ := e
  comp1 := op
  id1_comp1 := l
  comp1_id1 := r
  assoc1 := assoc
  id2 _ := ()
  vcomp _ _ := ()
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

def big := chaotic Bool false (· || ·) (fun _ => rfl)
  (by intro a; cases a <;> rfl) (by intro a b c; cases a <;> rfl)

def small := chaotic Unit () (fun _ _ => ()) (fun _ => rfl)
  (fun _ => rfl) (fun _ _ _ => rfl)

def collapse : Strict2Functor big small where
  obj _ := ()
  map1 _ := ()
  map2 _ := ()
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := HEq.rfl

section Base
variable {V W : StrictMonCat} (F : LaxMonFunctor V W)

lemma combine {A B C D E : V.C.Obj} {U U' : W.C.Obj}
    (p : V.C.Hom (V.tensorObj C D) E) (f : V.C.Hom A C) (g : V.C.Hom B D)
    (i : W.C.Hom U (F.F.obj A)) (j : W.C.Hom U' (F.F.obj B)) :
    W.C.comp (W.C.comp (F.F.map p) (F.mu C D))
      (W.tensorHom (W.C.comp (F.F.map f) i) (W.C.comp (F.F.map g) j)) =
    W.C.comp (F.F.map (V.C.comp p (V.tensorHom f g)))
      (W.C.comp (F.mu A B) (W.tensorHom i j)) := by
  rw [← W.tensor_comp, W.C.assoc, ← W.C.assoc (F.mu _ _), ← F.mu_nat,
    W.C.assoc (F.F.map _), ← W.C.assoc, ← F.F.map_comp]

lemma leftStep {A B C E : V.C.Obj} {U : W.C.Obj}
    (p : V.C.Hom (V.tensorObj C B) E) (f : V.C.Hom A C) (i : W.C.Hom U (F.F.obj A)) :
    W.C.comp (W.C.comp (F.F.map p) (F.mu C B))
      (W.tensorHom (W.C.comp (F.F.map f) i) (W.C.id (F.F.obj B))) =
    W.C.comp (F.F.map (V.C.comp p (V.tensorHom f (V.C.id B))))
      (W.C.comp (F.mu A B) (W.tensorHom i (W.C.id (F.F.obj B)))) := by
  simpa only [F.F.map_id, W.C.id_comp] using combine F p f (V.C.id B) i (W.C.id _)

lemma rightStep {A B D E : V.C.Obj} {U : W.C.Obj}
    (p : V.C.Hom (V.tensorObj A D) E) (g : V.C.Hom B D) (j : W.C.Hom U (F.F.obj B)) :
    W.C.comp (W.C.comp (F.F.map p) (F.mu A D))
      (W.tensorHom (W.C.id (F.F.obj A)) (W.C.comp (F.F.map g) j)) =
    W.C.comp (F.F.map (V.C.comp p (V.tensorHom (V.C.id A) g)))
      (W.C.comp (F.mu A B) (W.tensorHom (W.C.id (F.F.obj A)) j)) := by
  simpa only [F.F.map_id, W.C.id_comp] using combine F p (V.C.id A) g (W.C.id _) j

lemma compatible {A B C : V.C.Obj} {U U' : W.C.Obj}
    {f : V.C.Hom A C} {g : V.C.Hom B C}
    {i : W.C.Hom U (F.F.obj A)} {j : W.C.Hom U' (F.F.obj B)}
    (h : A = B) (k : U = U') (hf : HEq f g) (hi : HEq i j) :
    HEq (W.C.comp (F.F.map f) i) (W.C.comp (F.F.map g) j) := by
  cases h
  cases k
  cases hf
  cases hi
  rfl

lemma unitStep {A B : V.C.Obj} {U : W.C.Obj}
    {f : V.C.Hom A B} {i : W.C.Hom U (F.F.obj A)}
    (h : A = B) (k : U = F.F.obj B) (hf : HEq f (V.C.id B)) (hi : HEq i (W.C.id (F.F.obj B))) :
    HEq (W.C.comp (F.F.map f) i) (W.C.id (F.F.obj B)) := by
  exact (compatible F h k hf hi).trans (by rw [F.F.map_id, W.C.id_comp])

abbrev base (A : VCat V) : VCat W where
  Ob := A.Ob
  Hom X Y := F.F.obj (A.Hom X Y)
  id X := W.C.comp (F.F.map (A.id X)) F.eps
  comp {X Y Z} := W.C.comp (F.F.map (@A.comp X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y))
  id_comp {X Y} := by
    rw [leftStep]
    exact unitStep F (V.unit_tensor _) (W.unit_tensor _) (@A.id_comp X Y) (F.left_unital _)
  comp_id {X Y} := by
    rw [rightStep]
    exact unitStep F (V.tensor_unit _) (W.tensor_unit _) (@A.comp_id X Y) (F.right_unital _)
  assoc {T X Y Z} := by
    rw [leftStep, rightStep]
    exact compatible F (V.tensor_assoc _ _ _) (W.tensor_assoc _ _ _) (@A.assoc T X Y Z)
      (F.assoc_coh _ _ _)

variable {A B : VCat V}

def push (φ : VFunctor A B) : VFunctor (base F A) (base F B) where
  obj := φ.obj
  map {X Y} := F.F.map (@φ.map X Y)
  map_id X := by
    dsimp only [base]
    rw [← W.C.assoc, ← F.F.map_comp, φ.map_id]
  map_comp {X Y Z} := by
    dsimp only [base]
    rw [← W.C.assoc, ← F.F.map_comp, φ.map_comp, F.F.map_comp, W.C.assoc, F.mu_nat,
      ← W.C.assoc]

lemma funExt {φ ψ : VFunctor A B} (h : φ.obj = ψ.obj)
    (k : ∀ X Y, HEq (@φ.map X Y) (@ψ.map X Y)) : φ = ψ := by
  obtain ⟨o, m, i, c⟩ := φ
  obtain ⟨p, n, j, d⟩ := ψ
  dsimp only at h k
  subst p
  have e : @m = @n := by funext X Y; exact eq_of_heq (k X Y)
  cases e
  rfl

lemma mapEq {φ ψ : VFunctor A B} (h : φ = ψ) (X Y : A.Ob) :
    HEq (@φ.map X Y) (@ψ.map X Y) := by cases h; rfl

end Base

section Strictification
variable {G : GrayModel} {S : Strict3Model}

-- Identify cells exactly when all maps into strict models identify them.
def same (G : GrayModel) (a b : G.Cell2) : Prop :=
  ∀ (T : Strict3Model) (f : GrayHom G T.base), f.map2 a = f.map2 b

abbrev Q (G : GrayModel) := Quot (same G)
def point (G : GrayModel) := Quot.mk (same G)

def hor (G : GrayModel) : Q G → Q G → Q G :=
  Quot.map₂ G.hcomp2
    (by intro a b c e T f; rw [f.map2_hcomp, f.map2_hcomp, e T f])
    (by intro a b c e T f; rw [f.map2_hcomp, f.map2_hcomp, e T f])

def ver (G : GrayModel) : Q G → Q G → Q G :=
  Quot.map₂ G.vcomp2
    (by intro a b c e T f; rw [f.map2_vcomp, f.map2_vcomp, e T f])
    (by intro a b c e T f; rw [f.map2_vcomp, f.map2_vcomp, e T f])

lemma swapLaw (f : GrayHom G S.base) (a b c d : G.Cell2) :
    f.map2 (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d)) =
      f.map2 (G.hcomp2 (G.vcomp2 a c) (G.vcomp2 b d)) := by
  simp only [f.map2_vcomp, f.map2_hcomp]
  exact S.strict_interchange_obj _ _ _ _

lemma swapQ (G : GrayModel) (a b c d : Q G) :
    ver G (hor G a b) (hor G c d) = hor G (ver G a c) (ver G b d) := by
  induction a using Quot.ind
  induction b using Quot.ind
  induction c using Quot.ind
  induction d using Quot.ind
  exact Quot.sound (r := same G) (fun T f => swapLaw f _ _ _ _)

def obj (f : GrayHom G S.base) : Q G → S.base.Cell2 :=
  Quot.lift f.map2 (fun _ _ h => h S f)

lemma objH (f : GrayHom G S.base) (a b : Q G) :
    obj f (hor G a b) = S.base.hcomp2 (obj f a) (obj f b) := by
  induction a using Quot.ind
  induction b using Quot.ind
  exact f.map2_hcomp _ _

lemma objV (f : GrayHom G S.base) (a b : Q G) :
    obj f (ver G a b) = S.base.vcomp2 (obj f a) (obj f b) := by
  induction a using Quot.ind
  induction b using Quot.ind
  exact f.map2_vcomp _ _

inductive Term (G : GrayModel) : Q G → Q G → Type where
  | gen {a b : G.Cell2} : G.Cell3 a b → Term G (point G a) (point G b)
  | ident (a : Q G) : Term G a a
  | mul {a b c : Q G} : Term G b c → Term G a b → Term G a c
  | h {a b c d : Q G} : Term G a b → Term G c d → Term G (hor G a c) (hor G b d)
  | v {a b c d : Q G} : Term G a b → Term G c d → Term G (ver G a c) (ver G b d)

def eval (f : GrayHom G S.base) :
    ∀ {a b : Q G}, Term G a b → S.base.Cell3 (obj f a) (obj f b)
  | _, _, .gen x => f.map3 x
  | _, _, .ident a => S.base.id3 (obj f a)
  | _, _, .mul y x => S.base.comp3 (eval f y) (eval f x)
  | _, _, .h x y => cast (by rw [objH, objH]) (S.base.hcomp3 (eval f x) (eval f y))
  | _, _, .v x y => cast (by rw [objV, objV]) (S.base.vcomp3 (eval f x) (eval f y))

variable {a b c d : Q G}

def agree (x y : Term G a b) : Prop :=
  ∀ (T : Strict3Model) (f : GrayHom G T.base), eval f x = eval f y

abbrev Arr (G : GrayModel) (a b : Q G) := Quot (@agree G a b)
def mk (x : Term G a b) : Arr G a b := Quot.mk _ x

def one (a : Q G) := mk (Term.ident a)

def mul : Arr G b c → Arr G a b → Arr G a c :=
  Quot.map₂ Term.mul
    (by intro x y z h T f; dsimp only [eval]; rw [h T f])
    (by intro x y z h T f; dsimp only [eval]; rw [h T f])

def tensH : Arr G a b → Arr G c d → Arr G (hor G a c) (hor G b d) :=
  Quot.map₂ Term.h
    (by intro x y z h T f; dsimp only [eval]; rw [h T f])
    (by intro x y z h T f; dsimp only [eval]; rw [h T f])

def tensV : Arr G a b → Arr G c d → Arr G (ver G a c) (ver G b d) :=
  Quot.map₂ Term.v
    (by intro x y z h T f; dsimp only [eval]; rw [h T f])
    (by intro x y z h T f; dsimp only [eval]; rw [h T f])

def val (f : GrayHom G S.base) : Arr G a b → S.base.Cell3 (obj f a) (obj f b) :=
  Quot.lift (eval f) (fun _ _ h => h S f)

lemma arrExt {x y : Arr G a b}
    (h : ∀ (T : Strict3Model) (f : GrayHom G T.base), val f x = val f y) : x = y := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact Quot.sound h

lemma valMul (f : GrayHom G S.base) (y : Arr G b c) (x : Arr G a b) :
    val f (mul y x) = S.base.comp3 (val f y) (val f x) := by
  induction y using Quot.ind
  induction x using Quot.ind
  rfl

lemma valH (f : GrayHom G S.base) (x : Arr G a b) (y : Arr G c d) :
    HEq (val f (tensH x y)) (S.base.hcomp3 (val f x) (val f y)) := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact cast_heq _ _

lemma valV (f : GrayHom G S.base) (x : Arr G a b) (y : Arr G c d) :
    HEq (val f (tensV x y)) (S.base.vcomp3 (val f x) (val f y)) := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact cast_heq _ _

lemma idHEq (H : GrayModel) {u v : H.Cell2} (p : u = v) :
    HEq (H.id3 u) (H.id3 v) := by cases p; rfl

lemma compHEq (H : GrayModel) {u v w u' v' w' : H.Cell2}
    (p : u = u') (q : v = v') (r : w = w')
    {y : H.Cell3 v w} {y' : H.Cell3 v' w'} {x : H.Cell3 u v} {x' : H.Cell3 u' v'}
    (hy : HEq y y') (hx : HEq x x') :
    HEq (H.comp3 y x) (H.comp3 y' x') := by
  cases p; cases q; cases r; cases hy; cases hx; rfl

lemma valOne (f : GrayHom G S.base) (a : Q G) :
    val f (one a) = S.base.id3 (obj f a) := rfl

def bridge (p : a = b) : Arr G a b := p ▸ one a

lemma valBridge (f : GrayHom G S.base) (p : a = b) :
    HEq (val f (bridge p)) (S.base.id3 (obj f a)) := by cases p; rfl

lemma bridgeId (p : a = b) : HEq (bridge p) (one a) := by cases p; rfl

lemma bridgeInv (p : a = b) : mul (bridge p.symm) (bridge p) = one a := by
  cases p
  apply arrExt
  intro T f
  rw [valMul]
  exact T.base.id3_comp3 (T.base.id3 (obj f a))

abbrev model (G : GrayModel) : GrayModel where
  Cell2 := Q G
  Cell3 := Arr G
  id3 := one
  comp3 := mul
  id3_comp3 x := by
    apply arrExt
    intro T f
    rw [valMul, valOne, T.base.id3_comp3]
  comp3_id3 x := by
    apply arrExt
    intro T f
    rw [valMul, valOne, T.base.comp3_id3]
  assoc3 z y x := by
    apply arrExt
    intro T f
    simp only [valMul, T.base.assoc3]
  hcomp2 := hor G
  vcomp2 := ver G
  hcomp3 := tensH
  vcomp3 := tensV
  hcomp3_id a b := by
    apply arrExt
    intro T f
    apply eq_of_heq
    refine (valH f _ _).trans ?_
    rw [valOne, valOne, T.base.hcomp3_id, valOne]
    exact idHEq T.base (objH f a b).symm
  vcomp3_id a b := by
    apply arrExt
    intro T f
    apply eq_of_heq
    refine (valV f _ _).trans ?_
    rw [valOne, valOne, T.base.vcomp3_id, valOne]
    exact idHEq T.base (objV f a b).symm
  hcomp3_comp x₂ x₁ y₂ y₁ := by
    apply arrExt
    intro T f
    rw [valMul]
    apply eq_of_heq
    refine (compHEq T.base (objH f _ _) (objH f _ _) (objH f _ _)
      (valH f x₂ y₂) (valH f x₁ y₁)).trans ?_
    apply HEq.trans _ (valH f (mul x₂ x₁) (mul y₂ y₁)).symm
    rw [valMul, valMul, T.base.hcomp3_comp]
  vcomp3_comp x₂ x₁ y₂ y₁ := by
    apply arrExt
    intro T f
    rw [valMul]
    apply eq_of_heq
    refine (compHEq T.base (objV f _ _) (objV f _ _) (objV f _ _)
      (valV f x₂ y₂) (valV f x₁ y₁)).trans ?_
    apply HEq.trans _ (valV f (mul x₂ x₁) (mul y₂ y₁)).symm
    rw [valMul, valMul, T.base.vcomp3_comp]
  interchange a b c d := bridge (swapQ G a b c d)
  interchangeInv a b c d := bridge (swapQ G a b c d).symm
  interchange_left a b c d := bridgeInv (swapQ G a b c d)
  interchange_right a b c d := bridgeInv (swapQ G a b c d).symm

def strict (G : GrayModel) : Strict3Model :=
  ⟨model G, swapQ G, fun a b c d => bridgeId (swapQ G a b c d)⟩

def unitMap (G : GrayModel) : GrayHom G (model G) where
  map2 := point G
  map3 x := mk (.gen x)
  map3_id a := arrExt (fun _ f => f.map3_id a)
  map3_comp y x := arrExt (fun _ f => f.map3_comp y x)
  map2_hcomp _ _ := rfl
  map2_vcomp _ _ := rfl
  map3_hcomp x y := by
    apply heq_of_eq
    apply arrExt
    intro T f
    exact eq_of_heq ((f.map3_hcomp x y).trans (valH f (mk (.gen x)) (mk (.gen y))).symm)
  map3_vcomp x y := by
    apply heq_of_eq
    apply arrExt
    intro T f
    exact eq_of_heq ((f.map3_vcomp x y).trans (valV f (mk (.gen x)) (mk (.gen y))).symm)
  map3_interchange a b c d := by
    apply heq_of_eq
    apply arrExt
    intro T f
    apply eq_of_heq
    refine (f.map3_interchange a b c d).trans ((T.strict_interchange_cell _ _ _ _).trans ?_)
    refine HEq.trans ?_ (valBridge f (swapQ G (point G a) (point G b) (point G c) (point G d))).symm
    apply idHEq
    change _ = f.map2 (G.vcomp2 (G.hcomp2 a b) (G.hcomp2 c d))
    simp only [f.map2_vcomp, f.map2_hcomp]

def extend (f : GrayHom G S.base) : GrayHom (model G) S.base where
  map2 := obj f
  map3 := val f
  map3_id := valOne f
  map3_comp := valMul f
  map2_hcomp := objH f
  map2_vcomp := objV f
  map3_hcomp := valH f
  map3_vcomp := valV f
  map3_interchange a b c d := by
    refine (valBridge f (swapQ G a b c d)).trans ?_
    refine HEq.trans ?_ (S.strict_interchange_cell (obj f a) (obj f b) (obj f c) (obj f d)).symm
    apply idHEq
    rw [objV, objH, objH]

lemma tensorHEq (H : GrayModel) {op : H.Cell2 → H.Cell2 → H.Cell2}
    (t : ∀ {i j k l}, H.Cell3 i j → H.Cell3 k l → H.Cell3 (op i k) (op j l))
    {i j k l i' j' k' l' : H.Cell2}
    (p : i = i') (q : j = j') (r : k = k') (s : l = l')
    {x : H.Cell3 i j} {x' : H.Cell3 i' j'} {y : H.Cell3 k l} {y' : H.Cell3 k' l'}
    (hx : HEq x x') (hy : HEq y y') : HEq (t x y) (t x' y') := by
  cases p; cases q; cases r; cases s; cases hx; cases hy; rfl

lemma homExt {H : GrayModel} {f g : GrayHom G H}
    (p : f.map2 = g.map2)
    (q : ∀ {i j} (x : G.Cell3 i j), HEq (f.map3 x) (g.map3 x)) : f = g := by
  obtain ⟨u, m, _⟩ := f
  obtain ⟨v, n, _⟩ := g
  dsimp only at p q
  subst v
  have h : @m = @n := by funext i j x; exact eq_of_heq (q x)
  cases h
  rfl

lemma unique (f : GrayHom G S.base) (g : GrayHom (model G) S.base)
    (p : ∀ i, g.map2 (point G i) = f.map2 i)
    (q : ∀ {i j} (x : G.Cell3 i j), HEq (g.map3 (mk (.gen x))) (f.map3 x)) :
    g = extend f := by
  have h (i : Q G) : g.map2 i = (extend f).map2 i := by
    induction i using Quot.ind
    exact p _
  apply homExt (funext h)
  intro i j z
  induction z using Quot.ind with
  | _ t =>
    change HEq (g.map3 (mk t)) ((extend f).map3 (mk t))
    induction t with
    | gen x => exact q x
    | ident u =>
      exact (heq_of_eq (g.map3_id u)).trans ((idHEq S.base (h u)).trans
        (heq_of_eq ((extend f).map3_id u)).symm)
    | mul y x ihy ihx =>
      exact (heq_of_eq (g.map3_comp (mk y) (mk x))).trans
        ((compHEq S.base (h _) (h _) (h _) ihy ihx).trans
          (heq_of_eq ((extend f).map3_comp (mk y) (mk x))).symm)
    | h x y ihx ihy =>
      exact (g.map3_hcomp (mk x) (mk y)).trans
        ((tensorHEq S.base (op := S.base.hcomp2) S.base.hcomp3 (h _) (h _) (h _) (h _) ihx ihy).trans
          ((extend f).map3_hcomp (mk x) (mk y)).symm)
    | v x y ihx ihy =>
      exact (g.map3_vcomp (mk x) (mk y)).trans
        ((tensorHEq S.base (op := S.base.vcomp2) S.base.vcomp3 (h _) (h _) (h _) (h _) ihx ihy).trans
          ((extend f).map3_vcomp (mk x) (mk y)).symm)

end Strictification

def weak : GrayModel where
  Cell2 := Bool
  Cell3 _ _ := Unit
  id3 _ := ()
  comp3 _ _ := ()
  id3_comp3 _ := rfl
  comp3_id3 _ := rfl
  assoc3 _ _ _ := rfl
  hcomp2 a b := a && b
  vcomp2 a b := a || b
  hcomp3 _ _ := ()
  vcomp3 _ _ := ()
  hcomp3_id _ _ := rfl
  vcomp3_id _ _ := rfl
  hcomp3_comp _ _ _ _ := rfl
  vcomp3_comp _ _ _ _ := rfl
  interchange _ _ _ _ := ()
  interchangeInv _ _ _ _ := ()
  interchange_left _ _ _ _ := rfl
  interchange_right _ _ _ _ := rfl

end EnrichmentProof

open EnrichmentProof OMA.S_mo_483338

theorem OMA.solution : type_of% @OMA.S_mo_483338.main := by
  refine ⟨fun O => ⟨@toTwo O, @fromTwo O, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨big, small, collapse, ⟨fun _ => (), fun _ => rfl, fun _ => rfl⟩,
      fun _ _ _ => ⟨false, rfl⟩, ⟨fun _ _ _ => ⟨false, (), (), rfl, rfl⟩,
        fun _ _ _ _ _ => ⟨(), rfl, fun _ _ => rfl⟩⟩, ?_⟩
    intro h
    exact Bool.noConfusion (h.2.1 () () false true rfl)
  · intro V W F faithful full epi unital
    refine ⟨base F, fun A B => ⟨push F, ?_, ?_⟩⟩
    · intro φ ψ e
      have h : φ.obj = ψ.obj := congrArg (fun t : VFunctor (base F A) (base F B) => t.obj) e
      apply funExt h
      intro X Y
      have k : HEq (F.F.map (@φ.map X Y)) (F.F.map (@ψ.map X Y)) := mapEq e X Y
      clear e
      obtain ⟨o, m, i, c⟩ := φ
      obtain ⟨p, n, j, d⟩ := ψ
      dsimp only at h k ⊢
      subst p
      exact heq_of_eq (faithful _ _ (eq_of_heq k))
    · intro ψ
      let m (X Y : A.Ob) := Classical.choose (full (A := A.Hom X Y)
        (B := B.Hom (ψ.obj X) (ψ.obj Y)) (@ψ.map X Y))
      have hm (X Y : A.Ob) : F.F.map (m X Y) = @ψ.map X Y :=
        Classical.choose_spec (full (A := A.Hom X Y) (B := B.Hom (ψ.obj X) (ψ.obj Y)) (@ψ.map X Y))
      refine ⟨⟨ψ.obj, fun {X Y} => m X Y, ?_, ?_⟩, funExt rfl (fun X Y => heq_of_eq (hm X Y))⟩
      · intro X
        apply faithful
        apply unital
        rw [F.F.map_comp, W.C.assoc, hm]
        exact ψ.map_id X
      · intro X Y Z
        apply faithful
        apply epi
        rw [F.F.map_comp, W.C.assoc, F.F.map_comp, W.C.assoc, F.mu_nat, hm, hm, hm,
          ← W.C.assoc (F.F.map _)]
        exact @ψ.map_comp X Y Z
  · intro G
    exact ⟨strict G, unitMap G, fun S f =>
      ⟨extend f, fun _ => rfl, fun _ => HEq.rfl, unique f⟩⟩
  · refine ⟨weak, ?_⟩
    rintro ⟨S, f, g, h, _⟩
    have e : f.map2 false = f.map2 true := swapLaw f false true true false
    exact Bool.noConfusion ((h false).symm.trans ((congrArg g.map2 e).trans (h true)))
