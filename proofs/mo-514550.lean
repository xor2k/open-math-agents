import OMAStatements.S_mo_514550

namespace OMA.MO514550Aux

open OMA.S_mo_514550

theorem cone_ext {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {X Y : C.Obj}
    {a b : Cone F X Y} (h : ∀ d, a.leg d = b.leg d) : a = b := by
  cases a with
  | mk al ac =>
    cases b with
    | mk bl bc =>
      have he : al = bl := funext h
      cases he
      rfl

theorem cocone_ext {D : SmallCat} {C : Cat} {G : OpDiagramFunctor D C} {X Y : C.Obj}
    {a b : Cocone G X Y} (h : ∀ d, a.leg d = b.leg d) : a = b := by
  cases a with
  | mk al ac =>
    cases b with
    | mk bl bc =>
      have he : al = bl := funext h
      cases he
      rfl

theorem toFun_inj {α β : Type} (e : Bijection α β) {a a' : α} (h : e.toFun a = e.toFun a') :
    a = a' :=
  (e.left_inv a).symm.trans ((congrArg e.invFun h).trans (e.left_inv a'))

def bijComp {α β γ : Type} (e₁ : Bijection α β) (e₂ : Bijection β γ) : Bijection α γ where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  left_inv := fun a => by erw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by erw [e₁.right_inv, e₂.right_inv]

def bijSymm {α β : Type} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def adjOfStar {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}
    (L : LimitData F) (K : ColimitData G) (E : StarEquiv F G) :
    Adjunction K.colimG L.limF where
  homEquiv X Y := bijComp (K.univ X Y) (bijComp (E.equiv X Y) (bijSymm (L.univ X Y)))
  natural_left {X' X Y} f h := by
    dsimp [bijComp, bijSymm]
    apply toFun_inj (L.univ X' Y)
    erw [(L.univ X' Y).right_inv, L.natural_left f, (L.univ X Y).right_inv]
    erw [K.natural_left f h, E.natural_left f]
  natural_right {X Y Y'} h g := by
    dsimp [bijComp, bijSymm]
    apply toFun_inj (L.univ X Y')
    erw [(L.univ X Y').right_inv, L.natural_right _ g, (L.univ X Y).right_inv]
    erw [K.natural_right h g, E.natural_right _ g]

def starOfAdj {D : SmallCat} {C : Cat} {F : DiagramFunctor D C} {G : OpDiagramFunctor D C}
    (L : LimitData F) (K : ColimitData G) (A : Adjunction K.colimG L.limF) :
    StarEquiv F G where
  equiv X Y := bijComp (bijSymm (K.univ X Y)) (bijComp (A.homEquiv X Y) (L.univ X Y))
  natural_left {X' X Y} f ψ := by
    dsimp [bijComp, bijSymm]
    have hK : (K.univ X' Y).invFun (ψ.precomp f) =
        C.comp (K.colimG.map f) ((K.univ X Y).invFun ψ) := by
      apply toFun_inj (K.univ X' Y)
      erw [(K.univ X' Y).right_inv, K.natural_left f, (K.univ X Y).right_inv]
    erw [hK, A.natural_left f, L.natural_left f]
  natural_right {X Y Y'} ψ g := by
    dsimp [bijComp, bijSymm]
    have hK : (K.univ X Y').invFun (ψ.postcomp g) =
        C.comp ((K.univ X Y).invFun ψ) g := by
      apply toFun_inj (K.univ X Y')
      erw [(K.univ X Y').right_inv, K.natural_right _ g, (K.univ X Y).right_inv]
    erw [hK, A.natural_right _ g, L.natural_right _ g]

def starOfAdjDiagram {D : SmallCat} {C : Cat} (A : AdjDiagram D C) : StarEquiv A.F A.G where
  equiv X Y := {
    toFun := fun ψ => ⟨fun d => ((A.adj d).homEquiv X Y).toFun (ψ.leg d), fun {d d'} α => by
      change C.comp (((A.adj d).homEquiv X Y).toFun (ψ.leg d)) (A.F.mapD α Y)
        = ((A.adj d').homEquiv X Y).toFun (ψ.leg d')
      erw [← ψ.comm α]
      exact (A.mate α X Y _).symm⟩
    invFun := fun θ => ⟨fun d => ((A.adj d).homEquiv X Y).invFun (θ.leg d), fun {d d'} α => by
      apply toFun_inj ((A.adj d').homEquiv X Y)
      erw [A.mate, ((A.adj d).homEquiv X Y).right_inv,
        ((A.adj d').homEquiv X Y).right_inv, θ.comm α]⟩
    left_inv := fun ψ => cocone_ext fun d => ((A.adj d).homEquiv X Y).left_inv _
    right_inv := fun θ => cone_ext fun d => ((A.adj d).homEquiv X Y).right_inv _ }
  natural_left := fun f ψ => cone_ext fun d => (A.adj d).natural_left f (ψ.leg d)
  natural_right := fun ψ g => cone_ext fun d => (A.adj d).natural_right (ψ.leg d) g

def mateMapD {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))
    {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj) :
    C.Hom ((Gobj d').obj X) ((Gobj d).obj X) :=
  ((adj d').homEquiv X ((Gobj d).obj X)).invFun
    (C.comp (((adj d).homEquiv X ((Gobj d).obj X)).toFun (C.id ((Gobj d).obj X)))
      (F.mapD α ((Gobj d).obj X)))

theorem mateMapD_mate {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))
    {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y) :
    ((adj d').homEquiv X Y).toFun (C.comp (mateMapD F Gobj adj α X) h) =
      C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y) := by
  have h1 := (adj d').natural_right (mateMapD F Gobj adj α X) h
  dsimp [DiagramFunctor.eval, mateMapD] at h1 ⊢
  erw [h1, ((adj d').homEquiv X ((Gobj d).obj X)).right_inv]
  erw [C.comp_assoc, ← F.interchange α h, ← C.comp_assoc]
  have h2 := (adj d).natural_right (C.id ((Gobj d).obj X)) h
  dsimp [DiagramFunctor.eval] at h2
  erw [C.id_comp] at h2
  erw [← h2] <;> rfl

theorem mateMapD_id {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))
    (d : D.Obj) (X : C.Obj) :
    mateMapD F Gobj adj (D.id d) X = C.id ((Gobj d).obj X) := by
  apply toFun_inj ((adj d).homEquiv X ((Gobj d).obj X))
  dsimp [mateMapD]
  erw [((adj d).homEquiv X ((Gobj d).obj X)).right_inv, F.mapD_id, C.comp_id]

theorem mateMapD_comp {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))
    {a b c : D.Obj} (α : D.Hom a b) (β : D.Hom b c) (X : C.Obj) :
    mateMapD F Gobj adj (D.comp α β) X =
      C.comp (mateMapD F Gobj adj β X) (mateMapD F Gobj adj α X) := by
  apply toFun_inj ((adj c).homEquiv X ((Gobj a).obj X))
  erw [mateMapD_mate F Gobj adj β, mateMapD, Bijection.right_inv,
    mateMapD, Bijection.right_inv, F.mapD_comp, C.comp_assoc] <;> rfl

theorem mateMapD_interchange {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))
    {d d' : D.Obj} (α : D.Hom d d') {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (mateMapD F Gobj adj α X) ((Gobj d).map f) =
      C.comp ((Gobj d').map f) (mateMapD F Gobj adj α Y) := by
  apply toFun_inj ((adj d').homEquiv X ((Gobj d).obj Y))
  erw [mateMapD_mate F Gobj adj α X ((Gobj d).obj Y) ((Gobj d).map f)]
  have h1 := (adj d).natural_left f (C.id ((Gobj d).obj Y))
  erw [C.comp_id] at h1
  erw [h1]
  have h2 := (adj d').natural_left f (mateMapD F Gobj adj α Y)
  dsimp [mateMapD] at h2 ⊢
  erw [((adj d').homEquiv Y ((Gobj d).obj Y)).right_inv] at h2
  erw [h2, C.comp_assoc] <;> rfl

theorem mateMapD_unique {D : SmallCat} {C : Cat} (F : DiagramFunctor D C)
    (Gobj : D.Obj → EndoFunctor C)
    (adj : ∀ d : D.Obj, Adjunction (Gobj d) (F.eval d))
    (mapD' : ∀ {d d' : D.Obj}, D.Hom d d' → ∀ X : C.Obj, C.Hom ((Gobj d').obj X) ((Gobj d).obj X))
    (hm' : ∀ {d d' : D.Obj} (α : D.Hom d d') (X Y : C.Obj) (h : C.Hom ((Gobj d).obj X) Y),
      ((adj d').homEquiv X Y).toFun (C.comp (mapD' α X) h) =
        C.comp (((adj d).homEquiv X Y).toFun h) (F.mapD α Y))
    {d d' : D.Obj} (α : D.Hom d d') (X : C.Obj) :
    mapD' α X = mateMapD F Gobj adj α X := by
  apply toFun_inj ((adj d').homEquiv X ((Gobj d).obj X))
  have h := hm' α X ((Gobj d).obj X) (C.id ((Gobj d).obj X))
  erw [C.comp_id] at h
  dsimp [mateMapD]
  erw [((adj d').homEquiv X ((Gobj d).obj X)).right_inv]
  exact h

def initLimit {D : SmallCat} (I : InitialObj D) {C : Cat} (F : DiagramFunctor D C) :
    LimitData F where
  limF := F.eval I.init
  univ X Y := {
    toFun := fun h => {
      leg := fun d => C.comp h (F.mapD (I.toObj d) Y)
      comm := fun {d d'} α => by
        change C.Hom X (F.obj I.init Y) at h
        erw [C.comp_assoc, ← F.mapD_comp, I.unique d' (D.comp (I.toObj d) α)] }
    invFun := fun θ => θ.leg I.init
    left_inv := fun h => by
      change C.Hom X (F.obj I.init Y) at h
      change C.comp h (F.mapD (I.toObj I.init) Y) = h
      erw [← I.unique I.init (D.id I.init), F.mapD_id, C.comp_id]
    right_inv := fun θ => cone_ext fun d => θ.comm (I.toObj d) }
  natural_left {X' X Y} f h := cone_ext fun d => C.comp_assoc f h (F.mapD (I.toObj d) Y)
  natural_right {X Y Y'} h g := cone_ext fun d => by
    change C.Hom X (F.obj I.init Y) at h
    change C.comp (C.comp h (F.mapC I.init g)) (F.mapD (I.toObj d) Y') =
      C.comp (C.comp h (F.mapD (I.toObj d) Y)) (F.mapC d g)
    erw [C.comp_assoc, F.interchange, ← C.comp_assoc]

def initColimit {D : SmallCat} (I : InitialObj D) {C : Cat} (G : OpDiagramFunctor D C) :
    ColimitData G where
  colimG := G.eval I.init
  univ X Y := {
    toFun := fun h => {
      leg := fun d => C.comp (G.mapD (I.toObj d) X) h
      comm := fun {d d'} α => by
        change C.Hom (G.obj I.init X) Y at h
        erw [← C.comp_assoc, ← G.mapD_comp, I.unique d' (D.comp (I.toObj d) α)] }
    invFun := fun ψ => ψ.leg I.init
    left_inv := fun h => by
      change C.Hom (G.obj I.init X) Y at h
      change C.comp (G.mapD (I.toObj I.init) X) h = h
      erw [← I.unique I.init (D.id I.init), G.mapD_id, C.id_comp]
    right_inv := fun ψ => cocone_ext fun d => ψ.comm (I.toObj d) }
  natural_left {X' X Y} f h := cocone_ext fun d => by
    change C.Hom (G.obj I.init X) Y at h
    change C.comp (G.mapD (I.toObj d) X') (C.comp (G.mapC I.init f) h) =
      C.comp (G.mapC d f) (C.comp (G.mapD (I.toObj d) X) h)
    erw [← C.comp_assoc, G.interchange, C.comp_assoc]
  natural_right {X Y Y'} h g := cocone_ext fun d => (C.comp_assoc (G.mapD (I.toObj d) X) h g).symm

def arrowInit : InitialObj arrowCat where
  init := false
  toObj := fun _ => ⟨Or.inl rfl⟩
  unique := fun _ _ => rfl

def arrowExpAdj : AdjDiagram arrowCat typeCat where
  F := {
    obj := fun _ X => Bool → X
    mapD := fun _ _ x => x
    mapC := fun _ {_ _} f g b => f (g b)
    mapD_id := fun _ _ => rfl
    mapD_comp := fun _ _ _ => rfl
    mapC_id := fun _ _ => rfl
    mapC_comp := fun _ {_ _ _} _ _ => rfl
    interchange := fun {_ _} _ {_ _} _ => rfl }
  G := {
    obj := fun _ X => Bool × X
    mapD := fun _ _ x => x
    mapC := fun _ {_ _} f p => (p.1, f p.2)
    mapD_id := fun _ _ => rfl
    mapD_comp := fun _ _ _ => rfl
    mapC_id := fun _ _ => rfl
    mapC_comp := fun _ {_ _ _} _ _ => rfl
    interchange := fun {_ _} _ {_ _} _ => rfl }
  adj := fun _ => {
    homEquiv := fun _ _ => {
      toFun := fun k x b => k (b, x)
      invFun := fun k p => k p.2 p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    natural_left := fun _ _ => rfl
    natural_right := fun _ _ => rfl }
  mate := fun _ _ _ _ => rfl

theorem not_bij_boolFun_bool : ¬Nonempty (Bijection (Bool → Bool) Bool) := by
  rintro ⟨e⟩
  let f₀ : Bool → Bool := fun _ => false
  let f₁ : Bool → Bool := fun _ => true
  let f₂ : Bool → Bool := id
  have h₀₁ : e.toFun f₀ ≠ e.toFun f₁ :=
    fun h => Bool.false_ne_true (congrFun (toFun_inj e h) false)
  have h₀₂ : e.toFun f₀ ≠ e.toFun f₂ :=
    fun h => Bool.false_ne_true (congrFun (toFun_inj e h) true)
  have h₁₂ : e.toFun f₁ ≠ e.toFun f₂ :=
    fun h => Bool.false_ne_true (congrFun (toFun_inj e h) false).symm
  cases h₀ : e.toFun f₀ <;> cases h₁ : e.toFun f₁ <;> cases h₂ : e.toFun f₂ <;>
    first
    | exact h₀₁ (h₀.trans h₁.symm)
    | exact h₀₂ (h₀.trans h₂.symm)
    | exact h₁₂ (h₁.trans h₂.symm)

theorem not_bij_boolFun_unit : ¬Nonempty (Bijection (Bool → Bool) Unit) := by
  rintro ⟨e⟩
  have h : e.toFun (fun _ => false) = e.toFun (fun _ => true) := Subsingleton.elim _ _
  exact Bool.false_ne_true (congrFun (toFun_inj e h) false)

theorem noBackward (α : arrowCat.Hom true false) : False := by
  rcases α.down with h | h
  · exact Bool.false_ne_true h.symm
  · exact Bool.false_ne_true h

def arrowCounterF : DiagramFunctor arrowCat typeCat where
  obj := fun d X => match d with | false => X | true => Unit
  mapD := fun {a b} α X => by
    cases a <;> cases b
    · exact id
    · exact fun _ => ()
    · exact False.elim (noBackward α)
    · exact id
  mapC := fun d {_ _} f => match d with | false => f | true => id
  mapD_id := fun d _ => by cases d <;> rfl
  mapD_comp := fun {a b c} α β _ => by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact False.elim (noBackward α) | exact False.elim (noBackward β)
  mapC_id := fun d _ => by cases d <;> rfl
  mapC_comp := fun d {_ _ _} _ _ => by cases d <;> rfl
  interchange := fun {d d'} α {_ _} _ => by
    cases d <;> cases d' <;> first | rfl | exact False.elim (noBackward α)

def arrowCounterG : OpDiagramFunctor arrowCat typeCat where
  obj := fun _ X => X
  mapD := fun _ _ x => x
  mapC := fun _ {_ _} f => f
  mapD_id := fun _ _ => rfl
  mapD_comp := fun _ _ _ => rfl
  mapC_id := fun _ _ => rfl
  mapC_comp := fun _ {_ _ _} _ _ => rfl
  interchange := fun {_ _} _ {_ _} _ => rfl

def arrowCounterInitAdj :
    Adjunction (arrowCounterG.eval arrowInit.init) (arrowCounterF.eval arrowInit.init) where
  homEquiv _ _ := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  natural_left := fun _ _ => rfl
  natural_right := fun _ _ => rfl

theorem arrowCounter_not_adj_true :
    ¬Nonempty (Adjunction (arrowCounterG.eval true) (arrowCounterF.eval true)) := by
  rintro ⟨A⟩
  let e : Bijection (Unit → Bool) (Unit → Unit) := A.homEquiv Unit Bool
  have h : e.toFun (fun _ => false) = e.toFun (fun _ => true) :=
    funext fun _ => Subsingleton.elim _ _
  exact Bool.false_ne_true (congrFun (toFun_inj e h) ())

def spanCone (P : PointedCat) (X Y : P.cat.Obj) : Cone (pointedSpanF P) X Y where
  leg := fun d => match d with
    | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)
    | SpanObj.left => P.toZero X
    | SpanObj.right => P.toZero X
  comm := fun {d d'} α => by
    cases α with
    | id _ => cases d <;> exact P.cat.comp_id _
    | leftToCenter => rfl
    | rightToCenter => rfl

theorem spanCone_subsingleton (P : PointedCat) (X Y : P.cat.Obj)
    (θ₁ θ₂ : Cone (pointedSpanF P) X Y) : θ₁ = θ₂ := by
  apply cone_ext
  intro d
  cases d with
  | left => exact (P.toZero_unique X _).trans (P.toZero_unique X _).symm
  | right => exact (P.toZero_unique X _).trans (P.toZero_unique X _).symm
  | center =>
    have h : θ₁.leg SpanObj.left = θ₂.leg SpanObj.left :=
      (P.toZero_unique X _).trans (P.toZero_unique X _).symm
    exact (θ₁.comm SpanHom.leftToCenter).symm.trans
      ((congrArg (fun k : P.cat.Hom X P.zero => P.cat.comp k (P.fromZero Y)) h).trans
        (θ₂.comm SpanHom.leftToCenter))

def spanCocone (P : PointedCat) (X Y : P.cat.Obj) : Cocone (pointedSpanG P) X Y where
  leg := fun d => match d with
    | SpanObj.center => P.cat.comp (P.toZero X) (P.fromZero Y)
    | SpanObj.left => P.fromZero Y
    | SpanObj.right => P.fromZero Y
  comm := fun {d d'} α => by
    cases α with
    | id _ => cases d <;> exact P.cat.id_comp _
    | leftToCenter => rfl
    | rightToCenter => rfl

theorem spanCocone_subsingleton (P : PointedCat) (X Y : P.cat.Obj)
    (ψ₁ ψ₂ : Cocone (pointedSpanG P) X Y) : ψ₁ = ψ₂ := by
  apply cocone_ext
  intro d
  cases d with
  | left => exact (P.fromZero_unique Y _).trans (P.fromZero_unique Y _).symm
  | right => exact (P.fromZero_unique Y _).trans (P.fromZero_unique Y _).symm
  | center =>
    have h : ψ₁.leg SpanObj.left = ψ₂.leg SpanObj.left :=
      (P.fromZero_unique Y _).trans (P.fromZero_unique Y _).symm
    exact (ψ₁.comm SpanHom.leftToCenter).symm.trans
      ((congrArg (fun k : P.cat.Hom P.zero Y => P.cat.comp (P.toZero X) k) h).trans
        (ψ₂.comm SpanHom.leftToCenter))

def spanStar (P : PointedCat) : StarEquiv (pointedSpanF P) (pointedSpanG P) where
  equiv X Y := {
    toFun := fun _ => spanCone P X Y
    invFun := fun _ => spanCocone P X Y
    left_inv := fun _ => spanCocone_subsingleton P X Y _ _
    right_inv := fun _ => spanCone_subsingleton P X Y _ _ }
  natural_left := fun _ _ => spanCone_subsingleton P _ _ _ _
  natural_right := fun _ _ => spanCone_subsingleton P _ _ _ _

def discreteStar (C : Cat) : StarEquiv (discreteDiagF C) (discreteDiagG C) where
  equiv X Y := {
    toFun := fun ψ => ⟨ψ.leg, fun {d d'} α => by
      change PLift (d = d') at α
      rcases α with ⟨rfl⟩
      exact C.comp_id _⟩
    invFun := fun θ => ⟨θ.leg, fun {d d'} α => by
      change PLift (d = d') at α
      rcases α with ⟨rfl⟩
      exact C.id_comp _⟩
    left_inv := fun _ => cocone_ext fun _ => rfl
    right_inv := fun _ => cone_ext fun _ => rfl }
  natural_left := fun _ _ => cone_ext fun _ => rfl
  natural_right := fun _ _ => cone_ext fun _ => rfl

def coconeZeroUnique (P : PointedCat) {D : SmallCat} (G : OpDiagramFunctor D P.cat)
    (X : P.cat.Obj) : Cocone G X P.zero where
  leg := fun d => P.toZero (G.obj d X)
  comm := fun _ => P.toZero_unique _ _

theorem coconeZero_eq (P : PointedCat) {D : SmallCat} (G : OpDiagramFunctor D P.cat)
    (X : P.cat.Obj) (ψ : Cocone G X P.zero) : ψ = coconeZeroUnique P G X :=
  cocone_ext fun d => P.toZero_unique (G.obj d X) (ψ.leg d)

def coneZeroUnique (P : PointedCat) {D : SmallCat} (F : DiagramFunctor D P.cat)
    (Y : P.cat.Obj) : Cone F P.zero Y where
  leg := fun d => P.fromZero (F.obj d Y)
  comm := fun _ => P.fromZero_unique _ _

theorem coneZero_eq (P : PointedCat) {D : SmallCat} (F : DiagramFunctor D P.cat)
    (Y : P.cat.Obj) (θ : Cone F P.zero Y) : θ = coneZeroUnique P F Y :=
  cone_ext fun d => P.fromZero_unique (F.obj d Y) (θ.leg d)

end OMA.MO514550Aux

open OMA.S_mo_514550 OMA.MO514550Aux in
theorem OMA.solution : type_of% @OMA.S_mo_514550.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro D C F G L K
    exact ⟨fun ⟨E⟩ => ⟨adjOfStar L K E⟩, fun ⟨A⟩ => ⟨starOfAdj L K A⟩⟩
  · intro D C A
    exact ⟨starOfAdjDiagram A⟩
  · intro D C F Gobj adj
    exact ⟨mateMapD F Gobj adj,
      mateMapD_id F Gobj adj,
      mateMapD_comp F Gobj adj,
      mateMapD_interchange F Gobj adj,
      mateMapD_mate F Gobj adj,
      fun mapD' hm' => mateMapD_unique F Gobj adj mapD' hm'⟩
  · intro D I C F G
    exact ⟨fun ⟨E⟩ => ⟨adjOfStar (initLimit I F) (initColimit I G) E⟩,
      fun ⟨A⟩ => ⟨starOfAdj (initLimit I F) (initColimit I G) A⟩⟩
  · exact ⟨arrowExpAdj, ⟨Bool, not_bij_boolFun_bool, not_bij_boolFun_unit⟩,
      ⟨starOfAdjDiagram arrowExpAdj⟩⟩
  · exact ⟨arrowCounterF, arrowCounterG,
      ⟨starOfAdj (initLimit arrowInit arrowCounterF)
        (initColimit arrowInit arrowCounterG) arrowCounterInitAdj⟩,
      arrowCounter_not_adj_true⟩
  · intro P
    exact ⟨spanStar P⟩
  · intro C
    exact ⟨discreteStar C⟩
  · intro P D F G ⟨E⟩
    constructor
    · intro X
      let e := E.equiv X P.zero
      refine ⟨⟨e.toFun (coconeZeroUnique P G X)⟩, fun θ₁ θ₂ => ?_⟩
      have h := (coconeZero_eq P G X (e.invFun θ₁)).trans
        (coconeZero_eq P G X (e.invFun θ₂)).symm
      exact (e.right_inv θ₁).symm.trans ((congrArg e.toFun h).trans (e.right_inv θ₂))
    · intro Y
      let e := E.equiv P.zero Y
      refine ⟨⟨e.invFun (coneZeroUnique P F Y)⟩, fun ψ₁ ψ₂ => ?_⟩
      have h := (coneZero_eq P F Y (e.toFun ψ₁)).trans (coneZero_eq P F Y (e.toFun ψ₂)).symm
      exact toFun_inj e h
