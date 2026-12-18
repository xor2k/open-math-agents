import OMAStatements.S_mo_436458

open OMA.S_mo_436458
namespace Aux436
noncomputable section

variable {C D : Cat} {a b c : C.Obj}

structure Rev (f : C.Hom a b) where
  g : C.Hom b a
  fg : C.comp f g = C.id a
  gf : C.comp g f = C.id b

def revMap (U : Functor C D) {f : C.Hom a b} (r : Rev f) : Rev (U.map f) where
  g := U.map r.g
  fg := by rw [← U.map_comp, r.fg, U.map_id]
  gf := by rw [← U.map_comp, r.gf, U.map_id]

lemma cart (p : Functor C D) {f : C.Hom a b} (r : Rev f) : IsCoCart p f := by
  intro z h k hk
  refine ⟨C.comp r.g k, ?_, ?_, ?_⟩
  · rw [← C.comp_assoc, r.fg, C.id_comp]
  · rw [p.map_comp, hk, ← D.comp_assoc, ← p.map_comp, r.gf, p.map_id, D.id_comp]
  · intro u hu _
    rw [← hu, ← C.comp_assoc, r.gf, C.id_comp]

variable {S : Groupoid}

def rev (p : Functor C S.toCat) {f : C.Hom a b} (hf : IsCoCart p f) : Rev f := by
  let H := hf (S.inv (p.map f)) (C.id a) (by rw [p.map_id, S.comp_inv])
  let g := Classical.choose H
  obtain ⟨h,k,_⟩ := Classical.choose_spec H
  refine ⟨g,h,?_⟩
  obtain ⟨u,_,_,hu⟩ := hf (S.id (p.obj b)) f (S.comp_id _).symm
  exact (hu _ (by rw [← C.comp_assoc, show C.comp f g = _ from h, C.id_comp])
    (by rw [p.map_comp, show p.map g = _ from k, S.inv_comp])).trans
    (hu _ (C.comp_id _) (p.map_id _)).symm

lemma cc {x y z : C.Obj} (i : a = x) (j : b = y) (k : c = z)
    (f : C.Hom a b) (g : C.Hom b c) :
    homCast i k (C.comp f g) = C.comp (homCast i j f) (homCast j k g) := by
  cases i; cases j; cases k; rfl

lemma ci {x : C.Obj} (i : a = x) :
    homCast i i (C.id a) = C.id x := by cases i; rfl

lemma ct {x y z w : C.Obj} (i : a = x) (j : b = y) (k : x = z) (l : y = w)
    (f : C.Hom a b) :
    homCast (i.trans k) (j.trans l) f = homCast k l (homCast i j f) := by
  cases i; cases j; cases k; cases l; rfl

def base (C : Cat) : CoCartFib C where
  E := C
  proj := Functor.idCat C
  liftObj := fun _ {t} _ => t
  liftProj := fun _ {_} _ => rfl
  liftHom := fun _ {_} f => f
  liftMap := fun _ {_} _ => rfl
  liftCoCart := by
    intro x t f z h g e
    exact ⟨h,e.symm,rfl,fun _ _ k => k⟩

lemma fail (E B : Cat) (p : Functor E B) (n : Nat) (hn : 1 ≤ n)
    (σ : Functor (SimplexCat n) B)
    (h : ∃ x, p.obj x = σ.obj ⟨1, Nat.succ_le_succ hn⟩) :
    ¬ ∃ e : CatEquiv (FiberCat p (σ.obj (finZero n))) (PullbackCat p σ),
      e.toFun = fiberInclSimplex p σ := by
  obtain ⟨x,hx⟩ := h
  rintro ⟨e,he⟩
  let v : PullbackObj p σ := ⟨⟨1, Nat.succ_le_succ hn⟩,x,hx⟩
  have f : PullbackHom v (e.toFun.obj (e.invFun.obj v)) := e.counitIso.inv.app v
  rw [he] at f
  exact Nat.not_succ_le_zero 0 f.fb.down

lemma extend (S : Groupoid) (n : Nat) (σ : Functor (SimplexCat n) S.toCat) :
    ∃ τ : Functor (IndiscreteGrpd n).toCat S.toCat, Functor.compCat (simplexToJ n) τ = σ := by
  let u (i : Fin (n+1)) : (SimplexCat n).Hom (finZero n) i := ⟨Nat.zero_le _⟩
  let t (i : Fin (n+1)) := σ.map (u i)
  let τ : Functor (IndiscreteGrpd n).toCat S.toCat :=
    { obj := σ.obj
      map := fun {i j} _ => S.comp (S.inv (t i)) (t j)
      map_id := fun i => S.inv_comp _
      map_comp := by
        intro i j k f g
        rw [S.comp_assoc, ← S.comp_assoc (t j), S.comp_inv, S.id_comp] }
  refine ⟨τ,?_⟩
  have h : (fun (i j) (_ : (SimplexCat n).Hom i j) => S.comp (S.inv (t i)) (t j)) =
      @σ.map := by
    funext i j f
    have e : t j = S.comp (t i) (σ.map f) := σ.map_comp (u i) f
    rw [e, ← S.comp_assoc, S.inv_comp, S.id_comp]
  have extF : ∀ (o : (SimplexCat n).Obj → S.Obj) (m m' : ∀ {i j}, (SimplexCat n).Hom i j → S.Hom (o i) (o j))
      (a b c d), @m = @m' → (OMA.S_mo_436458.Functor.mk (C := SimplexCat n) (D := S.toCat) o m a b) = ⟨o,m',c,d⟩ := by
    intro o m m' a b c d e; cases e; rfl
  exact extF σ.obj (Functor.compCat (simplexToJ n) τ).map σ.map (Functor.compCat (simplexToJ n) τ).map_id (Functor.compCat (simplexToJ n) τ).map_comp σ.map_id σ.map_comp h

def iso {F G : Functor C D} (h : NatTrans F G) (r : ∀ x, Rev (h.app x)) :
    NatIso F G where
  hom := h
  inv := {
    app := fun x => (r x).g
    naturality := by
      intro x y f
      rw [← D.id_comp (G.map f), ← (r x).gf, D.comp_assoc _ _ (G.map f), ← h.naturality,
        D.comp_assoc, D.comp_assoc, (r y).fg, D.comp_id] }
  hom_inv := fun x => (r x).fg
  inv_hom := fun x => (r x).gf

section J
variable (P : CoCartFib S.toCat) {n : Nat} (τ : Functor (IndiscreteGrpd n).toCat S.toCat)

lemma pe {x y : PullbackObj P.proj τ} {f g : PullbackHom x y} (h : f.fx = g.fx) :
    f = g := by
  cases f; cases g; cases h; rfl

lemma fe {s : S.Obj} {x y : FiberObj P.proj s} {f g : FiberHom x y} (h : f.fx = g.fx) :
    f = g := by
  cases f; cases g; cases h; rfl

lemma move (x : PullbackObj P.proj τ) :
    ∃ y : FiberObj P.proj (τ.obj (finZero n)),
      ∃ f : PullbackHom x ((fiberInclJ P.proj τ).obj y), Nonempty (Rev (C := PullbackCat P.proj τ) f) := by
  let z := finZero n
  let k := τ.map (X := x.b) (Y := z) PUnit.unit
  let l := τ.map (X := z) (Y := x.b) PUnit.unit
  let a := homCast x.eq.symm rfl k
  let y : FiberObj P.proj (τ.obj z) := ⟨P.liftObj x.x a, P.liftProj x.x a⟩
  let f := P.liftHom x.x a
  have hf : homCast x.eq y.eq (P.proj.map f) = k := by
    rw [ct rfl y.eq x.eq rfl, P.liftMap]
    exact (by intro b c e m; cases e; rfl :
      ∀ (b c : S.Obj) (e : b = c) (m : S.Hom c (τ.obj z)),
        homCast e rfl (homCast e.symm rfl m) = m) _ _ x.eq k
  let r := rev P.proj (P.liftCoCart x.x a)
  have hg : homCast y.eq x.eq (P.proj.map r.g) = l := by
    have H : S.comp k (homCast y.eq x.eq (P.proj.map r.g)) = S.id _ := by
      rw [← hf, ← cc, ← P.proj.map_comp, r.fg, P.proj.map_id, ci]
    have L : S.comp l k = S.id _ := (τ.map_comp (X := z) (Y := x.b) (Z := z)
      PUnit.unit PUnit.unit).symm.trans (τ.map_id z)
    rw [← S.id_comp (homCast _ _ _), ← L, S.comp_assoc, H, S.comp_id]
  refine ⟨y,⟨PUnit.unit,f,hf⟩,⟨⟨⟨PUnit.unit,r.g,hg⟩,?_,?_⟩⟩⟩
  · apply pe P τ; exact r.fg
  · apply pe P τ; exact r.gf

set_option maxHeartbeats 1500000 in
lemma equivJ :
    ∃ e : CatEquiv (FiberCat P.proj (τ.obj (finZero n))) (PullbackCat P.proj τ),
      e.toFun = fiberInclJ P.proj τ := by
  let A := FiberCat P.proj (τ.obj (finZero n))
  let B := PullbackCat P.proj τ
  let I := fiberInclJ P.proj τ
  let o (x : B.Obj) := (move P τ x).choose
  let h (x : B.Obj) : B.Hom x (I.obj (o x)) := (move P τ x).choose_spec.choose
  let r (x : B.Obj) : Rev (h x) := Classical.choice (move P τ x).choose_spec.choose_spec
  let d {x y : A.Obj} (f : B.Hom (I.obj x) (I.obj y)) : A.Hom x y :=
    ⟨f.fx, f.comm.trans (τ.map_id (finZero n))⟩
  have di {x y : A.Obj} (f : B.Hom (I.obj x) (I.obj y)) : I.map (d f) = f := rfl
  have ii {x y : A.Obj} {f g : A.Hom x y} (e : I.map f = I.map g) : f = g :=
    fe P (congrArg (fun t : PullbackHom (I.obj x) (I.obj y) => t.fx) e)
  let R : Functor B A := {
    obj := o
    map := fun {x y} f => d (B.comp (r x).g (B.comp f (h y)))
    map_id := by
      intro x
      apply ii
      erw [di, I.map_id, B.id_comp, (r x).gf]
    map_comp := by
      intro x y z f g
      apply ii
      erw [di, I.map_comp, di, di, B.comp_assoc, B.comp_assoc,
        B.comp_assoc f, ← B.comp_assoc (h y), (r y).fg, B.id_comp] }
  have m {x y : B.Obj} (f : B.Hom x y) :
      I.map (R.map f) = B.comp (r x).g (B.comp f (h y)) := rfl
  let u : NatTrans (Functor.idCat A) (Functor.compCat I R) := {
    app := fun x => d (h (I.obj x))
    naturality := by
      intro x y f
      apply ii
      change I.map (A.comp f (d _)) = I.map (A.comp (d _) (R.map (I.map f)))
      erw [I.map_comp, I.map_comp, di, di, m, ← B.comp_assoc, (r _).fg, B.id_comp] }
  let v : NatTrans (Functor.compCat R I) (Functor.idCat B) := {
    app := fun x => (r x).g
    naturality := by
      intro x y f
      change B.comp (I.map (R.map f)) _ = B.comp _ f
      erw [m, B.comp_assoc, B.comp_assoc, (r y).fg, B.comp_id] }
  refine ⟨⟨I,R,iso u ?_,iso v (fun x => ⟨h x,(r x).gf,(r x).fg⟩)⟩,rfl⟩
  intro x
  refine ⟨d (r (I.obj x)).g,?_,?_⟩
  · apply ii
    erw [I.map_comp, I.map_id]
    exact (r _).fg
  · apply ii
    erw [I.map_comp, I.map_id]
    exact (r _).gf
end J

def Univ (U : Functor C D) {x : D.Obj} {y : C.Obj} (e : D.Hom x (U.obj y)) :=
  ∀ (z : C.Obj) (f : D.Hom x (U.obj z)), ∃ g : C.Hom y z,
    D.comp e (U.map g) = f ∧ ∀ k, D.comp e (U.map k) = f → k = g

lemma localU {F : Functor D C} {U : Functor C D} (A : Adjunction F U) (x : D.Obj) :
    Univ U (y := F.obj x) (A.unit.app x) := by
  intro z f
  refine ⟨C.comp (F.map f) (A.counit.app z),?_,?_⟩
  · have h : D.comp f (A.unit.app (U.obj z)) = D.comp (A.unit.app x) (U.map (F.map f)) :=
      A.unit.naturality f
    erw [U.map_comp, ← D.comp_assoc, ← h, D.comp_assoc, A.right_triangle, D.comp_id]
  · intro k hk
    have h : C.comp (F.map (U.map k)) (A.counit.app z) = C.comp (A.counit.app (F.obj x)) k :=
      A.counit.naturality k
    erw [← hk, F.map_comp, C.comp_assoc, h, ← C.comp_assoc, A.left_triangle, C.id_comp]

section Global
variable {P Q : CoCartFib S.toCat} (U : CoCartFunctor P Q)
  {x : Q.E.Obj} {y : P.E.Obj} (i : P.proj.obj y = Q.proj.obj x)
  (e : Q.E.Hom x (U.functor.obj y))

lemma project (he : homCast rfl ((U.overObj y).trans i) (Q.proj.map e) = S.id _)
    {z : P.E.Obj} {t : S.Obj} (j : P.proj.obj z = t) (k : P.E.Hom y z) :
    homCast rfl ((U.overObj z).trans j) (Q.proj.map (Q.E.comp e (U.functor.map k))) =
    homCast i j (P.proj.map k) := by
  rw [Q.proj.map_comp, cc rfl ((U.overObj y).trans i), he, S.id_comp,
    ct (U.overObj y) (U.overObj z) i j, U.overMap]

lemma globalU (he : homCast rfl ((U.overObj y).trans i) (Q.proj.map e) = S.id _)
    (hu : Univ (fiberFunctor U (Q.proj.obj x)) (x := ⟨x,rfl⟩) (y := ⟨y,i⟩) ⟨e,he⟩) :
    Univ U.functor (y := y) e := by
  intro z f
  let a := homCast rfl (U.overObj z) (Q.proj.map f)
  let w := P.liftObj z (S.inv a)
  let j : P.proj.obj w = Q.proj.obj x := P.liftProj z (S.inv a)
  let l := P.liftHom z (S.inv a)
  let r := rev P.proj (P.liftCoCart z (S.inv a))
  have hl : homCast rfl j (P.proj.map l) = S.inv a := P.liftMap _ _
  have hv : homCast rfl ((U.overObj w).trans j)
      (Q.proj.map (Q.E.comp f (U.functor.map l))) = S.id (Q.proj.obj x) := by
    rw [Q.proj.map_comp, cc rfl (U.overObj z), ct (U.overObj z) (U.overObj w) rfl j,
      U.overMap, hl]
    exact S.comp_inv a
  obtain ⟨g,hg,huniq⟩ := hu ⟨w,j⟩ ⟨_,hv⟩
  have H : Q.E.comp e (U.functor.map g.fx) = Q.E.comp f (U.functor.map l) :=
    congrArg (fun m : FiberHom (p := Q.proj) (s := Q.proj.obj x)
      ⟨x,rfl⟩ ⟨U.functor.obj w,(U.overObj w).trans j⟩ => m.fx) hg
  refine ⟨P.E.comp g.fx r.g,?_,?_⟩
  · rw [U.functor.map_comp, ← Q.E.comp_assoc, H, Q.E.comp_assoc, ← U.functor.map_comp,
      r.fg, U.functor.map_id, Q.E.comp_id]
  · intro k hk
    have hk' : Q.E.comp e (U.functor.map (P.E.comp k l)) = Q.E.comp f (U.functor.map l) := by
      rw [U.functor.map_comp, ← Q.E.comp_assoc, hk]
    have v : homCast i j (P.proj.map (P.E.comp k l)) = S.id _ := by
      rw [← project U i e he j, hk', hv]
    have b := huniq ⟨_,v⟩ (fe Q hk')
    have d : P.E.comp k l = g.fx := congrArg (fun m : FiberHom (p := P.proj)
      (s := Q.proj.obj x) ⟨y,i⟩ ⟨w,j⟩ => m.fx) b
    rw [← d, P.E.comp_assoc, r.fg, P.E.comp_id]

set_option maxHeartbeats 1500000 in
lemma assemble (o : Q.E.Obj → P.E.Obj) (j : ∀ d, P.proj.obj (o d) = Q.proj.obj d)
    (u : ∀ d, Q.E.Hom d (U.functor.obj (o d)))
    (v : ∀ d, homCast rfl ((U.overObj (o d)).trans (j d)) (Q.proj.map (u d)) = S.id _)
    (h : ∀ d, Univ U.functor (y := o d) (u d)) :
    ∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U) := by
  let A := P.E
  let B := Q.E
  let G := U.functor
  let t {d : B.Obj} {z : A.Obj} (f : B.Hom d (G.obj z)) := (h d z f).choose
  have ht {d : B.Obj} {z : A.Obj} (f : B.Hom d (G.obj z)) :
      B.comp (u d) (G.map (t f)) = f := (h d z f).choose_spec.1
  have eq {d : B.Obj} {z : A.Obj} {f g : A.Hom (o d) z}
      (w : B.comp (u d) (G.map f) = B.comp (u d) (G.map g)) : f = g :=
    ((h d z _).choose_spec.2 f w).trans ((h d z _).choose_spec.2 g rfl).symm
  let m {d b : B.Obj} (f : B.Hom d b) := t (z := o b) (B.comp f (u b))
  have hm {d b : B.Obj} (f : B.Hom d b) :
      B.comp (u d) (G.map (m f)) = B.comp f (u b) := ht _
  let F : Functor B A := {
    obj := o
    map := m
    map_id := by
      intro d
      apply eq
      erw [hm, G.map_id, B.comp_id, B.id_comp]
    map_comp := by
      intro d b c f g
      apply eq
      erw [hm, G.map_comp, ← B.comp_assoc, hm, B.comp_assoc, B.comp_assoc, hm] }
  let L : CoCartFunctor Q P := {
    functor := F
    overObj := j
    overMap := by
      intro d b f
      change homCast (j d) (j b) (P.proj.map (m f)) = _
      erw [← project U (j d) _ (v d) (j b), hm, Q.proj.map_comp, cc rfl rfl,
        v b, S.comp_id]
      rfl
    presCoCart := fun f hf => cart P.proj (revMap F (rev Q.proj hf)) }
  let coun (z : A.Obj) := t (z := z) (B.id (G.obj z))
  have hc (z : A.Obj) : B.comp (u (G.obj z)) (G.map (coun z)) = B.id _ := ht _
  let adj : Adjunction F G := {
    unit := ⟨u,fun f => (hm f).symm⟩
    counit := ⟨coun,by
      intro x y f
      change A.comp (m (G.map f)) (coun y) = A.comp (coun x) f
      apply eq
      erw [G.map_comp, G.map_comp, ← B.comp_assoc, hm, B.comp_assoc, hc, B.comp_id,
        ← B.comp_assoc, hc, B.id_comp]⟩
    left_triangle := by
      intro d
      change A.comp (m (u d)) (coun (o d)) = A.id (o d)
      apply eq
      erw [G.map_comp, ← B.comp_assoc, hm, B.comp_assoc, hc, G.map_id]
    right_triangle := hc }
  refine ⟨L,⟨⟨adj,v,?_⟩⟩⟩
  intro z
  have H := project U (j (G.obj z)) _ (v (G.obj z)) (U.overObj z).symm (coun z)
  erw [hc, Q.proj.map_id] at H
  change homCast ((j (G.obj z)).trans (U.overObj z)) rfl (P.proj.map (coun z)) = _
  rw [ct (j (G.obj z)) (U.overObj z).symm (U.overObj z) (U.overObj z), ← H]
  exact ci (U.overObj z)

lemma relative (Fs : ∀ s : S.Obj, Functor (FiberCat Q.proj s) (FiberCat P.proj s))
    (H : ∀ s, Adjunction (Fs s) (fiberFunctor U s)) :
    ∃ F : CoCartFunctor Q P, Nonempty (RelAdjunction F U) := by
  let w (d : Q.E.Obj) : FiberObj Q.proj (Q.proj.obj d) := ⟨d,rfl⟩
  let b (d : Q.E.Obj) := (Fs _).obj (w d)
  let a (d : Q.E.Obj) := (H _).unit.app (w d)
  exact assemble U (fun d => (b d).x) (fun d => (b d).eq) (fun d => (a d).fx)
    (fun d => (a d).comm) (fun d => globalU U (b d).eq (a d).fx (a d).comm
      (localU (H _) (w d)))
end Global

lemma se {B : Cat} {P : CoCartFib B} {x y : SectionObj P} {f g : SectionHom x y}
    (h : ∀ s, f.nt.app s = g.nt.app s) : f = g := by
  rcases f with ⟨⟨a,b⟩,c⟩
  rcases g with ⟨⟨d,e⟩,k⟩
  have H : a = d := funext h
  cases H
  rfl

set_option maxHeartbeats 1000000 in
def sections {B : Cat} {P Q : CoCartFib B} {F : CoCartFunctor Q P} {U : CoCartFunctor P Q}
    (A : RelAdjunction F U) : Adjunction (sectionPostcomp F) (sectionPostcomp U) where
  unit := {
    app := fun x => {
      nt := {
        app := fun s => A.adj.unit.app (x.sec.obj s)
        naturality := fun f => A.adj.unit.naturality (x.sec.map f) }
      vert := by
        intro s
        exact (ct rfl ((U.overObj _).trans (F.overObj (x.sec.obj s))) (x.overObj s)
          (x.overObj s) (Q.proj.map (A.adj.unit.app (x.sec.obj s)))).trans
            ((congrArg (homCast (x.overObj s) (x.overObj s)) (A.unit_vert _)).trans (ci _)) }
    naturality := fun f => se (fun s => A.adj.unit.naturality (f.nt.app s)) }
  counit := {
    app := fun x => {
      nt := {
        app := fun s => A.adj.counit.app (x.sec.obj s)
        naturality := fun f => A.adj.counit.naturality (x.sec.map f) }
      vert := by
        intro s
        exact (ct ((F.overObj _).trans (U.overObj (x.sec.obj s))) rfl (x.overObj s)
          (x.overObj s) (P.proj.map (A.adj.counit.app (x.sec.obj s)))).trans
            ((congrArg (homCast (x.overObj s) (x.overObj s)) (A.counit_vert _)).trans (ci _)) }
    naturality := fun f => se (fun s => A.adj.counit.naturality (f.nt.app s)) }
  left_triangle := fun x => se (fun s => A.adj.left_triangle (x.sec.obj s))
  right_triangle := fun x => se (fun s => A.adj.right_triangle (x.sec.obj s))

abbrev T := SimplexCat 1

def fork : Cat where
  Obj := Option (Fin 2)
  Hom := fun a b => PLift (a = b ∨ b = none)
  id := fun _ => ⟨Or.inl rfl⟩
  comp := fun f g => ⟨by
    rcases g.down with e|e
    · subst e; exact f.down
    · exact Or.inr e⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

def val : Option (Fin 2) → Fin 2
  | none => 1
  | some i => i

lemma last (s : Fin 2) : s.val ≤ (1 : Fin 2).val := Nat.le_of_lt_succ s.isLt

def p : Functor fork T where
  obj := val
  map := fun {x y} f => ⟨by
    rcases f.down with h|h
    · subst y; exact Nat.le_refl _
    · change (val x).val ≤ (val y).val
      rw [h]; exact last _⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

lemma lifts (x : fork.Obj) (t : T.Obj) (f : T.Hom (p.obj x) t) :
    ∃ y : fork.Obj, ∃ i : p.obj y = t, ∃ l : fork.Hom x y,
      homCast rfl i (p.map l) = f ∧ IsCoCart p l := by
  by_cases e : p.obj x = t
  · subst t
    refine ⟨x,rfl,fork.id x,rfl,?_⟩
    intro z h g _
    exact ⟨g,rfl,rfl,fun _ k _ => k⟩
  have ht : (1 : Fin 2) = t := by
    change Fin 2 at t
    have H : (val x).val ≤ t.val := f.down
    change val x ≠ t at e
    apply Fin.ext
    have N : (val x).val ≠ t.val := fun a => e (Fin.ext a)
    have L := last t
    exact Nat.le_antisymm (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_le_of_ne H N))) L
  subst t
  refine ⟨none,rfl,⟨Or.inr rfl⟩,rfl,?_⟩
  intro z h g _
  have hz : z = none := by
    rcases g.down with a|a
    · subst z
      exact False.elim (e (Fin.ext (Nat.le_antisymm (last _) h.down)))
    · exact a
  subst z
  exact ⟨fork.id none,rfl,rfl,fun _ _ _ => rfl⟩

def P0 : CoCartFib T where
  E := fork
  proj := p
  liftObj := fun x {t} f => (lifts x t f).choose
  liftProj := fun x {t} f => (lifts x t f).choose_spec.choose
  liftHom := fun x {t} f => (lifts x t f).choose_spec.choose_spec.choose
  liftMap := fun x {t} f => (lifts x t f).choose_spec.choose_spec.choose_spec.1
  liftCoCart := fun x {t} f => (lifts x t f).choose_spec.choose_spec.choose_spec.2

def U0 : CoCartFunctor P0 (base T) where
  functor := p
  overObj := fun _ => rfl
  overMap := fun _ => rfl
  presCoCart := by
    intro x y l _ z h g he
    exact ⟨h,he.symm,rfl,fun _ _ k => k⟩

def initial (s : T.Obj) : FiberObj P0.proj s := ⟨some s,rfl⟩

def arrow (s : T.Obj) (x : FiberObj P0.proj s) : FiberHom (initial s) x := by
  rcases x with ⟨x,rfl⟩
  change Option (Fin 2) at x
  cases x with
  | none => exact ⟨⟨Or.inr rfl⟩,rfl⟩
  | some i => exact ⟨⟨Or.inl rfl⟩,rfl⟩

def left (s : T.Obj) : Functor (FiberCat (base T).proj s) (FiberCat P0.proj s) where
  obj := fun _ => initial s
  map := fun _ => (FiberCat P0.proj s).id _
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def small (s : T.Obj) : Adjunction (left s) (fiberFunctor U0 s) where
  unit := {
    app := fun x => by
      rcases x with ⟨x,rfl⟩
      exact ⟨T.id x,rfl⟩
    naturality := fun _ => rfl }
  counit := {
    app := arrow s
    naturality := fun _ => rfl }
  left_triangle := fun _ => rfl
  right_triangle := fun _ => rfl

lemma impossible : ¬ ∃ F : CoCartFunctor (base T) P0, Nonempty (RelAdjunction F U0) := by
  rintro ⟨F,⟨A⟩⟩
  have H (s : Fin 2) : F.functor.obj s = (some s : Option (Fin 2)) := by
    have g : fork.Hom (F.functor.obj s) (some s) := A.adj.counit.app (some s)
    exact g.down.resolve_right (by intro h; cases h)
  have f : fork.Hom (F.functor.obj (0 : Fin 2)) (F.functor.obj (1 : Fin 2)) :=
    F.functor.map (X := (0 : Fin 2)) (Y := (1 : Fin 2)) ⟨Nat.zero_le _⟩
  rw [H,H] at f
  exact (by decide : ¬ ((some (0 : Fin 2)) = some 1 ∨ some (1 : Fin 2) = none)) f.down

end
end Aux436

open Aux436

theorem OMA.solution : type_of% @OMA.S_mo_436458.main := by
  refine ⟨⟨Aux436.fail,?_⟩,⟨Aux436.extend,fun _ P _ τ => equivJ P τ⟩,?_,
    ⟨P0,base T,U0,fun s => ⟨left s,⟨small s⟩⟩,impossible⟩⟩
  · let B := (IndiscreteGrpd 1).toCat
    have h : ∃ x : (base B).E.Obj, (base B).proj.obj x = (simplexToJ 1).obj ⟨1,by decide⟩ :=
      ⟨(1 : Fin 2),rfl⟩
    exact ⟨IndiscreteGrpd 1,base B,simplexToJ 1,h,
      Aux436.fail _ _ _ 1 (by decide) _ h⟩
  · intro S P Q U Fs H
    obtain ⟨F,⟨A⟩⟩ := relative U Fs H
    exact ⟨⟨F,⟨A⟩⟩,⟨sectionPostcomp F,⟨sections A⟩⟩⟩
