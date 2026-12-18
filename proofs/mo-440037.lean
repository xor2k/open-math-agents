import OMAStatements.S_mo_440037

open OMA.S_mo_440037

namespace MappingProof

variable {G H K : Grpd}

theorem undo {x y z : G.Obj} (f : G.Hom y z) (g : G.Hom x z) :
    G.comp f (G.comp (G.inv f) g) = g := by
  rw [← G.assoc, G.comp_inv, G.id_comp]

theorem undoR {x y z : G.Obj} (g : G.Hom x z) (f : G.Hom x y) :
    G.comp (G.comp g (G.inv f)) f = g := by
  rw [G.assoc, G.inv_comp, G.comp_id]

theorem cancelL {x y z : G.Obj} (f : G.Hom y z) {g h : G.Hom x y}
    (p : G.comp f g = G.comp f h) : g = h := by
  have q := congrArg (G.comp (G.inv f)) p
  simpa only [← G.assoc, G.inv_comp, G.id_comp] using q

theorem cancelR {x y z : G.Obj} (f : G.Hom x y) {g h : G.Hom y z}
    (p : G.comp g f = G.comp h f) : g = h := by
  have q := congrArg (fun k => G.comp k (G.inv f)) p
  simpa only [G.assoc, G.comp_inv, G.comp_id] using q

theorem fiberExt {P : GrpdFunctor G H} {b : H.Obj} {x y : HomotopyFiberObj P b}
    {f g : HomotopyFiberHom x y} (h : f.fe = g.fe) : f = g := by
  cases f; cases g; cases h; rfl

theorem pullExt {P : GrpdFunctor G K} {Q : GrpdFunctor H K}
    {x y : HomotopyPullbackObj P Q} {f g : HomotopyPullbackHom x y}
    (a : f.fa = g.fa) (b : f.fb = g.fb) : f = g := by
  cases f; cases g; dsimp only at a b; subst a; subst b; rfl

def Good (F : GrpdFunctor G H) := ∃ e : GrpdEquiv G H, e.toFun = F

def Full (F : GrpdFunctor G H) :=
  ∀ {x y : G.Obj} (g : H.Hom (F.obj x) (F.obj y)), ∃ f : G.Hom x y, F.map f = g

def Faith (F : GrpdFunctor G H) :=
  ∀ {x y : G.Obj} {f g : G.Hom x y}, F.map f = F.map g → f = g

def Dense (F : GrpdFunctor G H) :=
  ∀ y : H.Obj, ∃ x : G.Obj, Nonempty (H.Hom (F.obj x) y)

theorem splitGood {F : GrpdFunctor G H} (h : Good F) : Full F ∧ Faith F ∧ Dense F := by
  rcases h with ⟨e, rfl⟩
  have hi : Faith e.invFun := by
    intro x y f g p
    have a := e.counitIso.naturality f
    have b := e.counitIso.naturality g
    dsimp only [compGrpdFunctor, idGrpdFunctor] at a b
    rw [p] at a
    exact cancelR (e.counitIso.app x) (a.symm.trans b)
  refine ⟨?_, ?_, fun y => ⟨_, ⟨e.counitIso.app y⟩⟩⟩
  · intro x y g
    let f := G.comp (G.inv (e.unitIso.app y)) (G.comp (e.invFun.map g) (e.unitIso.app x))
    refine ⟨f, hi ?_⟩
    have a := e.unitIso.naturality f
    dsimp only [compGrpdFunctor, idGrpdFunctor, f] at a
    rw [undo] at a
    exact cancelR (e.unitIso.app x) a.symm
  · intro x y f g p
    have a := e.unitIso.naturality f
    have b := e.unitIso.naturality g
    dsimp only [compGrpdFunctor, idGrpdFunctor] at a b
    rw [p] at a
    exact cancelL (e.unitIso.app y) (a.trans b.symm)

theorem build {F : GrpdFunctor G H} (full : Full F) (faith : Faith F) (dense : Dense F) :
    Good F := by
  let o := fun y => Classical.choose (dense y)
  let c : ∀ y, H.Hom (F.obj (o y)) y := fun y => Classical.choice (Classical.choose_spec (dense y))
  let m : {x y : H.Obj} → H.Hom x y → G.Hom (o x) (o y) :=
    fun {x y} g => Classical.choose (full (H.comp (H.inv (c y)) (H.comp g (c x))))
  have nat {x y : H.Obj} (g : H.Hom x y) :
      H.comp (c y) (F.map (m g)) = H.comp g (c x) := by
    unfold m
    rw [Classical.choose_spec (full _), undo]
  let I : GrpdFunctor H G :=
    { obj := o
      map := m
      map_id := fun x => faith (cancelL (c x) (by rw [nat, F.map_id, H.id_comp, H.comp_id]))
      map_comp := fun {x y z} g f => faith (cancelL (c z) (by
        rw [nat, F.map_comp, ← H.assoc (c z), nat, H.assoc, H.assoc, nat])) }
  let u : ∀ x, G.Hom x (o (F.obj x)) :=
    fun x => Classical.choose (full (H.inv (c (F.obj x))))
  have hu (x : G.Obj) : F.map (u x) = H.inv (c (F.obj x)) :=
    Classical.choose_spec (full _)
  refine ⟨⟨F, I, ⟨u, ?_⟩, ⟨c, fun g => nat g⟩⟩, rfl⟩
  intro x y f
  apply faith
  apply cancelL (c (F.obj y))
  dsimp only [idGrpdFunctor, compGrpdFunctor, I]
  rw [F.map_comp, F.map_comp, hu, hu, undo, ← H.assoc, nat,
    H.assoc, H.comp_inv, H.comp_id]

theorem compose {E : GrpdFunctor H K} {F : GrpdFunctor G H}
    (a : Good E) (b : Good F) : Good (compGrpdFunctor E F) := by
  obtain ⟨ef, ei, ed⟩ := splitGood a
  obtain ⟨ff, fi, fd⟩ := splitGood b
  apply build
  · intro x y k
    obtain ⟨h, rfl⟩ := ef k
    obtain ⟨f, rfl⟩ := ff h
    exact ⟨f, rfl⟩
  · intro x y f g h
    exact fi (ei h)
  · intro z
    obtain ⟨y, ⟨p⟩⟩ := ed z
    obtain ⟨x, ⟨q⟩⟩ := fd y
    exact ⟨x, ⟨K.comp p (E.map q)⟩⟩

theorem cancel {E : GrpdFunctor H K} {F : GrpdFunctor G H}
    (a : Good E) (b : Good (compGrpdFunctor E F)) : Good F := by
  obtain ⟨ef, ei, _⟩ := splitGood a
  obtain ⟨ff, fi, fd⟩ := splitGood b
  apply build
  · intro x y g
    obtain ⟨f, p⟩ := ff (E.map g)
    exact ⟨f, ei p⟩
  · intro x y f g h
    exact fi (congrArg E.map h)
  · intro y
    obtain ⟨x, ⟨p⟩⟩ := fd (E.obj y)
    obtain ⟨q, _⟩ := ef p
    exact ⟨x, ⟨q⟩⟩

theorem natural {E F : GrpdFunctor G H} (p : E = F) {x y : G.Obj} (f : G.Hom x y) :
    H.comp (eqToHom (congrArg (fun T => T.obj y) p)) (E.map f) =
    H.comp (F.map f) (eqToHom (congrArg (fun T => T.obj x) p)) := by
  cases p
  simp only [eqToHom, H.id_comp, H.comp_id]

theorem level {W V : SimplicialGrpd} (F : SimplicialGrpdMap W V)
    (h : IsLevelwiseEquiv F) : IsFullyFaithful F := by
  obtain ⟨f0, i0, _⟩ := splitGood h.1
  obtain ⟨f1, i1, d1⟩ := splitGood h.2.1
  intro x y
  apply build
  · intro u v β
    obtain ⟨a, ha⟩ := f1 β.fe
    refine ⟨⟨a, Prod.ext ?_ ?_⟩, fiberExt ha⟩
    · apply i0
      have n := natural F.comm_d1 a
      have p := congrArg Prod.fst β.comm
      dsimp only [compGrpdFunctor, pairGrpdFunctor, mapOnMapGrpd, ProdGrpd] at n p
      erw [← ha, V.G0.assoc, n, ← V.G0.assoc, ← F.f0.map_comp] at p
      exact cancelR _ p
    · apply i0
      have n := natural F.comm_d0 a
      have p := congrArg Prod.snd β.comm
      dsimp only [compGrpdFunctor, pairGrpdFunctor, mapOnMapGrpd, ProdGrpd] at n p
      erw [← ha, V.G0.assoc, n, ← V.G0.assoc, ← F.f0.map_comp] at p
      exact cancelR _ p
  · intro u v a b p
    exact fiberExt (i1 (congrArg HomotopyFiberHom.fe p))
  · intro v
    obtain ⟨e, ⟨ψ⟩⟩ := d1 v.e
    let s := eqToHom (congrArg (fun K => K.obj e) F.comm_d1)
    let t := eqToHom (congrArg (fun K => K.obj e) F.comm_d0)
    obtain ⟨a, ha⟩ := f0 (V.G0.comp (V.G0.comp v.iso.1 (V.d1.map ψ)) (V.G0.inv s))
    obtain ⟨b, hb⟩ := f0 (V.G0.comp (V.G0.comp v.iso.2 (V.d0.map ψ)) (V.G0.inv t))
    refine ⟨⟨e, (a, b)⟩, ⟨⟨ψ, Prod.ext ?_ ?_⟩⟩⟩
    · change V.G0.comp v.iso.1 (V.d1.map ψ) = V.G0.comp (F.f0.map a) s
      erw [ha, undoR]
    · change V.G0.comp v.iso.2 (V.d0.map ψ) = V.G0.comp (F.f0.map b) t
      erw [hb, undoR]

theorem along {F E : GrpdFunctor G H} (η : GrpdNatIso F E) (h : Good E) : Good F := by
  obtain ⟨ff, fi, fd⟩ := splitGood h
  apply build
  · intro x y g
    obtain ⟨f, hf⟩ := ff (H.comp (η.app y) (H.comp g (H.inv (η.app x))))
    refine ⟨f, cancelL (η.app y) ?_⟩
    rw [η.naturality, hf, H.assoc, undoR]
  · intro x y f g p
    apply fi
    apply cancelR (η.app x)
    rw [← η.naturality, ← η.naturality, p]
  · intro z
    obtain ⟨x, ⟨a⟩⟩ := fd z
    exact ⟨x, ⟨H.comp a (η.app x)⟩⟩

theorem compareFibers {P : GrpdFunctor H K} {b c : K.Obj}
    (F : GrpdFunctor G (HomotopyFiber P b)) (E : GrpdFunctor G (HomotopyFiber P c))
    (p : b = c) (a : ∀ u, H.Hom (F.obj u).e (E.obj u).e)
    (comm : ∀ u, K.comp (E.obj u).iso (P.map (a u)) =
      K.comp (eqToHom p) (F.obj u).iso)
    (nat : ∀ {u v} (f : G.Hom u v),
      H.comp (a v) (F.map f).fe = H.comp (E.map f).fe (a u))
    (h : Good E) : Good F := by
  cases p
  apply along _ h
  refine ⟨fun u => ⟨a u, ?_⟩, fun f => fiberExt (nat f)⟩
  exact (comm u).trans (K.id_comp _)

theorem eqComp {x y z : G.Obj} (p : x = y) (q : y = z) :
    G.comp (eqToHom q) (eqToHom p) = eqToHom (p.trans q) := by
  cases p; cases q; exact G.id_comp _

theorem mapEq (F : GrpdFunctor G H) {x y : G.Obj} (p : x = y) :
    F.map (eqToHom p) = eqToHom (congrArg F.obj p) := by
  cases p; exact F.map_id _

theorem fstEq {x y : (ProdGrpd G H).Obj} (p : x = y) :
    (@eqToHom (ProdGrpd G H) _ _ p).1 = eqToHom (congrArg Prod.fst p) := by
  cases p; rfl

theorem sndEq {x y : (ProdGrpd G H).Obj} (p : x = y) :
    (@eqToHom (ProdGrpd G H) _ _ p).2 = eqToHom (congrArg Prod.snd p) := by
  cases p; rfl

theorem reflection (L : CSSReflection) (W V : SimplicialGrpd) (j : SimplicialGrpdMap W V)
    (w : IsSegal W) (v : IsSegal V) (c : IsComplete V) (d : IsDKEquiv j) :
    IsFullyFaithful (L.unit W) := by
  intro x y
  let A := L.unit W
  let B := L.map j
  let D := L.unit V
  let Z := L.R V
  have p : compGrpdFunctor B.f0 A.f0 = compGrpdFunctor D.f0 j.f0 := L.unit_nat_f0 j
  have q : compGrpdFunctor B.f1 A.f1 = compGrpdFunctor D.f1 j.f1 := L.unit_nat_f1 j
  have b := level B (L.map_equiv_of_dk j w v d)
  have e := level D (L.unit_equiv_of_complete V v c)
  apply cancel (b (A.f0.obj x) (A.f0.obj y))
  refine compareFibers (P := pairGrpdFunctor Z.d1 Z.d0) _
    (compGrpdFunctor (mapOnMapGrpd D (j.f0.obj x) (j.f0.obj y)) (mapOnMapGrpd j x y))
    (congrArg (fun T => (T.obj x, T.obj y)) p)
    (fun u => eqToHom (congrArg (fun T => T.obj u.e) q)) ?_
    (fun f => natural q f.fe) (compose (e (j.f0.obj x) (j.f0.obj y)) (d.1 x y))
  intro u
  apply Prod.ext
  · have n := natural p u.iso.1
    dsimp only [compGrpdFunctor] at n
    dsimp only [compGrpdFunctor, mapOnMapGrpd, pairGrpdFunctor, ProdGrpd]
    erw [fstEq, D.f0.map_comp, B.f0.map_comp, mapEq D.f0, mapEq B.f0, mapEq Z.d1,
      Z.G0.assoc, Z.G0.assoc, eqComp, eqComp, Z.G0.assoc, eqComp,
      ← Z.G0.assoc (eqToHom _), n, Z.G0.assoc, eqComp]
    rfl
  · have n := natural p u.iso.2
    dsimp only [compGrpdFunctor] at n
    dsimp only [compGrpdFunctor, mapOnMapGrpd, pairGrpdFunctor, ProdGrpd]
    erw [sndEq, D.f0.map_comp, B.f0.map_comp, mapEq D.f0, mapEq B.f0, mapEq Z.d0,
      Z.G0.assoc, Z.G0.assoc, eqComp, eqComp, Z.G0.assoc, eqComp,
      ← Z.G0.assoc (eqToHom _), n, Z.G0.assoc, eqComp]
    rfl

variable {C : SmallCat}

theorem uniqueInv {x y : C.Obj} {f : C.Hom x y} {l r : C.Hom y x}
    (hl : C.comp l f = C.id x) (hr : C.comp f r = C.id y) : l = r := by
  calc
    l = C.comp l (C.comp f r) := by rw [hr, C.comp_id]
    _ = r := by rw [← C.assoc, hl, C.id_comp]

theorem isoExt {x y : C.Obj} {i j : CatIso C x y} (h : i.hom = j.hom) : i = j := by
  cases i; cases j; dsimp only at h; subst h
  congr 1
  apply uniqueInv <;> assumption

theorem arrExt {a b : CatArr C} {p q : CoreArrHom C a b}
    (s : p.srcIso = q.srcIso) (t : p.tgtIso = q.tgtIso) : p = q := by
  cases p; cases q; dsimp only at s t; subst s; subst t; rfl

theorem triExt {a b : CatComp2 C} {p q : CoreComp2Hom C a b}
    (i : p.i0 = q.i0) (j : p.i1 = q.i1) (k : p.i2 = q.i2) : p = q := by
  cases p; cases q; dsimp only at i j k; subst i; subst j; subst k; rfl

theorem discreteSegal (C : SmallCat) : IsSegal (DiscreteNerve C) := by
  apply build
  · intro σ τ α
    rcases σ with ⟨x, y, z, f, g⟩
    rcases τ with ⟨a, b, c, i, j⟩
    have p : CatArr.mk x y f = CatArr.mk a b i := α.fa.down
    have q : CatArr.mk y z g = CatArr.mk b c j := α.fb.down
    cases p; cases q
    exact ⟨⟨rfl⟩, pullExt rfl rfl⟩
  · intro σ τ f g _
    cases f; cases g; rfl
  · rintro ⟨⟨a, b, f⟩, ⟨c, d, g⟩, ⟨p⟩⟩
    change b = c at p
    subst c
    exact ⟨⟨a, b, d, f, g⟩, ⟨⟨⟨rfl⟩, ⟨rfl⟩, rfl⟩⟩⟩

theorem rezkSegal (C : SmallCat) : IsSegal (RezkNerve C) := by
  apply build
  · intro σ τ α
    have mid : α.fb.srcIso = α.fa.tgtIso :=
      ((CoreGrpd C).comp_id _).symm.trans (α.comm.trans ((CoreGrpd C).id_comp _))
    refine ⟨⟨α.fa.srcIso, α.fa.tgtIso, α.fb.tgtIso, α.fa.comm, ?_⟩,
      pullExt (arrExt rfl rfl) (arrExt mid.symm rfl)⟩
    erw [← mid]
    exact α.fb.comm
  · intro σ τ α β p
    have a := congrArg HomotopyPullbackHom.fa p
    have b := congrArg HomotopyPullbackHom.fb p
    exact triExt (congrArg CoreArrHom.srcIso a) (congrArg CoreArrHom.tgtIso a)
      (congrArg CoreArrHom.tgtIso b)
  · rintro ⟨a, b, i⟩
    refine ⟨⟨a.src, a.tgt, b.tgt, a.hom, C.comp b.hom i.hom⟩,
      ⟨⟨(CoreArrGrpd C).id a, ⟨i, (CoreGrpd C).id b.tgt, C.id_comp _⟩, rfl⟩⟩⟩

theorem leftSquare {a b : CatArr C} (i : CoreArrHom C a b)
    {l : C.Hom a.tgt a.src} (hl : C.comp l a.hom = C.id a.src) :
    ∃ k, C.comp k b.hom = C.id b.src := by
  refine ⟨C.comp i.srcIso.hom (C.comp l i.tgtIso.inv), ?_⟩
  have p : C.comp i.tgtIso.inv b.hom = C.comp a.hom i.srcIso.inv := by
    calc
      _ = C.comp i.tgtIso.inv (C.comp (C.comp b.hom i.srcIso.hom) i.srcIso.inv) := by
        rw [C.assoc b.hom, i.srcIso.hom_inv, C.comp_id]
      _ = _ := by
        rw [← i.comm, ← C.assoc, ← C.assoc, i.tgtIso.inv_hom, C.id_comp]
  rw [C.assoc, C.assoc, p, ← C.assoc l, hl, C.id_comp, i.srcIso.hom_inv]

theorem rightSquare {a b : CatArr C} (i : CoreArrHom C a b)
    {r : C.Hom a.tgt a.src} (hr : C.comp a.hom r = C.id a.tgt) :
    ∃ k, C.comp b.hom k = C.id b.tgt := by
  refine ⟨C.comp i.srcIso.hom (C.comp r i.tgtIso.inv), ?_⟩
  rw [← C.assoc, ← i.comm, C.assoc, ← C.assoc a.hom, hr, C.id_comp, i.tgtIso.hom_inv]

theorem inverseOfTriangle (t : CatComp2 C) (x : C.Obj)
    (i : CoreArrHom C ⟨t.x0, t.x2, C.comp t.f12 t.f01⟩ ⟨x, x, C.id x⟩) :
    ∃ k : C.Hom t.x2 t.x0, C.comp (C.comp k t.f12) t.f01 = C.id t.x0 ∧
      C.comp t.f12 (C.comp t.f01 k) = C.id t.x2 := by
  have p : C.comp i.tgtIso.hom (C.comp t.f12 t.f01) = i.srcIso.hom :=
    i.comm.trans (C.id_comp _)
  refine ⟨C.comp i.srcIso.inv i.tgtIso.hom, ?_, ?_⟩
  · rw [C.assoc, C.assoc, p, i.srcIso.inv_hom]
  · have q : C.comp t.f12 t.f01 = C.comp i.tgtIso.inv i.srcIso.hom := by
      erw [← p, ← C.assoc, i.tgtIso.inv_hom, C.id_comp]
    erw [← C.assoc]
    refine (congrArg (fun z => C.comp z (C.comp i.srcIso.inv i.tgtIso.hom)) q).trans ?_
    erw [C.assoc, ← C.assoc i.srcIso.hom, i.srcIso.hom_inv, C.id_comp, i.tgtIso.inv_hom]

theorem complete (C : SmallCat) : IsComplete (RezkNerve C) := by
  apply build
  · intro x y α
    refine ⟨α.srcIso, arrExt rfl (isoExt ?_)⟩
    exact (C.id_comp _).symm.trans (α.comm.symm.trans (C.comp_id _))
  · intro x y i j h
    exact congrArg CoreArrHom.srcIso h
  · rintro ⟨a, w⟩
    obtain ⟨_, hl, _⟩ := inverseOfTriangle w.σL a.src w.hL21
    obtain ⟨_, _, hr⟩ := inverseOfTriangle w.σR a.tgt w.hR21
    obtain ⟨l, pl⟩ := leftSquare w.hL22 hl
    obtain ⟨r, pr⟩ := rightSquare w.hR20 hr
    have eq := uniqueInv pl pr
    subst r
    exact ⟨a.src, ⟨⟨(CoreGrpd C).id a.src, ⟨a.hom, l, pl, pr⟩, rfl⟩⟩⟩

def decode (C : SmallCat) (x y : C.Obj) :
    GrpdFunctor (MapGrpd (RezkNerve C) x y) (DiscreteGrpd (C.Hom x y)) where
  obj u := C.comp u.iso.2.hom (C.comp u.e.hom u.iso.1.inv)
  map {u v} a := ⟨by
    have s : C.comp a.fe.srcIso.inv v.iso.1.inv = u.iso.1.inv :=
      congrArg CatIso.inv (congrArg Prod.fst a.comm)
    have t : C.comp v.iso.2.hom a.fe.tgtIso.hom = u.iso.2.hom :=
      congrArg CatIso.hom (congrArg Prod.snd a.comm)
    erw [← s, ← t, C.assoc, ← C.assoc a.fe.tgtIso.hom, a.fe.comm,
      C.assoc v.e.hom, ← C.assoc a.fe.srcIso.hom, a.fe.srcIso.hom_inv, C.id_comp]
    rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem decoded (C : SmallCat) (x y : C.Obj) : Good (decode C x y) := by
  apply build
  · intro u v h
    have p : C.comp u.iso.2.hom (C.comp u.e.hom u.iso.1.inv) =
        C.comp v.iso.2.hom (C.comp v.e.hom v.iso.1.inv) := h.down
    refine ⟨⟨⟨(CoreGrpd C).comp ((CoreGrpd C).inv v.iso.1) u.iso.1,
      (CoreGrpd C).comp ((CoreGrpd C).inv v.iso.2) u.iso.2, ?_⟩,
      Prod.ext (undo v.iso.1 u.iso.1) (undo v.iso.2 u.iso.2)⟩, ?_⟩
    · change C.comp (C.comp v.iso.2.inv u.iso.2.hom) u.e.hom =
        C.comp v.e.hom (C.comp v.iso.1.inv u.iso.1.hom)
      have q := congrArg (fun z => C.comp v.iso.2.inv (C.comp z u.iso.1.hom)) p
      dsimp only at q
      erw [C.assoc, C.assoc, u.iso.1.inv_hom, C.comp_id, C.assoc,
        ← C.assoc v.iso.2.inv v.iso.2.hom, v.iso.2.inv_hom, C.id_comp, C.assoc] at q
      exact (C.assoc _ _ _).trans q
    · cases h; rfl
  · intro u v a b _
    apply fiberExt
    apply arrExt
    · exact cancelL v.iso.1 ((congrArg Prod.fst a.comm).trans (congrArg Prod.fst b.comm).symm)
    · exact cancelL v.iso.2 ((congrArg Prod.snd a.comm).trans (congrArg Prod.snd b.comm).symm)
  · intro f
    refine ⟨⟨⟨x, y, f⟩, ((CoreGrpd C).id x, (CoreGrpd C).id y)⟩, ⟨⟨?_⟩⟩⟩
    exact (C.id_comp _).trans (C.comp_id f)

def composite (C : SmallCat) (x y : C.Obj) :=
  compGrpdFunctor (decode C x y) (mapOnMapGrpd (nerveToRezk C) x y)

theorem compute {x y : C.Obj} (f : C.Hom x y) :
    (composite C x y).obj ⟨⟨x, y, f⟩, (⟨rfl⟩, ⟨rfl⟩)⟩ = f := by
  change C.comp (C.comp (C.id y) (C.id y)) (C.comp f (C.comp (C.id x) (C.id x))) = f
  simp only [C.id_comp, C.comp_id]

theorem compositeGood (C : SmallCat) (x y : C.Obj) : Good (composite C x y) := by
  apply build
  · intro u v h
    rcases u with ⟨⟨a, b, f⟩, ⟨p⟩, ⟨q⟩⟩
    rcases v with ⟨⟨c, d, g⟩, ⟨r⟩, ⟨s⟩⟩
    change a = x at p
    change b = y at q
    change c = x at r
    change d = y at s
    subst a; subst b; subst c; subst d
    have e : f = g := (compute f).symm.trans (h.down.trans (compute g))
    subst g
    cases h
    exact ⟨⟨⟨rfl⟩, Prod.ext rfl rfl⟩, rfl⟩
  · intro u v α β _
    apply fiberExt
    cases α.fe; cases β.fe; rfl
  · intro f
    exact ⟨_, ⟨⟨compute f⟩⟩⟩

theorem dk (C : SmallCat) : IsDKEquiv (nerveToRezk C) := by
  constructor
  · intro x y
    exact cancel (decoded C x y) (compositeGood C x y)
  · intro v
    exact ⟨v, _, ⟨((s0ToHoEquiv (RezkNerve C)).obj v).2⟩,
      ⟨(CoreGrpd C).id v⟩, ⟨(CoreGrpd C).id v⟩⟩

theorem incomplete : ¬ IsComplete (DiscreteNerve WalkingIsoCat) := by
  intro h
  let f : CatArr WalkingIsoCat := ⟨false, true, PUnit.unit⟩
  let g : CatArr WalkingIsoCat := ⟨true, false, PUnit.unit⟩
  let w : HoEquivWitness (DiscreteNerve WalkingIsoCat) f :=
    ⟨g, ⟨false, true, false, PUnit.unit, PUnit.unit⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩,
     g, ⟨true, false, true, PUnit.unit, PUnit.unit⟩, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩
  obtain ⟨x, ⟨a⟩⟩ := (splitGood h).2.2 ⟨f, w⟩
  have p : x = false := congrArg CatArr.src a.down
  have q : x = true := congrArg CatArr.tgt a.down
  exact Bool.false_ne_true (p.symm.trans q)

theorem objects : ¬ Good (nerveToRezk WalkingIsoCat).f0 := by
  intro h
  let i : CatIso WalkingIsoCat false true := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  obtain ⟨p, _⟩ := (splitGood h).1 (x := false) (y := true) i
  exact Bool.false_ne_true p.down

theorem spine : ¬ IsSegal Spine2 := by
  intro h
  let a : Spine2Edge := ⟨0, 1, by decide, by decide⟩
  let b : Spine2Edge := ⟨1, 2, by decide, by decide⟩
  obtain ⟨σ, ⟨p⟩⟩ := (splitGood h).2.2 ⟨a, b, ⟨rfl⟩⟩
  have s : σ.x0 = 0 := congrArg Spine2Edge.src p.fa.down
  have t : σ.x2 = 2 := congrArg Spine2Edge.tgt p.fb.down
  have k := σ.step02
  rw [s, t] at k
  exact Nat.not_succ_le_self 1 k

theorem noMap : ¬ Nonempty (GrpdEquiv (MapGrpd Spine2 (0 : Fin 3) (2 : Fin 3))
    (MapGrpd (RezkNerve Ordinal2Cat) (0 : Fin 3) (2 : Fin 3))) := by
  rintro ⟨e⟩
  let y : (MapGrpd (RezkNerve Ordinal2Cat) (0 : Fin 3) (2 : Fin 3)).Obj :=
    ⟨⟨(0 : Fin 3), (2 : Fin 3), ⟨by decide⟩⟩,
      ((CoreGrpd Ordinal2Cat).id _, (CoreGrpd Ordinal2Cat).id _)⟩
  let u := e.invFun.obj y
  have s : u.e.src = 0 := u.iso.1.down
  have t : u.e.tgt = 2 := u.iso.2.down
  have k := u.e.step
  rw [s, t] at k
  exact Nat.not_succ_le_self 1 k

end MappingProof

open MappingProof

theorem OMA.solution : type_of% @OMA.S_mo_440037.main := by
  refine ⟨reflection, fun C => ⟨discreteSegal C, rezkSegal C, complete C, dk C, ?_⟩,
    ⟨discreteSegal _, incomplete, complete _, objects, dk _⟩, spine, noMap⟩
  intro x y
  obtain ⟨e, _⟩ := decoded C x y
  exact ⟨e⟩
