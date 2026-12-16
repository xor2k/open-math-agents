import OMAStatements.S_mo_468629

open OMA.S_mo_468629

namespace CompactProof

private theorem right_inj {C D : SmallCat} (a : Adjunction C D)
    {X : C.Obj} {Y : D.Obj} {f g : D.Hom (a.L.obj X) Y}
    (h : a.toRight f = a.toRight g) : f = g :=
  (a.left_inv f).symm.trans ((congrArg a.toLeft h).trans (a.left_inv g))

private theorem adjCompact (C D : SmallCat) (a : Adjunction C D)
    (hp : PreservesFilteredColimits a.R) (X : C.Obj) (hx : IsCompact C X) :
    IsCompact D (a.L.obj X) := by
  intro F c hc
  obtain ⟨lift, eq⟩ := hx _ _ (hp F c hc)
  constructor
  · intro f
    obtain ⟨i, g, hg⟩ := lift (a.toRight f)
    refine ⟨i, a.toLeft g, right_inj a ?_⟩
    rw [a.nat_right]
    exact (congrArg (C.comp (a.R.map (c.ι i))) (a.right_inv (Y := F.obj i) g)).trans hg
  · intro i j f g h
    have e := congrArg a.toRight h
    rw [a.nat_right, a.nat_right] at e
    obtain ⟨k, hi, hj, he⟩ := eq i j (a.toRight f) (a.toRight g) e
    refine ⟨k, hi, hj, right_inj a ?_⟩
    rw [a.nat_right, a.nat_right]
    exact he

private theorem initial (C : SmallCat) (I : C.Obj) (h : IsInitial C I) :
    IsCompact C I := by
  intro F c _
  constructor
  · intro f
    obtain ⟨g, _⟩ := h (F.obj F.I.base)
    obtain ⟨_, u⟩ := h c.apex
    exact ⟨F.I.base, g, (u _).trans (u f).symm⟩
  · intro i j _ _ _
    obtain ⟨k, hi, hj⟩ := F.I.directed i j
    obtain ⟨_, u⟩ := h (F.obj k)
    exact ⟨k, hi, hj, (u _).trans (u _).symm⟩

private theorem retract (C : SmallCat) (X Y : C.Obj)
    (hy : IsCompact C Y) (h : IsRetract C X Y) : IsCompact C X := by
  obtain ⟨s, r, hr⟩ := h
  intro F c hc
  obtain ⟨lift, eq⟩ := hy F c hc
  constructor
  · intro f
    obtain ⟨i, m, hm⟩ := lift (C.comp f r)
    refine ⟨i, C.comp m s, ?_⟩
    rw [C.comp_assoc, hm, ← C.comp_assoc, hr, C.comp_id]
  · intro i j f g e
    obtain ⟨k, hi, hj, he⟩ := eq i j (C.comp f r) (C.comp g r)
      (by rw [C.comp_assoc, C.comp_assoc, e])
    refine ⟨k, hi, hj, ?_⟩
    have t := congrArg (fun m => C.comp m s) he
    simpa only [← C.comp_assoc, hr, C.comp_id] using t

private theorem twoLegs {C : SmallCat} {A B P : C.Obj}
    (ha : IsCompact C A) (hb : IsCompact C B) (a : C.Hom A P) (b : C.Hom B P)
    (ext : ∀ (Y : C.Obj) (p q : C.Hom P Y),
      C.comp p a = C.comp q a → C.comp p b = C.comp q b → p = q)
    (F : DirDiag C) (c : Cocone C F) (hc : IsColimit C F c)
    (i j : F.I.Idx) (p : C.Hom P (F.obj i)) (q : C.Hom P (F.obj j))
    (h : C.comp (c.ι i) p = C.comp (c.ι j) q) :
    ∃ (k : F.I.Idx) (hi : F.I.le i k) (hj : F.I.le j k),
      C.comp (F.map hi) p = C.comp (F.map hj) q := by
  have leg (X : C.Obj) (hx : IsCompact C X) (x : C.Hom X P) :
      ∃ l : F.I.Idx, F.I.le i l ∧ F.I.le j l ∧
        ∀ (k : F.I.Idx), F.I.le l k → ∀ (hi : F.I.le i k) (hj : F.I.le j k),
          C.comp (C.comp (F.map hi) p) x = C.comp (C.comp (F.map hj) q) x := by
    obtain ⟨l, u, v, e⟩ := (hx F c hc).2 i j (C.comp p x) (C.comp q x)
      (by rw [C.comp_assoc, C.comp_assoc, h])
    refine ⟨l, u, v, ?_⟩
    intro k t hi hj
    rw [show F.map hi = _ from F.map_comp u t, show F.map hj = _ from F.map_comp v t]
    simpa only [← C.comp_assoc] using congrArg (C.comp (F.map t)) e
  obtain ⟨l, u, v, hl⟩ := leg A ha a
  obtain ⟨m, _, _, hm⟩ := leg B hb b
  obtain ⟨k, s, t⟩ := F.I.directed l m
  exact ⟨k, F.I.le_trans u s, F.I.le_trans v s, ext _ _ _ (hl k s _ _) (hm k t _ _)⟩

private theorem coprod (C : SmallCat) (A B P : C.Obj)
    (ha : IsCompact C A) (hb : IsCompact C B) (h : IsBinaryCoproduct C A B P) :
    IsCompact C P := by
  obtain ⟨a, b, up⟩ := h
  have ext (Y : C.Obj) (p q : C.Hom P Y)
      (e : C.comp p a = C.comp q a) (d : C.comp p b = C.comp q b) : p = q := by
    obtain ⟨_, _, u⟩ := up Y (C.comp q a) (C.comp q b)
    exact (u p e d).trans (u q rfl rfl).symm
  intro F c hc
  refine ⟨?_, twoLegs ha hb a b ext F c hc⟩
  intro f
  obtain ⟨i, x, hx⟩ := (ha F c hc).1 (C.comp f a)
  obtain ⟨j, y, hy⟩ := (hb F c hc).1 (C.comp f b)
  obtain ⟨k, s, t⟩ := F.I.directed i j
  obtain ⟨m, ⟨e, d⟩, _⟩ := up (F.obj k) (C.comp (F.map s) x) (C.comp (F.map t) y)
  refine ⟨k, m, ext _ _ _ ?_ ?_⟩
  · rw [← C.comp_assoc, e, C.comp_assoc, c.comm, hx]
  · rw [← C.comp_assoc, d, C.comp_assoc, c.comm, hy]

private theorem coeq (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B)
    (ha : IsCompact C A) (hb : IsCompact C B) (h : IsCoequalizer C A B Q u v) :
    IsCompact C Q := by
  obtain ⟨a, e, up⟩ := h
  have ext (Y : C.Obj) (p q : C.Hom Q Y) (d : C.comp p a = C.comp q a) : p = q := by
    obtain ⟨_, _, uniq⟩ := up Y (C.comp q a) (by rw [← C.comp_assoc, ← C.comp_assoc, e])
    exact (uniq p d).trans (uniq q rfl).symm
  intro F c hc
  constructor
  · intro f
    obtain ⟨i, x, hx⟩ := (hb F c hc).1 (C.comp f a)
    obtain ⟨k, s, _, he⟩ := (ha F c hc).2 i i (C.comp x u) (C.comp x v)
      (by rw [C.comp_assoc, C.comp_assoc, hx, ← C.comp_assoc, ← C.comp_assoc, e])
    obtain ⟨m, hm, _⟩ := up (F.obj k) (C.comp (F.map s) x)
      (by rw [← C.comp_assoc, ← C.comp_assoc]; exact he)
    refine ⟨k, m, ext _ _ _ ?_⟩
    rw [← C.comp_assoc, hm, C.comp_assoc, c.comm, hx]
  · intro i j p q d
    obtain ⟨k, s, t, he⟩ := (hb F c hc).2 i j (C.comp p a) (C.comp q a)
      (by rw [C.comp_assoc, C.comp_assoc, d])
    refine ⟨k, s, t, ext _ _ _ ?_⟩
    rw [← C.comp_assoc, ← C.comp_assoc]
    exact he

private theorem pushout (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B)
    (ha : IsCompact C A) (hb : IsCompact C B) (hk : IsCompact C K)
    (h : IsPushout C A B K P f g) : IsCompact C P := by
  obtain ⟨a, b, sq, up⟩ := h
  have ext (Y : C.Obj) (p q : C.Hom P Y)
      (e : C.comp p a = C.comp q a) (d : C.comp p b = C.comp q b) : p = q := by
    obtain ⟨_, _, u⟩ := up Y (C.comp q a) (C.comp q b)
      (by rw [← C.comp_assoc, ← C.comp_assoc, sq])
    exact (u p e d).trans (u q rfl rfl).symm
  intro F c hc
  refine ⟨?_, twoLegs ha hb a b ext F c hc⟩
  intro p
  obtain ⟨i, x, hx⟩ := (ha F c hc).1 (C.comp p a)
  obtain ⟨j, y, hy⟩ := (hb F c hc).1 (C.comp p b)
  obtain ⟨k, s, t, he⟩ := (hk F c hc).2 i j (C.comp x f) (C.comp y g)
    (by rw [C.comp_assoc, C.comp_assoc, hx, hy, ← C.comp_assoc, ← C.comp_assoc, sq])
  obtain ⟨m, ⟨e, d⟩, _⟩ := up (F.obj k) (C.comp (F.map s) x) (C.comp (F.map t) y)
    (by rw [← C.comp_assoc, ← C.comp_assoc]; exact he)
  refine ⟨k, m, ext _ _ _ ?_ ?_⟩
  · rw [← C.comp_assoc, e, C.comp_assoc, c.comm, hx]
  · rw [← C.comp_assoc, d, C.comp_assoc, c.comm, hy]

private theorem closure (C : SmallCat) (S : C.Obj → Prop)
    (hs : ∀ X, S X → IsCompact C X) {Y : C.Obj} (h : FinColimClosure C S Y) :
    IsCompact C Y := by
  induction h with
  | of_gen h => exact hs _ h
  | initial h => exact initial C _ h
  | coprod _ _ h x y => exact coprod C _ _ _ x y h
  | coeq _ _ h x y => exact coeq C _ _ _ _ _ x y h
  | pushout _ _ _ h x y z => exact pushout C _ _ _ _ _ _ x y z h

private theorem characterization (C D : SmallCat) (a : Adjunction C D) (S : C.Obj → Prop)
    (hp : PreservesFilteredColimits a.R) (hs : ∀ G, S G → IsCompact C G)
    (hg : GeneratedByFilteredColimits D (FinColimClosure D (ImagePred a.L S)))
    (X : D.Obj) :
    IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred a.L S)) X := by
  constructor
  · intro hx
    obtain ⟨F, c, mem, rfl, hc⟩ := hg X
    obtain ⟨i, s, e⟩ := (hx F c hc).1 (D.id c.apex)
    exact ⟨_, mem i, s, c.ι i, e⟩
  · rintro ⟨Y, hy, r⟩
    refine retract D X Y (closure D _ ?_ hy) r
    rintro _ ⟨G, h, rfl⟩
    exact adjCompact C D a hp G (hs G h)

private theorem split {C : SmallCat} {F : DirDiag C} {c : Cocone C F}
    (hc : IsColimit C F c) (d : Cocone C F) (r : C.Hom d.apex c.apex)
    (hr : ∀ i, C.comp r (d.ι i) = c.ι i) :
    ∃ s : C.Hom c.apex d.apex, (∀ i, C.comp s (c.ι i) = d.ι i) ∧
      C.comp r s = C.id c.apex := by
  obtain ⟨s, hs, _⟩ := hc d
  obtain ⟨_, _, u⟩ := hc c
  refine ⟨s, hs, (u _ ?_).trans (u _ (fun i => C.id_comp (c.ι i))).symm⟩
  intro i
  rw [← C.comp_assoc, hs, hr]

section Sets

variable (F : DirDiag setCat)

private theorem advance {i j k : F.I.Idx} (u : F.I.le i j) (v : F.I.le j k)
    (x : F.obj i) : F.map v (F.map u x) = F.map (F.I.le_trans u v) x :=
  (congrFun (F.map_comp u v) x).symm

private def stages : Setoid ((i : F.I.Idx) × F.obj i) where
  r a b := ∃ (k : F.I.Idx) (u : F.I.le a.1 k) (v : F.I.le b.1 k),
    F.map u a.2 = F.map v b.2
  iseqv := {
    refl := fun a => ⟨a.1, F.I.le_refl _, F.I.le_refl _, rfl⟩
    symm := fun ⟨k, u, v, h⟩ => ⟨k, v, u, h.symm⟩
    trans := fun {a b c} ⟨i, u, v, h⟩ ⟨j, s, t, e⟩ => by
      obtain ⟨k, p, q⟩ := F.I.directed i j
      refine ⟨k, F.I.le_trans u p, F.I.le_trans t q, ?_⟩
      rw [← advance F u p, ← advance F t q, h, ← e, advance, advance]
  }

private abbrev Col := Quotient (stages F)

private def ins (i : F.I.Idx) (x : F.obj i) : Col F :=
  Quotient.mk (stages F) ⟨i, x⟩

private theorem rep (x : Col F) : ∃ (i : F.I.Idx) (a : F.obj i), ins F i a = x := by
  obtain ⟨⟨i, a⟩, h⟩ := Quotient.exists_rep x
  exact ⟨i, a, h⟩

private theorem insEq {i j : F.I.Idx} {x : F.obj i} {y : F.obj j}
    (e : ins F i x = ins F j y) :
    ∃ (k : F.I.Idx) (s : F.I.le i k) (t : F.I.le j k), F.map s x = F.map t y :=
  Quotient.exact e

private def setCone : Cocone setCat F where
  apex := Col F
  ι := ins F
  comm := fun {i j} h => by
    funext x
    exact Quotient.sound (s := stages F)
      (a := ⟨j, F.map h x⟩) (b := ⟨i, x⟩)
      ⟨j, F.I.le_refl _, h, congrFun (F.map_id j) (F.map h x)⟩

private theorem setColim : IsColimit setCat F (setCone F) := by
  intro d
  let m : Col F → d.apex := Quotient.lift (s := stages F) (fun a => d.ι a.1 a.2) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, s, t, e⟩
    exact (congrFun (d.comm s) x).symm.trans
      ((congrArg (d.ι k) e).trans (congrFun (d.comm t) y)))
  refine ⟨m, fun _ => rfl, ?_⟩
  intro g hg
  funext x
  obtain ⟨i, a, rfl⟩ := rep F x
  exact congrFun (hg i) a

end Sets

private theorem unitCompact : IsCompact setCat PUnit := by
  intro F c hc
  obtain ⟨r, hr, _⟩ := setColim F c
  obtain ⟨s, hs, e⟩ := split hc (setCone F) r hr
  constructor
  · intro f
    obtain ⟨i, a, h⟩ := rep F (s (f PUnit.unit))
    refine ⟨i, fun _ => a, ?_⟩
    funext u
    cases u
    exact (congrFun (hr i) a).symm.trans
      ((congrArg r h).trans (congrFun e (f PUnit.unit)))
  · intro i j f g h
    have eq : ins F i (f PUnit.unit) = ins F j (g PUnit.unit) :=
      (congrFun (hs i) (f PUnit.unit)).symm.trans
        ((congrArg s (congrFun h PUnit.unit)).trans (congrFun (hs j) (g PUnit.unit)))
    obtain ⟨k, u, v, he⟩ := insEq F eq
    refine ⟨k, u, v, ?_⟩
    funext w
    cases w
    exact he

private theorem homExt {M N : MonoidData} {f g : MonHom M N}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

section Monoids

variable (F : DirDiag monCat)

private abbrev Q := Col (mapDirDiag freeMonAdj.R F)

private def incl (i : F.I.Idx) (x : (F.obj i).Carrier) : Q F :=
  ins (mapDirDiag freeMonAdj.R F) i x

private theorem inclMap {i j : F.I.Idx} (u : F.I.le i j) (x : (F.obj i).Carrier) :
    incl F j ((F.map u).toFun x) = incl F i x :=
  congrFun ((setCone (mapDirDiag freeMonAdj.R F)).comm u) x

private theorem reprQ (x : Q F) :
    ∃ (i : F.I.Idx) (a : (F.obj i).Carrier), incl F i a = x :=
  rep (mapDirDiag freeMonAdj.R F) x

private theorem pair (x y : Q F) :
    ∃ (i : F.I.Idx) (a b : (F.obj i).Carrier), incl F i a = x ∧ incl F i b = y := by
  obtain ⟨i, a, rfl⟩ := reprQ F x
  obtain ⟨j, b, rfl⟩ := reprQ F y
  obtain ⟨k, s, t⟩ := F.I.directed i j
  exact ⟨k, _, _, inclMap F s a, inclMap F t b⟩

private theorem agree {i j : F.I.Idx} {a : (F.obj i).Carrier} {b : (F.obj j).Carrier}
    (e : incl F i a = incl F j b) :
    ∃ l : F.I.Idx, F.I.le i l ∧ F.I.le j l ∧
      ∀ (k : F.I.Idx), F.I.le l k → ∀ (s : F.I.le i k) (t : F.I.le j k),
        (F.map s).toFun a = (F.map t).toFun b := by
  obtain ⟨l, u, v, h⟩ := insEq (mapDirDiag freeMonAdj.R F) (i := i) (j := j)
    (x := a) (y := b) e
  refine ⟨l, u, v, ?_⟩
  intro k p s t
  exact (congrArg (fun m => m.toFun a) (F.map_comp u p)).trans
    ((congrArg (F.map p).toFun h).trans (congrArg (fun m => m.toFun b) (F.map_comp v p)).symm)

private theorem mulMap {i k : F.I.Idx} (s : F.I.le i k) (a b : (F.obj i).Carrier) :
    incl F i ((F.obj i).mul a b) =
      incl F k ((F.obj k).mul ((F.map s).toFun a) ((F.map s).toFun b)) :=
  (inclMap F s _).symm.trans (congrArg (incl F k) ((F.map s).map_mul a b))

private theorem productExists (x y : Q F) :
    ∃ z : Q F, ∀ (j : F.I.Idx) (c d : (F.obj j).Carrier),
      incl F j c = x → incl F j d = y → z = incl F j ((F.obj j).mul c d) := by
  obtain ⟨i, a, b, rfl, rfl⟩ := pair F x y
  refine ⟨incl F i ((F.obj i).mul a b), ?_⟩
  intro j c d hx hy
  obtain ⟨l, u, v, hl⟩ := agree F hx.symm
  obtain ⟨m, _, _, hm⟩ := agree F hy.symm
  obtain ⟨k, p, q⟩ := F.I.directed l m
  have s := F.I.le_trans u p
  have t := F.I.le_trans v p
  rw [mulMap F s a b, mulMap F t c d, hl k p s t, hm k q s t]

private noncomputable def prodQ (x y : Q F) : Q F :=
  Classical.choose (productExists F x y)

private theorem prodIncl (i : F.I.Idx) (a b : (F.obj i).Carrier) :
    prodQ F (incl F i a) (incl F i b) = incl F i ((F.obj i).mul a b) :=
  Classical.choose_spec (productExists F _ _) i a b rfl rfl

private def oneQ : Q F := incl F F.I.base (F.obj F.I.base).one

private theorem inclOne (i : F.I.Idx) : incl F i (F.obj i).one = oneQ F := by
  obtain ⟨k, s, t⟩ := F.I.directed i F.I.base
  unfold oneQ
  rw [← inclMap F s, ← inclMap F t, (F.map s).map_one, (F.map t).map_one]

private theorem triple (x y z : Q F) :
    ∃ (i : F.I.Idx) (a b c : (F.obj i).Carrier),
      incl F i a = x ∧ incl F i b = y ∧ incl F i c = z := by
  obtain ⟨i, a, b, rfl, rfl⟩ := pair F x y
  obtain ⟨j, c, rfl⟩ := reprQ F z
  obtain ⟨k, s, t⟩ := F.I.directed i j
  exact ⟨k, _, _, _, inclMap F s a, inclMap F s b, inclMap F t c⟩

private noncomputable def monObj : MonoidData where
  Carrier := Q F
  one := oneQ F
  mul := prodQ F
  one_mul := by
    intro x
    obtain ⟨i, a, rfl⟩ := reprQ F x
    rw [← inclOne F i, prodIncl, (F.obj i).one_mul]
  mul_one := by
    intro x
    obtain ⟨i, a, rfl⟩ := reprQ F x
    rw [← inclOne F i, prodIncl, (F.obj i).mul_one]
  mul_assoc := by
    intro x y z
    obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := triple F x y z
    rw [prodIncl, prodIncl, prodIncl, prodIncl, (F.obj i).mul_assoc]

private noncomputable def monCone : Cocone monCat F where
  apex := monObj F
  ι := fun i => ⟨incl F i, inclOne F i, fun a b => (prodIncl F i a b).symm⟩
  comm := fun h => homExt (funext (inclMap F h))

private theorem underlying :
    IsColimit setCat (mapDirDiag freeMonAdj.R F) (mapCocone freeMonAdj.R F (monCone F)) :=
  setColim (mapDirDiag freeMonAdj.R F)

private theorem monLift (c : Cocone monCat F) :
    ∃ r : monCat.Hom (monCone F).apex c.apex,
      ∀ i, monCat.comp r ((monCone F).ι i) = c.ι i := by
  obtain ⟨m, hm, _⟩ := underlying F (mapCocone freeMonAdj.R F c)
  have e (i : F.I.Idx) (a : (F.obj i).Carrier) : m (incl F i a) = (c.ι i).toFun a :=
    congrFun (hm i) a
  refine ⟨⟨m, (e F.I.base _).trans (c.ι F.I.base).map_one, ?_⟩, fun i => homExt (hm i)⟩
  intro x y
  change m (prodQ F x y) = c.apex.mul (m x) (m y)
  obtain ⟨i, a, b, rfl, rfl⟩ := pair F x y
  rw [prodIncl, e, e, e, (c.ι i).map_mul]

end Monoids

private theorem forget : PreservesFilteredColimits freeMonAdj.R := by
  intro F c hc d
  obtain ⟨r, hr⟩ := monLift F c
  obtain ⟨s, hs, e⟩ := split hc (monCone F) r hr
  obtain ⟨m, hm, u⟩ := underlying F d
  refine ⟨fun x => m (s.toFun x), ?_, ?_⟩
  · intro i
    funext x
    exact (congrArg m (congrFun (congrArg MonHom.toFun (hs i)) x)).trans (congrFun (hm i) x)
  · intro g hg
    have eq : (fun x => g (r.toFun x)) = m := by
      apply u
      intro i
      funext x
      exact (congrArg g (congrFun (congrArg MonHom.toFun (hr i)) x)).trans (congrFun (hg i) x)
    funext x
    exact (congrArg g (congrFun (congrArg MonHom.toFun e) x)).symm.trans (congrFun eq (s.toFun x))

private def natOrder : DirectedPoset where
  Idx := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  base := 0
  directed := fun i j => ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

private def segments : DirDiag setCat where
  I := natOrder
  obj := fun n => Fin n
  map := fun h x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def natCone : Cocone setCat segments where
  apex := Nat
  ι := fun _ x => x.val
  comm := fun _ => rfl

private theorem natColim : IsColimit setCat segments natCone := by
  intro d
  refine ⟨fun k : Nat => d.ι (Nat.succ k) ⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
  · intro n
    funext x
    have h : segments.I.le (Nat.succ x.val) n := Nat.succ_le_of_lt x.isLt
    exact (congrFun (d.comm h) ⟨x.val, Nat.lt_succ_self x.val⟩).symm
  · intro m hm
    funext k
    exact congrFun (hm (Nat.succ k)) ⟨k, Nat.lt_succ_self k⟩

private theorem natLarge : ¬ IsCompact setCat Nat := by
  intro h
  obtain ⟨n, g, hg⟩ := (h segments natCone natColim).1 (setCat.id Nat)
  have e : (g n).val = n := congrFun hg n
  exact Nat.ne_of_lt (g n).isLt e

private theorem freeColim :
    IsColimit monCat (mapDirDiag freeMonAdj.L segments)
      (mapCocone freeMonAdj.L segments natCone) := by
  intro d
  let c : Cocone setCat segments := {
    apex := d.apex.Carrier
    ι := fun i => freeMonAdj.toRight (d.ι i)
    comm := fun h => by
      funext x
      exact congrFun (congrArg MonHom.toFun (d.comm h)) [x]
  }
  obtain ⟨m, hm, u⟩ := natColim c
  refine ⟨freeMonAdj.toLeft (Y := d.apex) m, ?_, ?_⟩
  · intro n
    apply right_inj freeMonAdj (X := segments.obj n) (Y := d.apex)
    funext x
    exact (d.apex.mul_one (m x.val)).trans (congrFun (hm n) x)
  · intro g hg
    have e : freeMonAdj.toRight (X := Nat) g = m := by
      apply u
      intro i
      funext x
      exact congrFun (congrArg MonHom.toFun (hg i)) [x]
    exact (freeMonAdj.left_inv (X := Nat) g).symm.trans
      (congrArg (freeMonAdj.toLeft (X := Nat) (Y := d.apex)) e)

private theorem freeLarge : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro h
  obtain ⟨n, g, hg⟩ := (h _ _ freeColim).1 (monCat.id (freeMonAdj.L.obj Nat))
  have e : List.map (Fin.val (n := n)) (g.toFun [n]) = [n] :=
    congrFun (congrArg MonHom.toFun hg) [n]
  cases he : g.toFun [n] with
  | nil =>
    rw [he] at e
    cases e
  | cons a l =>
    rw [he] at e
    have t : a.val = n := (List.cons.inj e).1
    exact Nat.ne_of_lt a.isLt t

end CompactProof

open CompactProof

theorem OMA.solution : type_of% @OMA.S_mo_468629.main := by
  refine ⟨adjCompact, ?_, characterization, forget, unitCompact,
    adjCompact setCat monCat freeMonAdj forget PUnit unitCompact, natLarge, freeLarge⟩
  intro C
  exact ⟨initial C, coprod C, coeq C, pushout C, retract C⟩
