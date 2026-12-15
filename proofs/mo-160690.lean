import OMAStatements.S_mo_160690

open OMA.S_mo_160690

namespace Recognition

variable {X : TwoTruncatedQuasicat} {x y z : X.S0}

/-- Four triangles bounding a tetrahedron, in face order. -/
private def T (X : TwoTruncatedQuasicat) (a b c d : X.S2) : Prop :=
  ∃ t : X.S3, X.d3_0 t = a ∧ X.d3_1 t = b ∧ X.d3_2 t = c ∧ X.d3_3 t = d

section
variable {a b c d e f g h i j : X.S2}

private theorem unique1 (p : T X a b c d) (q : T X a e c d) : b = e := by
  obtain ⟨s, s0, s1, s2, s3⟩ := p
  obtain ⟨t, t0, t1, t2, t3⟩ := q
  have st := X.fill3_1_uniq s t (s0.trans t0.symm) (s2.trans t2.symm) (s3.trans t3.symm)
  exact s1.symm.trans ((congrArg X.d3_1 st).trans t1)

private theorem unique2 (p : T X a b c d) (q : T X a b e d) : c = e := by
  obtain ⟨s, s0, s1, s2, s3⟩ := p
  obtain ⟨t, t0, t1, t2, t3⟩ := q
  have st := X.fill3_2_uniq s t (s0.trans t0.symm) (s1.trans t1.symm) (s3.trans t3.symm)
  exact s2.symm.trans ((congrArg X.d3_2 st).trans t2)

private theorem horn1 (p : T X a b c d) (q : T X b e h j)
    (r : T X c f h i) (s : T X d g j i) : T X a e f g := by
  obtain ⟨u, rfl, rfl, rfl, rfl⟩ := p
  obtain ⟨v, v0, rfl, rfl, rfl⟩ := q
  obtain ⟨w, w0, rfl, w2, rfl⟩ := r
  obtain ⟨t, t0, rfl, t2, t3⟩ := s
  exact X.horn4_1_fill u v w t v0 w0 t0 w2 t2 t3

private theorem horn2 (p : T X a b c d) (q : T X a e f g)
    (r : T X c f h i) (s : T X d g j i) : T X b e h j := by
  obtain ⟨u, rfl, rfl, rfl, rfl⟩ := p
  obtain ⟨v, v0, rfl, rfl, rfl⟩ := q
  obtain ⟨w, w0, w1, rfl, rfl⟩ := r
  obtain ⟨t, t0, t1, rfl, t3⟩ := s
  exact X.horn4_2_fill u v w t v0 w0 t0 w1 t1 t3

private theorem edges1 (p : T X a b c d) :
    X.d2_2 b = X.d2_1 d ∧ X.d2_1 b = X.d2_1 c ∧ X.d2_0 b = X.d2_0 a := by
  obtain ⟨t, rfl, rfl, rfl, rfl⟩ := p
  exact ⟨(X.d2_1_d3_3 t).symm, (X.d2_1_d3_2 t).symm, X.d2_0_d3_1 t⟩

private theorem edges2 (p : T X a b c d) :
    X.d2_2 c = X.d2_2 d ∧ X.d2_1 c = X.d2_1 b ∧ X.d2_0 c = X.d2_1 a := by
  obtain ⟨t, rfl, rfl, rfl, rfl⟩ := p
  exact ⟨(X.d2_2_d3_3 t).symm, X.d2_1_d3_2 t, X.d2_0_d3_2 t⟩

private def face1 (X : TwoTruncatedQuasicat) (a c d : X.S2)
    (u : X.d2_0 c = X.d2_1 a) (v : X.d2_0 d = X.d2_2 a) (w : X.d2_2 d = X.d2_2 c) :
    {b // T X a b c d} :=
  ⟨_, X.fill3_1 a c d u v w, X.fill3_1_d0 _ _ _ _ _ _, rfl,
    X.fill3_1_d2 _ _ _ _ _ _, X.fill3_1_d3 _ _ _ _ _ _⟩

private def face2 (X : TwoTruncatedQuasicat) (a b d : X.S2)
    (u : X.d2_0 b = X.d2_0 a) (v : X.d2_0 d = X.d2_2 a) (w : X.d2_1 d = X.d2_2 b) :
    {c // T X a b c d} :=
  ⟨_, X.fill3_2 a b d u v w, X.fill3_2_d0 _ _ _ _ _ _, X.fill3_2_d1 _ _ _ _ _ _,
    rfl, X.fill3_2_d3 _ _ _ _ _ _⟩

private theorem deg0 (X : TwoTruncatedQuasicat) (a : X.S2) :
    T X a a (X.s1_0 (X.d2_1 a)) (X.s1_0 (X.d2_2 a)) :=
  ⟨_, X.d3_0_s2_0 a, X.d3_1_s2_0 a, X.d3_2_s2_0 a, X.d3_3_s2_0 a⟩

private theorem deg1 (X : TwoTruncatedQuasicat) (a : X.S2) :
    T X (X.s1_0 (X.d2_0 a)) a a (X.s1_1 (X.d2_2 a)) :=
  ⟨_, X.d3_0_s2_1 a, X.d3_1_s2_1 a, X.d3_2_s2_1 a, X.d3_3_s2_1 a⟩

private theorem deg2 (X : TwoTruncatedQuasicat) (a : X.S2) :
    T X (X.s1_1 (X.d2_0 a)) (X.s1_1 (X.d2_1 a)) a a :=
  ⟨_, X.d3_0_s2_2 a, X.d3_1_s2_2 a, X.d3_2_s2_2 a, X.d3_3_s2_2 a⟩

end

section
variable {f g h k : Arrow1 X x y}

private theorem cellExt {p q : Cell2 X f g} (e : p.simp = q.simp) : p = q := by
  cases p
  cases q
  cases e
  rfl

private def unitCell (f : Arrow1 X x y) : Cell2 X f f :=
  ⟨X.s1_1 f.edge, X.d2_2_s1_1 _, X.d2_1_s1_1 _, by rw [X.d2_0_s1_1, f.tgt]⟩

private def vert (b : Cell2 X g h) (a : Cell2 X f g) :
    {c : Cell2 X f h // T X (X.s1_1 (X.s0_0 y)) b.simp c.simp a.simp} := by
  let t := face2 X (X.s1_1 (X.s0_0 y)) b.simp a.simp
    (by rw [b.deg_edge, X.d2_0_s1_1, X.d1_0_s0_0])
    (by rw [a.deg_edge, X.d2_2_s1_1])
    (a.tgt_edge.trans b.src_edge.symm)
  have e := edges2 t.property
  exact ⟨⟨t.val, e.1.trans a.src_edge, e.2.1.trans b.tgt_edge,
    e.2.2.trans (X.d2_1_s1_1 _)⟩, t.property⟩

private def homOps (X : TwoTruncatedQuasicat) (x y : X.S0) :
    CatOps (Arrow1 X x y) (Cell2 X) where
  id := unitCell
  comp b a := (vert b a).val
  id_comp := by
    intro f g a
    have p := deg2 X a.simp
    rw [a.deg_edge, a.tgt_edge] at p
    exact cellExt (unique2 (vert (unitCell g) a).property p)
  comp_id := by
    intro f g a
    have p := deg1 X a.simp
    rw [a.deg_edge, a.src_edge, ← X.s1_1_s0_0] at p
    exact cellExt (unique2 (vert a (unitCell f)).property p)
  comp_assoc := by
    intro f g h k c b a
    have p := deg2 X (X.s1_1 (X.s0_0 y))
    rw [X.d2_0_s1_1, X.d1_0_s0_0, X.d2_1_s1_1] at p
    exact cellExt (unique2 (horn2 p (vert c b).property
      (vert (vert c b).val a).property (vert b a).property)
      (vert c (vert b a).val).property)

private theorem leftInv (a : Cell2 X f g) :
    ∃ b : Cell2 X g f, (homOps X x y).comp b a = unitCell f := by
  let t := face1 X (X.s1_1 (X.s0_0 y)) (X.s1_1 f.edge) a.simp
    (by rw [X.d2_0_s1_1, f.tgt, X.d2_1_s1_1])
    (by rw [a.deg_edge, X.d2_2_s1_1])
    (by rw [a.src_edge, X.d2_2_s1_1])
  have e := edges1 t.property
  let b : Cell2 X g f := ⟨t.val, e.1.trans a.tgt_edge, e.2.1.trans (X.d2_1_s1_1 _),
    by rw [e.2.2, X.d2_0_s1_1, X.d1_0_s0_0]⟩
  exact ⟨b, cellExt (unique2 (vert b a).property t.property)⟩

private theorem invertible (a : Cell2 X f g) :
    Nonempty (Iso (homOps X x y).toCat f g) := by
  let H := homOps X x y
  obtain ⟨b, ba⟩ := leftInv a
  obtain ⟨c, cb⟩ := leftInv b
  change H.comp b a = H.id f at ba
  change H.comp c b = H.id g at cb
  have ca : c = a := by
    calc
      c = H.comp c (H.id f) := (H.comp_id c).symm
      _ = H.comp c (H.comp b a) := by rw [ba]
      _ = H.comp (H.comp c b) a := (H.comp_assoc c b a).symm
      _ = a := by rw [cb, H.id_comp]
  subst c
  exact ⟨⟨a, b, cb, ba⟩⟩
end

section
variable {s t u : CompSpec X x y z}

private abbrev PairHom (s t : CompSpec X x y z) :=
  Cell2 X s.edge12 t.edge12 × Cell2 X s.edge01 t.edge01

private def specOps (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    CatOps (CompSpec X x y z) PairHom where
  id s := (unitCell s.edge12, unitCell s.edge01)
  comp b a := ((vert b.1 a.1).val, (vert b.2 a.2).val)
  id_comp a := Prod.ext ((homOps X y z).id_comp a.1) ((homOps X x y).id_comp a.2)
  comp_id a := Prod.ext ((homOps X y z).comp_id a.1) ((homOps X x y).comp_id a.2)
  comp_assoc c b a := Prod.ext ((homOps X y z).comp_assoc c.1 b.1 a.1)
    ((homOps X x y).comp_assoc c.2 b.2 a.2)

/-- First change the short edge at the source, then compare the long edges. -/
private def liftPair (s t : CompSpec X x y z) (m : PairHom s t) :
    {q : Cell2 X s.edge02 t.edge02 // ∃ r : X.S2,
      T X (X.s1_0 t.edge12.edge) t.simp r m.2.simp ∧ T X m.1.simp q.simp r s.simp} := by
  let r := face2 X (X.s1_0 t.edge12.edge) t.simp m.2.simp
    (X.d2_0_s1_0 _).symm
    (by rw [m.2.deg_edge, X.d2_2_s1_0, t.edge12.src])
    m.2.tgt_edge
  have er := edges2 r.property
  let q := face1 X m.1.simp r.val s.simp
    (er.2.2.trans ((X.d2_1_s1_0 _).trans m.1.tgt_edge.symm))
    m.1.src_edge.symm (er.1.trans m.2.src_edge).symm
  have eq := edges1 q.property
  exact ⟨⟨q.val, eq.1, eq.2.1.trans er.2.1, eq.2.2.trans m.1.deg_edge⟩,
    r.val, r.property, q.property⟩

private theorem liftId (s : CompSpec X x y z) :
    (liftPair s s ((specOps X x y z).id s)).val = unitCell s.edge02 := by
  obtain ⟨r, p, q⟩ := (liftPair s s ((specOps X x y z).id s)).property
  have e : r = s.simp := unique2 p (deg1 X s.simp)
  subst r
  exact cellExt (unique1 q (deg2 X s.simp))

private theorem liftComp (s t u : CompSpec X x y z) (b : PairHom t u) (a : PairHom s t) :
    (liftPair s u ((specOps X x y z).comp b a)).val =
      (vert (liftPair t u b).val (liftPair s t a).val).val := by
  obtain ⟨r, pr, qr⟩ := (liftPair s t a).property
  obtain ⟨v, pv, qv⟩ := (liftPair t u b).property
  obtain ⟨w, pw, qw⟩ := (liftPair s u ((specOps X x y z).comp b a)).property
  have ev := edges2 pv
  let l := face2 X (X.s1_0 u.edge12.edge) v a.2.simp
    (ev.2.2.trans ((X.d2_1_s1_0 _).trans (X.d2_0_s1_0 _).symm))
    (by rw [a.2.deg_edge, X.d2_2_s1_0, u.edge12.src])
    (a.2.tgt_edge.trans (ev.1.trans b.2.src_edge).symm)
  have p := deg0 X (X.s1_0 u.edge12.edge)
  rw [X.d2_1_s1_0, X.d2_2_s1_0, u.edge12.src, ← X.s1_1_s0_0] at p
  have ew : w = l.val := unique2 pw (horn2 p pv l.property (vert b.2 a.2).property)
  subst w
  have d := deg0 X b.1.simp
  rw [b.1.tgt_edge, b.1.src_edge] at d
  have ql := horn2 d qv l.property pr
  have result := horn1 (vert b.1 a.1).property ql qw qr
  exact cellExt (unique2 result (vert (liftPair t u b).val (liftPair s t a).val).property)

private theorem arrowExt {f g : Arrow1 X x y} (e : f.edge = g.edge) : f = g := by
  cases f
  cases g
  cases e
  rfl

private def spanOf (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    Anafunctor (prodCat (homOps X y z).toCat (homOps X x y).toCat)
      (homOps X x z).toCat where
  Spec := (specOps X x y z).toCat
  p := {
    obj := fun s => (s.edge12, s.edge01)
    map := fun m => m
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  q := {
    obj := fun s => s.edge02
    map := fun {s t} m => (liftPair s t m).val
    map_id := liftId
    map_comp := fun {s t u} b a => liftComp s t u b a }
  p_ffsurj := {
    surj_obj := by
      rintro ⟨g, f⟩
      obtain ⟨r, hf, hg⟩ := X.horn2_1_exists f.edge g.edge (f.tgt.trans g.src.symm)
      let s : CompSpec X x y z := ⟨r, by rw [hf, f.src], by rw [hf, f.tgt], by rw [hg, g.tgt]⟩
      exact ⟨s, Prod.ext (arrowExt (f := s.edge12) hg) (arrowExt (f := s.edge01) hf)⟩
    full := fun f => ⟨f, rfl⟩
    faithful := fun _ _ h => h }

end

private theorem assocIso (X : TwoTruncatedQuasicat) (x y z w : X.S0)
    (a : CompSpec X x y z) (b : CompSpec X x z w)
    (c : CompSpec X y z w) (d : CompSpec X x y w)
    (h₁ : a.edge01 = d.edge01) (h₂ : a.edge12 = c.edge01)
    (h₃ : b.edge12 = c.edge12) (h₄ : b.edge01 = a.edge02)
    (h₅ : d.edge12 = c.edge02) :
    Nonempty (Iso (homOps X x w).toCat b.edge02 d.edge02) := by
  let r := face2 X c.simp b.simp a.simp (congrArg Arrow1.edge h₃)
    (congrArg Arrow1.edge h₂) (congrArg Arrow1.edge h₄.symm)
  have er := edges2 r.property
  let q := face1 X (X.s1_1 d.edge12.edge) d.simp r.val
    (X.d2_1_s1_1 _).symm
    (er.2.2.trans ((congrArg Arrow1.edge h₅.symm).trans (X.d2_2_s1_1 _).symm))
    (er.1.trans (congrArg Arrow1.edge h₁))
  have e := edges1 q.property
  exact invertible (X := X) (f := b.edge02) (g := d.edge02)
    ⟨q.val, e.1.trans er.2.1, e.2.1, by rw [e.2.2, X.d2_0_s1_1, d.edge12.tgt]⟩

section
variable {A B : Cat}

private def eqHom (A : Cat) {a b : A.Obj} (e : a = b) : A.Hom a b := by
  cases e
  exact A.id a

private theorem eqInv (A : Cat) {a b : A.Obj} (e : a = b) :
    A.comp (eqHom A e) (eqHom A e.symm) = A.id b := by
  cases e
  exact A.id_comp _

private theorem square (A : Cat) {a b a₁ b₁ a₂ b₂ : A.Obj}
    (e : a₁ = a) (f : b₁ = b) (g : a₂ = a) (h : b₂ = b)
    (m : A.Hom a b) (u : A.Hom a₁ b₁) (v : A.Hom a₂ b₂)
    (hu : e ▸ f ▸ u = m) (hv : g ▸ h ▸ v = m) :
    A.comp (eqHom A (f.trans h.symm)) u = A.comp v (eqHom A (e.trans g.symm)) := by
  cases e
  cases f
  cases g
  cases h
  change u = m at hu
  change v = m at hv
  exact (A.id_comp u).trans ((hu.trans hv.symm).trans (A.comp_id v).symm)

private def imageIso (F : Anafunctor A B) {s t : F.Spec.Obj} (e : F.p.obj s = F.p.obj t)
    (u : F.Spec.Hom s t) (v : F.Spec.Hom t s)
    (hu : F.p.map u = eqHom A e) (hv : F.p.map v = eqHom A e.symm) :
    Iso B (F.q.obj s) (F.q.obj t) where
  hom := F.q.map u
  inv := F.q.map v
  hom_inv := by
    have uv : F.Spec.comp u v = F.Spec.id t := by
      apply F.p_ffsurj.faithful
      rw [F.p.map_comp, F.p.map_id, hu, hv]
      exact eqInv A e
    rw [← F.q.map_comp, uv, F.q.map_id]
  inv_hom := by
    have vu : F.Spec.comp v u = F.Spec.id s := by
      apply F.p_ffsurj.faithful
      rw [F.p.map_comp, F.p.map_id, hv, hu]
      exact eqInv A e.symm
    rw [← F.q.map_comp, vu, F.q.map_id]

private theorem independent (F : Anafunctor A B)
    (lift : ∀ {s t}, A.Hom (F.p.obj s) (F.p.obj t) → F.Spec.Hom s t)
    (proj : ∀ {s t} (u : A.Hom (F.p.obj s) (F.p.obj t)), F.p.map (lift u) = u)
    (r s : AnafunctorSplitting F) :
    Nonempty (NatIso (compFunctor F.q r.sect) (compFunctor F.q s.sect)) := by
  let e (a : A.Obj) := (r.p_sect_obj a).trans (s.p_sect_obj a).symm
  let u (a : A.Obj) := lift (eqHom A (e a))
  let v (a : A.Obj) := lift (eqHom A (e a).symm)
  refine ⟨⟨fun a => imageIso F (e a) (u a) (v a) (proj _) (proj _), ?_⟩⟩
  intro a b m
  have sq : F.Spec.comp (u b) (r.sect.map m) = F.Spec.comp (s.sect.map m) (u a) := by
    apply F.p_ffsurj.faithful
    unfold u
    rw [F.p.map_comp, F.p.map_comp, proj, proj]
    exact square A (r.p_sect_obj a) (r.p_sect_obj b) (s.p_sect_obj a) (s.p_sect_obj b)
      m _ _ (r.p_sect_map m) (s.p_sect_map m)
  exact (F.q.map_comp (u b) (r.sect.map m)).symm.trans
    ((congrArg F.q.map sq).trans (F.q.map_comp (s.sect.map m) (u a)))

private theorem sameFiber (F : Anafunctor A B) (a : A.Obj) :
    (∃ s, F.p.obj s = a) ∧
    (∀ s t, F.p.obj s = a → F.p.obj t = a → Nonempty (Iso B (F.q.obj s) (F.q.obj t))) := by
  refine ⟨F.p_ffsurj.surj_obj a, ?_⟩
  intro s t hs ht
  have e := hs.trans ht.symm
  obtain ⟨u, hu⟩ := F.p_ffsurj.full (eqHom A e)
  obtain ⟨v, hv⟩ := F.p_ffsurj.full (eqHom A e.symm)
  exact ⟨imageIso F e u v hu hv⟩

end
end Recognition

open Recognition

theorem OMA.solution : type_of% @OMA.S_mo_160690.main := by
  constructor
  · intro X
    refine ⟨homOps X, spanOf X, ?_, ?_, assocIso X, ?_⟩
    · intro x y z
      exact ⟨specOps X x y z, rfl⟩
    · intro x y z s e
      exact ⟨rfl, rfl⟩
    · intro x y z
      exact independent (spanOf X x y z) (fun u => u) (fun _ => rfl)
  · intro A x y z g f
    exact sameFiber (A.Comp x y z) (g, f)
