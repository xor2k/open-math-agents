import OMAStatements.S_mo_471905

namespace OMA.ActionProof

open OMA.S_mo_471905

universe u v
variable {J : Type v} {D : J → Type u} {G H : SmoothGroupoid D}

private lemma regular_ext {X Y : Presentation G} {a b : RegularMap X Y}
    (hb : a.base = b.base) (hl : a.label = b.label) : a = b := by
  cases a
  cases b
  cases hb
  cases hl
  rfl

private lemma mul_right (g : G.Arr.Pt) (x : G.Obj.Pt) (h : G.src g = x)
    (e : G.src g = G.tgt (G.unit x)) :
    G.mul g (G.unit x) e = g := by
  subst x
  exact G.mul_unit g

private lemma mul_left (g : G.Arr.Pt) (x : G.Obj.Pt) (h : G.tgt g = x)
    (e : G.src (G.unit x) = G.tgt g) :
    G.mul (G.unit x) g e = g := by
  subst x
  exact G.unit_mul g

private lemma eval_atlas (X : Presentation G) (x : X.base.Pt) :
    (evaluate X x).comp (overAtlas X) = overAtlas (atPoint (X.obj x)) := by
  refine regular_ext ?_ ?_
  · rfl
  · funext z
    exact mul_right (G.unit (X.obj x)) (X.obj x) (G.src_unit _) _

private lemma eval_square {X Y : Presentation G} (a : RegularMap X Y) (x : X.base.Pt) :
    (evaluate X x).comp a =
      (pointArrow (a.label x) (a.src x) (a.tgt x)).comp (evaluate Y (a.base x)) := by
  refine regular_ext ?_ ?_
  · rfl
  · funext z
    exact (mul_right _ _ (a.src x) _).trans (mul_left _ _ (a.tgt x) _).symm

private lemma lift_eq {X Y : Presentation G} {a : RegularMap X Y}
    {P : RightBundle H X.base} {Q : RightBundle H Y.base} (m : ImageMap a P Q)
    {x : X.base.Pt} {q : Q.total.Pt} {e : Q.proj q = a.base x}
    (r : P.total.Pt) (hx : P.proj r = x) (hq : m.hom r = q) :
    m.lift x q e = r := by
  subst x
  subst q
  exact m.lift_hom r

private lemma point_formula (F : StackMap G H) {X Y : Presentation G}
    (a : RegularMap X Y) (x : X.base.Pt) (q : (F.obj X).total.Pt)
    (hq : (F.obj X).proj q = x) :
    pointTransport F (a.label x) (a.src x) (a.tgt x)
      ((F.map (overAtlas X)).hom q) ((F.map (overAtlas X)).covers q |>.trans
        (congrArg X.obj hq)) =
      (F.map (overAtlas Y)).hom ((F.map a).hom q) := by
  let m := F.map (evaluate X x)
  let r := m.lift PUnit.unit q hq
  have hr : m.hom r = q := m.hom_lift _ _ _
  have hs : (F.map (overAtlas (atPoint (X.obj x)))).hom r =
      (F.map (overAtlas X)).hom q := by
    rw [← eval_atlas, F.map_comp, hr]
  have hl := lift_eq (F.map (overAtlas (atPoint (X.obj x)))) r
      (Subsingleton.elim _ PUnit.unit) hs
      (e := ((F.map (overAtlas X)).covers q).trans (congrArg X.obj hq))
  simp only [pointTransport]
  erw [hl]
  erw [← eval_atlas Y (a.base x), F.map_comp,
    ← F.map_comp (pointArrow (a.label x) (a.src x) (a.tgt x)) (evaluate Y (a.base x)),
    ← eval_square, F.map_comp, hr]

private def transport (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).total.Pt :=
  (F.map (overAtlas (target G))).hom
    ((F.map (universal G)).hom ((F.map (overAtlas (source G))).lift g p e))

private lemma transport_covers (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).proj (transport F g p e) = G.tgt g := by
  unfold transport
  rw [(F.map (overAtlas (target G))).covers]
  change G.tgt ((F.obj (target G)).proj _) = G.tgt g
  rw [(F.map (universal G)).covers]
  change G.tgt ((F.obj (source G)).proj _) = G.tgt g
  exact congrArg G.tgt ((F.map (overAtlas (source G))).lift_proj g p e)

private lemma point_congr (F : StackMap G H) (g : G.Arr.Pt)
    {x y : G.Obj.Pt} (hs : G.src g = x) (ht : G.tgt g = y)
    {p q : (atlasBundle F).total.Pt} (h : p = q)
    (ep : (atlasBundle F).proj p = x) (eq : (atlasBundle F).proj q = x) :
    pointTransport F g hs ht p ep = pointTransport F g hs ht q eq := by
  subst q
  rfl

private lemma transport_point (F : StackMap G H) (g : G.Arr.Pt) {x y : G.Obj.Pt}
    (hs : G.src g = x) (ht : G.tgt g = y) (p : (atlasBundle F).total.Pt)
    (e : (atlasBundle F).proj p = x) :
    transport F g p (e.trans hs.symm) = pointTransport F g hs ht p e := by
  subst x
  subst y
  let m := F.map (overAtlas (source G))
  let q := m.lift g p e
  have hp : m.hom q = p := m.hom_lift _ _ _
  have h := point_formula F (universal G) g q (m.lift_proj _ _ _)
  change pointTransport F g rfl rfl (m.hom q) _ = _ at h
  exact h.symm.trans (point_congr F g rfl rfl hp _ e)

private lemma point_unit (F : StackMap G H) (x : G.Obj.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = x) :
    pointTransport F (G.unit x) (G.src_unit x) (G.tgt_unit x) p e = p := by
  have hi : pointArrow (G.unit x) (G.src_unit x) (G.tgt_unit x) =
      RegularMap.id (atPoint x) := regular_ext rfl rfl
  simp only [pointTransport]
  erw [hi, F.map_id]
  exact (F.map (overAtlas (atPoint x))).hom_lift _ _ _

private lemma point_mul (F : StackMap G H) {x y z : G.Obj.Pt} (g h : G.Arr.Pt)
    (hs : G.src h = x) (ht : G.tgt h = y) (gs : G.src g = y) (gt : G.tgt g = z)
    (p : (atlasBundle F).total.Pt) (ep : (atlasBundle F).proj p = x)
    (eq : (atlasBundle F).proj (pointTransport F h hs ht p ep) = y) :
    pointTransport F g gs gt (pointTransport F h hs ht p ep) eq =
      pointTransport F (G.mul g h (gs.trans ht.symm))
        ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) p ep := by
  have hc : (pointArrow h hs ht).comp (pointArrow g gs gt) =
      pointArrow (G.mul g h (gs.trans ht.symm))
        ((G.src_mul _ _ _).trans hs) ((G.tgt_mul _ _ _).trans gt) :=
    regular_ext rfl rfl
  simp only [pointTransport] at eq ⊢
  erw [lift_eq (F.map (overAtlas (atPoint y))) _
    (Subsingleton.elim _ _) rfl, ← F.map_comp (pointArrow h hs ht) (pointArrow g gs gt), hc]

private lemma transport_anchor (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g) :
    (atlasBundle F).anchor (transport F g p e) = (atlasBundle F).anchor p := by
  let m := F.map (overAtlas (source G))
  let n := F.map (universal G)
  let k := F.map (overAtlas (target G))
  let q := m.lift g p e
  exact (k.anchor (n.hom q)).trans ((n.anchor q).trans
    ((m.anchor q).symm.trans (congrArg (atlasBundle F).anchor (m.hom_lift g p e))))

private lemma right_congr {X : Space D} (B : RightBundle H X) (h : H.Arr.Pt)
    {p q : B.total.Pt} (hp : p = q)
    (ep : H.tgt h = B.anchor p) (eq : H.tgt h = B.anchor q) :
    B.act p h ep = B.act q h eq := by
  subst q
  rfl

private lemma transport_commute (F : StackMap G H) (g : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : (atlasBundle F).proj p = G.src g)
    (h : H.Arr.Pt) (d : H.tgt h = (atlasBundle F).anchor p) :
    transport F g ((atlasBundle F).act p h d) (((atlasBundle F).act_proj p h d).trans e) =
      (atlasBundle F).act (transport F g p e) h (d.trans (transport_anchor F g p e).symm) := by
  let P := F.obj (source G)
  let Q := F.obj (target G)
  let B := atlasBundle F
  let m := F.map (overAtlas (source G))
  let n := F.map (universal G)
  let k := F.map (overAtlas (target G))
  let q := m.lift g p e
  have hp : m.hom q = p := m.hom_lift g p e
  have dh : H.tgt h = P.anchor q :=
    d.trans ((congrArg B.anchor hp).symm.trans (m.anchor q))
  have he : m.hom (P.act q h dh) = B.act p h d :=
    (m.equivariant q h dh).trans (right_congr B h hp _ d)
  have hl := lift_eq m (P.act q h dh)
    ((P.act_proj q h dh).trans (m.lift_proj g p e)) he
    (e := (B.act_proj p h d).trans e)
  change k.hom (n.hom (m.lift g (B.act p h d) _)) = _
  calc
    _ = k.hom (n.hom (P.act q h dh)) := congrArg (k.hom ∘ n.hom) hl
    _ = k.hom (Q.act (n.hom q) h _) := congrArg k.hom (n.equivariant q h dh)
    _ = _ := k.equivariant (n.hom q) h _

private lemma transport_mul (F : StackMap G H) (g h : G.Arr.Pt)
    (p : (atlasBundle F).total.Pt) (e : G.src g = G.tgt h)
    (d : (atlasBundle F).proj p = G.src h) :
    transport F g (transport F h p d) ((transport_covers F h p d).trans e.symm) =
      transport F (G.mul g h e) p (d.trans (G.src_mul _ _ _).symm) := by
  let q := pointTransport F h rfl rfl p d
  have hq : transport F h p d = q := transport_point F h rfl rfl p d
  have es : (atlasBundle F).proj q = G.tgt h :=
    (congrArg (atlasBundle F).proj hq).symm.trans (transport_covers F h p d)
  calc
    _ = pointTransport F g e rfl (transport F h p d) (transport_covers F h p d) :=
      transport_point F g e rfl _ _
    _ = pointTransport F g e rfl q es := point_congr F g e rfl hq _ _
    _ = pointTransport F (G.mul g h e) (G.src_mul _ _ _) (G.tgt_mul _ _ _) p d :=
      point_mul F g h rfl rfl e rfl p d es
    _ = _ := (transport_point F (G.mul g h e) (G.src_mul _ _ _) (G.tgt_mul _ _ _) p d).symm

end OMA.ActionProof

open OMA.S_mo_471905 OMA.ActionProof

theorem OMA.solution : type_of% @OMA.S_mo_471905.main := by
  intro J D G H F
  refine ⟨{
    act := transport F
    smooth := ?_
    covers := transport_covers F
    unit := ?_
    mul := transport_mul F
    anchor := transport_anchor F
    commute := transport_commute F
    induced := fun g p e => transport_point F g rfl rfl p e
  }⟩
  · intro j g p e hg hp
    exact (F.map (overAtlas (target G))).smooth j _
      ((F.map (universal G)).smooth j _
        ((F.map (overAtlas (source G))).lift_smooth j g p e hg hp))
  · intro p
    let x := (atlasBundle F).proj p
    exact (transport_point F (G.unit x) (G.src_unit x) (G.tgt_unit x) p rfl).trans
      (point_unit F x p rfl)
