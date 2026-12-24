import OMAStatements.S_mo_293519

open OMA.S_mo_293519
namespace Lift
noncomputable section
variable {K : Cat21} {I : Cat}

lemma cells {a b : K.Obj} {f g : K.Hom1 a b}
    (h : Quot.mk (Hom2Rel K a b) f = Quot.mk _ g) : Nonempty (K.Hom2 f g) :=
  @Quotient.exact _ ⟨Hom2Rel K a b, fun x => ⟨K.id2 x⟩,
    fun ⟨m⟩ => ⟨K.inv2 m⟩, fun ⟨m⟩ ⟨n⟩ => ⟨K.vcomp2 m n⟩⟩ f g h

lemma cancel {a b : K.Obj} {f g h : K.Hom1 a b}
    (p : K.Hom2 f g) {x y : K.Hom2 g h}
    (e : K.vcomp2 p x = K.vcomp2 p y) : x = y := by
  have t := congrArg (K.vcomp2 (K.inv2 p)) e
  rwa [← K.vcomp2_assoc, ← K.vcomp2_assoc, K.inv2_vcomp2, K.id2_vcomp2, K.id2_vcomp2] at t

def un {a b : K.Obj} {i : K.Hom1 a a} {j : K.Hom1 b b}
    (s : K.Hom2 (K.id1 a) i) (t : K.Hom2 (K.id1 b) j) (x : K.Hom1 a b) :=
  K.vcomp2 (K.inv2 (K.rwhisker s x)) (K.vcomp2 (K.lunit x)
    (K.vcomp2 (K.inv2 (K.runit x)) (K.lwhisker x t)))

lemma left {a b c d : K.Obj} {i : K.Hom1 a a} {j : K.Hom1 c c}
    (s : K.Hom2 (K.id1 a) i) (t : K.Hom2 (K.id1 c) j)
    (f : K.Hom1 a b) (g : K.Hom1 c d) (x : K.Hom1 a c) (y : K.Hom1 b d)
    (m : K.Hom2 (K.comp1 f y) (K.comp1 x g))
    (p : K.Hom2 (K.comp1 i f) f) (q : K.Hom2 (K.comp1 j g) g)
    (hp : K.vcomp2 (K.rwhisker s f) p = K.lunit f)
    (hq : K.vcomp2 (K.rwhisker t g) q = K.lunit g) :
    K.vcomp2 (K.rwhisker p y) m =
    K.vcomp2 (K.assoc i f y) (K.vcomp2 (K.lwhisker i m)
      (K.vcomp2 (K.inv2 (K.assoc i x g)) (K.vcomp2 (K.rwhisker (un s t x) g)
        (K.vcomp2 (K.assoc x j g) (K.lwhisker x q))))) := by
  apply cancel (K.rwhisker (K.rwhisker s f) y)
  rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, hp, ← K.lunit_comp,
    K.vcomp2_assoc, ← K.lunit_nat, ← K.vcomp2_assoc (K.rwhisker _ _),
    K.assoc_nat_l, K.vcomp2_assoc, ← K.vcomp2_assoc (K.rwhisker _ _),
    K.interchange, K.vcomp2_assoc]
  apply congrArg (K.vcomp2 _)
  apply congrArg (K.vcomp2 _)
  apply cancel (K.assoc (K.id1 a) x g)
  rw [← K.vcomp2_assoc (K.assoc _ _ _) (K.rwhisker _ _), ← K.assoc_nat_l s x g,
    K.vcomp2_assoc (K.rwhisker _ _), ← K.vcomp2_assoc (K.assoc i x g),
    K.vcomp2_inv2, K.id2_vcomp2, ← K.vcomp2_assoc (K.rwhisker _ _),
    ← K.rwhisker_vcomp2, un, ← K.vcomp2_assoc (K.rwhisker s x),
    K.vcomp2_inv2, K.id2_vcomp2, K.rwhisker_vcomp2, K.rwhisker_vcomp2]
  simp only [K.vcomp2_assoc]
  rw [← K.vcomp2_assoc (K.rwhisker (K.lwhisker _ _) _), K.assoc_nat_m,
    K.vcomp2_assoc, ← K.lwhisker_vcomp2, hq, K.triangle,
    ← K.rwhisker_vcomp2, K.inv2_vcomp2, K.rwhisker_id2, K.vcomp2_id2,
    K.lunit_comp]

lemma right {a b c d : K.Obj} {i : K.Hom1 b b} {j : K.Hom1 d d}
    (s : K.Hom2 (K.id1 b) i) (t : K.Hom2 (K.id1 d) j)
    (f : K.Hom1 a b) (g : K.Hom1 c d) (x : K.Hom1 a c) (y : K.Hom1 b d)
    (m : K.Hom2 (K.comp1 f y) (K.comp1 x g))
    (p : K.Hom2 (K.comp1 f i) f) (q : K.Hom2 (K.comp1 g j) g)
    (hp : K.vcomp2 (K.lwhisker f s) p = K.runit f)
    (hq : K.vcomp2 (K.lwhisker g t) q = K.runit g) :
    K.vcomp2 (K.rwhisker p y) m =
    K.vcomp2 (K.assoc f i y) (K.vcomp2 (K.lwhisker f (un s t y))
      (K.vcomp2 (K.inv2 (K.assoc f y j)) (K.vcomp2 (K.rwhisker m j)
        (K.vcomp2 (K.assoc x g j) (K.lwhisker x q))))) := by
  apply cancel (K.rwhisker (K.lwhisker f s) y)
  rw [← K.vcomp2_assoc, ← K.rwhisker_vcomp2, hp, ← K.triangle,
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.rwhisker _ _), K.assoc_nat_m,
    K.vcomp2_assoc, ← K.vcomp2_assoc (K.lwhisker _ (K.rwhisker _ _)),
    ← K.lwhisker_vcomp2, un, ← K.vcomp2_assoc (K.rwhisker s y),
    K.vcomp2_inv2, K.id2_vcomp2, K.lwhisker_vcomp2, K.vcomp2_assoc]
  apply congrArg (K.vcomp2 _)
  apply congrArg (K.vcomp2 _)
  apply cancel (K.runit (K.comp1 f y))
  rw [← K.runit_nat, ← K.runit_comp, ← K.runit_comp, K.vcomp2_assoc,
    ← K.vcomp2_assoc (K.lwhisker f (K.runit y)), ← K.lwhisker_vcomp2,
    ← K.vcomp2_assoc (K.runit y), K.vcomp2_inv2, K.id2_vcomp2,
    ← K.vcomp2_assoc (K.assoc f y _), ← K.assoc_nat_r, K.vcomp2_assoc,
    ← K.vcomp2_assoc (K.assoc f y j), K.vcomp2_inv2, K.id2_vcomp2,
    ← K.vcomp2_assoc (K.lwhisker _ t), ← K.interchange, K.vcomp2_assoc,
    ← K.vcomp2_assoc (K.lwhisker _ t), K.assoc_nat_r, K.vcomp2_assoc,
    ← K.lwhisker_vcomp2, hq]

def Free (I : Cat) (K : Cat21) : Prop :=
  ∀ (F G : PsFunctor I K) (x : ∀ a, K.Hom1 (F.obj a) (G.obj a))
    (P : ∀ {a b} (u : I.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (x b)) (K.comp1 (x a) (G.map u)) → Prop),
    (∀ a, P (I.id a) (un (F.unitIso a) (G.unitIso a) (x a))) →
    (∀ {a b} (u : I.Hom a b), ∃ m, P u m) →
    ∃ α : PsNatTrans F G, α.app = x ∧
      ∀ {a b} (u : I.Hom a b), ∃ m, P u m ∧ HEq (α.nat u) m

lemma free0 : Free ParPair K := by
  intro F G x P hi h
  obtain ⟨m, hm⟩ := h (a := false) (b := true) ParHom.d0
  obtain ⟨n, hn⟩ := h (a := false) (b := true) ParHom.d1
  let r : ∀ {a b} (u : ParPair.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (x b)) (K.comp1 (x a) (G.map u)) := fun {a b} u =>
    match a,b,u with
    | false,false,ParHom.id0 => un (F.unitIso false) (G.unitIso false) (x false)
    | true,true,ParHom.id1 => un (F.unitIso true) (G.unitIso true) (x true)
    | false,true,ParHom.d0 => m
    | false,true,ParHom.d1 => n
  refine ⟨{ app := x, nat := @r, nat_id := ?_, nat_comp := ?_ }, rfl, ?_⟩
  · intro a
    cases a <;> dsimp only [r, ParPair, un] <;>
      rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]
  · intro a b c u v
    cases u <;> cases v <;>
      first
      | exact left (F.unitIso _) (G.unitIso _) (F.map _) (G.map _) _ _ (r _)
          _ _ (F.left_unit _) (G.left_unit _)
      | exact right (F.unitIso _) (G.unitIso _) (F.map _) (G.map _) _ _ (r _)
          _ _ (F.right_unit _) (G.right_unit _)
  · intro a b u
    cases u
    · exact ⟨_, hi false, HEq.rfl⟩
    · exact ⟨_, hi true, HEq.rfl⟩
    · exact ⟨_, hm, HEq.rfl⟩
    · exact ⟨_, hn, HEq.rfl⟩

lemma free1 : Free ParPair.op K := by
  intro F G x P hi h
  obtain ⟨m, hm⟩ := h (a := true) (b := false) ParHom.d0
  obtain ⟨n, hn⟩ := h (a := true) (b := false) ParHom.d1
  let r : ∀ {a b} (u : ParPair.op.Hom a b),
      K.Hom2 (K.comp1 (F.map u) (x b)) (K.comp1 (x a) (G.map u)) := fun {a b} u =>
    match a,b,u with
    | false,false,ParHom.id0 => un (F.unitIso false) (G.unitIso false) (x false)
    | true,true,ParHom.id1 => un (F.unitIso true) (G.unitIso true) (x true)
    | true,false,ParHom.d0 => m
    | true,false,ParHom.d1 => n
  refine ⟨{ app := x, nat := @r, nat_id := ?_, nat_comp := ?_ }, rfl, ?_⟩
  · intro a
    cases a <;> dsimp only [r, Cat.op, ParPair, un] <;>
      rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]
  · intro a b c u v
    cases u <;> cases v <;>
      first
      | exact left (F.unitIso _) (G.unitIso _) (F.map _) (G.map _) _ _ (r _)
          _ _ (F.left_unit _) (G.left_unit _)
      | exact right (F.unitIso _) (G.unitIso _) (F.map _) (G.map _) _ _ (r _)
          _ _ (F.right_unit _) (G.right_unit _)
  · intro a b u
    cases u
    · exact ⟨_, hi false, HEq.rfl⟩
    · exact ⟨_, hi true, HEq.rfl⟩
    · exact ⟨_, hm, HEq.rfl⟩
    · exact ⟨_, hn, HEq.rfl⟩

lemma assocL {a b c : K.Obj} (f : K.Hom1 a b) (g : K.Hom1 b c)
    {h : K.Hom1 a c} (p : K.Hom2 (K.comp1 f g) h) :
    K.vcomp2 (K.rwhisker (K.lunit f) g) p =
    K.vcomp2 (K.assoc (K.id1 a) f g)
      (K.vcomp2 (K.lwhisker (K.id1 a) p) (K.lunit h)) := by
  rw [K.lunit_nat, ← K.vcomp2_assoc, K.lunit_comp]

lemma assocR {a b : K.Obj} (f : K.Hom1 a b) :
    K.vcomp2 (K.rwhisker (K.runit f) (K.id1 b)) (K.runit f) =
    K.vcomp2 (K.assoc f (K.id1 b) (K.id1 b))
      (K.vcomp2 (K.lwhisker f (K.lunit (K.id1 b))) (K.runit f)) := by
  rw [← K.vcomp2_assoc, K.triangle]

lemma onto0 : IsStrictSurjObj (diaFunctor K ParPair) := by
  intro F
  change Functor ParPair (HoCat K) at F
  obtain ⟨m, hm⟩ := Quot.exists_rep (F.map (X := false) (Y := true) ParHom.d0)
  obtain ⟨n, hn⟩ := Quot.exists_rep (F.map (X := false) (Y := true) ParHom.d1)
  let r : ∀ {a b}, ParPair.Hom a b → K.Hom1 (F.obj a) (F.obj b) := fun {a b} u =>
    match a,b,u with
    | false,false,ParHom.id0 => K.id1 _
    | true,true,ParHom.id1 => K.id1 _
    | false,true,ParHom.d0 => m
    | false,true,ParHom.d1 => n
  let p : ∀ {a b c} (u : ParPair.Hom a b) (v : ParPair.Hom b c),
      K.Hom2 (K.comp1 (r u) (r v)) (r (ParPair.comp u v)) := by
    intro a b c u v
    cases u <;> cases v <;> first | exact K.lunit _ | exact K.runit _
  let X : PsFunctor ParPair K := {
    obj := F.obj
    map := @r
    unitIso := by intro a; cases a <;> exact K.id2 _
    compIso := @p
    left_unit := by
      intro a b u
      cases u <;> erw [K.rwhisker_id2, K.id2_vcomp2] <;> rfl
    right_unit := by
      intro a b u
      cases u <;> erw [K.lwhisker_id2, K.id2_vcomp2] <;> first | rfl | exact K.lunit_id1 _
    assoc := by
      intro a b c d u v w
      cases u <;> cases v <;> cases w <;>
        first
        | exact assocL _ _ _
        | exact assocR _
  }
  refine ⟨X, ?_⟩
  change underlyingDiagObj X = F
  have hi := F.map_id
  cases F
  unfold underlyingDiagObj
  congr 1
  funext a b u
  cases u
  · exact (hi false).symm
  · exact (hi true).symm
  · exact hm
  · exact hn

lemma onto1 : IsStrictSurjObj (diaFunctor K ParPair.op) := by
  intro F
  change Functor ParPair.op (HoCat K) at F
  obtain ⟨m, hm⟩ := Quot.exists_rep (F.map (X := true) (Y := false) ParHom.d0)
  obtain ⟨n, hn⟩ := Quot.exists_rep (F.map (X := true) (Y := false) ParHom.d1)
  let r : ∀ {a b}, ParPair.op.Hom a b → K.Hom1 (F.obj a) (F.obj b) := fun {a b} u =>
    match a,b,u with
    | false,false,ParHom.id0 => K.id1 _
    | true,true,ParHom.id1 => K.id1 _
    | true,false,ParHom.d0 => m
    | true,false,ParHom.d1 => n
  let p : ∀ {a b c} (u : ParPair.op.Hom a b) (v : ParPair.op.Hom b c),
      K.Hom2 (K.comp1 (r u) (r v)) (r (ParPair.op.comp u v)) := by
    intro a b c u v
    cases u <;> cases v <;> first | exact K.lunit _ | exact K.runit _
  let X : PsFunctor ParPair.op K := {
    obj := F.obj
    map := @r
    unitIso := by intro a; cases a <;> exact K.id2 _
    compIso := @p
    left_unit := by
      intro a b u
      cases u <;> erw [K.rwhisker_id2, K.id2_vcomp2] <;> rfl
    right_unit := by
      intro a b u
      cases u <;> erw [K.lwhisker_id2, K.id2_vcomp2] <;> first | rfl | exact K.lunit_id1 _
    assoc := by
      intro a b c d u v w
      cases u <;> cases v <;> cases w <;>
        first
        | exact assocL _ _ _
        | exact assocR _
  }
  refine ⟨X, ?_⟩
  change underlyingDiagObj X = F
  have hi := F.map_id
  cases F
  unfold underlyingDiagObj
  congr 1
  funext a b u
  cases u
  · exact (hi false).symm
  · exact (hi true).symm
  · exact hm
  · exact hn

lemma full (h : Free I K) : IsFull (diaFunctor K I) := by
  intro F G τ
  change PsFunctor I K at F G
  change NatTrans (underlyingDiagObj F) (underlyingDiagObj G) at τ
  let x := fun a => Classical.choose (Quot.exists_rep (τ.app a))
  have hx (a) : Quot.mk (Hom2Rel K _ _) (x a) = τ.app a :=
    Classical.choose_spec (Quot.exists_rep (τ.app a))
  obtain ⟨α, ha, _⟩ := h F G x (fun _ _ => True) (fun _ => trivial) (by
    intro a b u
    have e := τ.naturality u
    rw [← hx, ← hx] at e
    obtain ⟨m⟩ := cells (K := K) (f := K.comp1 (F.map u) (x b))
      (g := K.comp1 (x a) (G.map u)) e
    exact ⟨m, trivial⟩)
  refine ⟨Quot.mk (ModRel F G) α, ?_⟩
  change underlyingDiagMap α = τ
  cases τ
  unfold underlyingDiagMap
  congr 1
  funext a
  rw [ha]
  exact hx a

lemma modId {F G : PsFunctor I K} (α β : PsNatTrans F G)
    (a : I.Obj) (z : K.Hom2 (α.app a) (β.app a)) :
    K.vcomp2 (α.nat (I.id a)) (K.rwhisker z (G.map (I.id a))) =
    K.vcomp2 (K.lwhisker (F.map (I.id a)) z) (β.nat (I.id a)) := by
  apply cancel (K.rwhisker (F.unitIso a) (α.app a))
  rw [← K.vcomp2_assoc, α.nat_id, ← K.vcomp2_assoc (K.rwhisker _ _),
    K.interchange, K.vcomp2_assoc (K.lwhisker _ z), β.nat_id,
    K.vcomp2_assoc, K.vcomp2_assoc, ← K.interchange z (G.unitIso a),
    ← K.vcomp2_assoc (K.lwhisker _ z), K.lunit_nat, K.vcomp2_assoc]
  apply congrArg (K.vcomp2 _)
  apply cancel (K.runit (α.app a))
  rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2,
    ← K.vcomp2_assoc, ← K.runit_nat, K.vcomp2_assoc,
    ← K.vcomp2_assoc (K.runit _), K.vcomp2_inv2, K.id2_vcomp2]

lemma whisk {a b : K.Obj} {x : K.Hom1 a a} (e : K.Hom2 x (K.id1 a))
    {f g : K.Hom1 a b} (p : K.Hom2 (K.comp1 x f) (K.comp1 x g)) :
    ∃ m : K.Hom2 f g, K.lwhisker x m = p := by
  let u := K.vcomp2 (K.rwhisker e f) (K.lunit f)
  let v := K.vcomp2 (K.rwhisker e g) (K.lunit g)
  let m := K.vcomp2 (K.inv2 u) (K.vcomp2 p v)
  refine ⟨m, ?_⟩
  have t : K.vcomp2 (K.lwhisker x m) v = K.vcomp2 p v := by
    unfold v
    rw [← K.vcomp2_assoc, ← K.interchange, K.vcomp2_assoc, K.lunit_nat,
      ← K.vcomp2_assoc (K.rwhisker e f)]
    change K.vcomp2 u (K.vcomp2 (K.inv2 u) _) = _
    rw [← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]
  have r := congrArg (fun k => K.vcomp2 k (K.inv2 v)) t
  rwa [K.vcomp2_assoc _ v, K.vcomp2_assoc p v, K.vcomp2_inv2, K.vcomp2_id2, K.vcomp2_id2] at r

lemma solve {a b : K.Obj} {x y z w : K.Hom1 a b}
    (p : K.Hom2 x y) (q : K.Hom2 z w) (r : K.Hom2 x w) :
    ∃ m, K.vcomp2 p (K.vcomp2 m q) = r := by
  refine ⟨K.vcomp2 (K.inv2 p) (K.vcomp2 r (K.inv2 q)), ?_⟩
  rw [K.vcomp2_assoc (K.inv2 p), K.vcomp2_assoc r, K.inv2_vcomp2, K.vcomp2_id2,
    ← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]

lemma kernelRight (h : Free I K) (F : PsFunctor I K)
    (α : PsNatTrans F F) (e : ∀ a, K.Hom2 (α.app a) (K.id1 (F.obj a))) :
    ∃ β : PsNatTrans F F, ModRel F F (α.vcompPs β) (.idPs F) := by
  let δ := PsNatTrans.idPs F
  let z := fun a => K.vcomp2 (K.runit (α.app a)) (e a)
  let P := fun {a b} (u : I.Hom a b)
      (m : K.Hom2 (K.comp1 (F.map u) (δ.app b)) (K.comp1 (δ.app a) (F.map u))) =>
    K.vcomp2 (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (δ.app b)))
      (K.vcomp2 (K.rwhisker (α.nat u) (δ.app b))
        (K.vcomp2 (K.assoc (α.app a) (F.map u) (δ.app b))
          (K.vcomp2 (K.lwhisker (α.app a) m)
            (K.inv2 (K.assoc (α.app a) (δ.app a) (F.map u)))))))
        (K.rwhisker (z a) (F.map u)) =
      K.vcomp2 (K.lwhisker (F.map u) (z b)) (δ.nat u)
  have hi : ∀ a, P (I.id a) (un (F.unitIso a) (F.unitIso a) (δ.app a)) := by
    intro a
    have hu : un (F.unitIso a) (F.unitIso a) (δ.app a) = δ.nat (I.id a) := by
      apply cancel (K.rwhisker (F.unitIso a) (δ.app a))
      rw [δ.nat_id, un, ← K.vcomp2_assoc, K.vcomp2_inv2, K.id2_vcomp2]
    rw [hu]
    exact modId (α.vcompPs δ) δ a (z a)
  have he : ∀ {a b} (u : I.Hom a b), ∃ m, P u m := by
    intro a b u
    obtain ⟨p,hp⟩ := solve
      (K.vcomp2 (K.inv2 (K.assoc (F.map u) (α.app b) (δ.app b)))
        (K.vcomp2 (K.rwhisker (α.nat u) (δ.app b))
          (K.assoc (α.app a) (F.map u) (δ.app b))))
      (K.vcomp2 (K.inv2 (K.assoc (α.app a) (δ.app a) (F.map u)))
        (K.rwhisker (z a) (F.map u)))
      (K.vcomp2 (K.lwhisker (F.map u) (z b)) (δ.nat u))
    obtain ⟨m, rfl⟩ := whisk (e a) p
    refine ⟨m, ?_⟩
    simp only [K.vcomp2_assoc] at hp
    unfold P
    erw [K.vcomp2_assoc, K.vcomp2_assoc, K.vcomp2_assoc, K.vcomp2_assoc]
    exact hp
  obtain ⟨⟨x,n,i,c⟩, hx, hn⟩ := h F F δ.app (@P) hi he
  change x = δ.app at hx
  subst x
  refine ⟨⟨_, @n,i,c⟩, ⟨⟨z, ?_⟩⟩⟩
  intro a b u
  obtain ⟨m,hm,hu⟩ := hn u
  have t : n u = m := eq_of_heq hu
  subst m
  exact hm

lemma reflect {C D : Cat} (F : Functor C D) (hf : IsFull F)
    (h : ∀ {X} (u : C.Hom X X), F.map u = D.id _ → ∃ v, C.comp u v = C.id X) :
    IsConservative F := by
  have split : ∀ {X Y} (f : C.Hom X Y), IsIso (F.map f) → ∃ g, C.comp f g = C.id X := by
    intro X Y f hi
    obtain ⟨t,ht,_⟩ := hi
    obtain ⟨g,rfl⟩ := hf t
    obtain ⟨u,hu⟩ := h (C.comp f g) ((F.map_comp _ _).trans ht)
    exact ⟨C.comp g u, (C.comp_assoc _ _ _).symm.trans hu⟩
  intro X Y f hi
  obtain ⟨g,hg⟩ := split f hi
  have hfg : D.comp (F.map f) (F.map g) = D.id _ := by
    rw [← F.map_comp, hg, F.map_id]
  obtain ⟨t,ht,ht'⟩ := hi
  have e : t = F.map g := by
    rw [← D.comp_id t, ← hfg, ← D.comp_assoc, ht', D.id_comp]
  subst t
  obtain ⟨k,hk⟩ := split g ⟨_,ht',ht⟩
  have z : f = k := by rw [← C.comp_id f, ← hk, ← C.comp_assoc, hg, C.id_comp]
  exact ⟨g,hg,by rw [z,hk]⟩

lemma sm (h : Free I K) (s : IsStrictSurjObj (diaFunctor K I)) :
    IsSmothering (diaFunctor K I) := by
  refine ⟨reflect _ (full h) ?_, full h, s⟩
  intro F u
  change PsFunctor I K at F
  change Quot (ModRel F F) at u
  induction u using Quot.ind with
  | _ α =>
    intro he
    change underlyingDiagMap α = NatTrans.idNat (underlyingDiagObj F) at he
    obtain ⟨β,hβ⟩ := kernelRight h F α (fun a =>
      Classical.choice (cells (congrArg (fun t => t.app a) he)))
    exact ⟨Quot.mk (ModRel F F) β, Quot.sound hβ⟩

def B : Cat21 where
  Obj := Unit
  Hom1 := fun _ _ => Bool
  id1 := fun _ => false
  comp1 := fun f g => f ^^ g
  Hom2 := fun f g => { x : Bool // f = g }
  id2 := fun _ => ⟨false,rfl⟩
  vcomp2 := fun x y => ⟨x.val ^^ y.val, x.property.trans y.property⟩
  inv2 := fun x => ⟨x.val,x.property.symm⟩
  id2_vcomp2 := by intros; apply Subtype.ext; simp
  vcomp2_id2 := by intros; apply Subtype.ext; simp
  vcomp2_assoc := by intros; apply Subtype.ext; simp
  vcomp2_inv2 := by intros; apply Subtype.ext; simp
  inv2_vcomp2 := by intros; apply Subtype.ext; simp
  lwhisker := fun {_ _ _} f {_ _} x => ⟨x.val, congrArg (fun y => f ^^ y) x.property⟩
  rwhisker := fun x g => ⟨x.val, congrArg (fun y => y ^^ g) x.property⟩
  lwhisker_id2 := by intros; rfl
  rwhisker_id2 := by intros; rfl
  lwhisker_vcomp2 := by intros; rfl
  rwhisker_vcomp2 := by intros; rfl
  interchange := by intros; apply Subtype.ext; exact Bool.xor_comm _ _
  lunit := fun f => ⟨false, by simp⟩
  runit := fun f => ⟨false, by simp⟩
  assoc := fun f g h => ⟨f && g && h, Bool.xor_assoc _ _ _⟩
  lunit_nat := by intros; apply Subtype.ext; simp
  runit_nat := by intros; apply Subtype.ext; simp
  assoc_nat_l := by
    rintro _ _ _ _ _ _ ⟨x,rfl⟩ g h
    apply Subtype.ext; exact Bool.xor_comm _ _
  assoc_nat_m := by
    rintro _ _ _ _ f _ _ ⟨x,rfl⟩ h
    apply Subtype.ext; exact Bool.xor_comm _ _
  assoc_nat_r := by
    rintro _ _ _ _ f g _ _ ⟨x,rfl⟩
    apply Subtype.ext; exact Bool.xor_comm _ _
  triangle := by intros; apply Subtype.ext; simp
  lunit_id1 := by intros; rfl
  lunit_comp := by intros; apply Subtype.ext; simp
  runit_comp := by intros; apply Subtype.ext; simp
  pentagon := by
    intro _ _ _ _ _ f g h k
    cases f <;> cases g <;> cases h <;> cases k <;> rfl

def zero : PsFunctor ParPair B where
  obj := fun _ => ()
  map := fun _ => false
  unitIso := fun _ => ⟨false,rfl⟩
  compIso := fun _ _ => ⟨false,rfl⟩
  left_unit := by intro _ _ u; cases u <;> rfl
  right_unit := by intro _ _ u; cases u <;> rfl
  assoc := by intro _ _ _ _ u v w; cases u <;> cases v <;> cases w <;> rfl

def twist (b : Bool) : PsNatTrans zero zero where
  app := fun _ => false
  nat := fun {i j} u => ⟨match i,j,u with
    | false,true,ParHom.d1 => b
    | _,_,_ => false, rfl⟩
  nat_id := by intro a; cases a <;> rfl
  nat_comp := by intro _ _ _ u v; cases u <;> cases v <;> cases b <;> rfl

def parity : Quot (ModRel zero zero) → Bool :=
  Quot.lift (fun t => (t.nat ParHom.d0).val ^^ (t.nat ParHom.d1).val) (by
    rintro x y ⟨m⟩
    have e (u : ParHom false true) :
        ((x.nat u).val ^^ (m.mod false).val) = ((m.mod true).val ^^ (y.nat u).val) :=
      congrArg Subtype.val (m.coherence u)
    have h := e .d0
    have k := e .d1
    generalize (m.mod false).val = a, (m.mod true).val = b,
      (x.nat ParHom.d0).val = c, (x.nat ParHom.d1).val = d,
      (y.nat ParHom.d0).val = f, (y.nat ParHom.d1).val = g at *
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> trivial)

lemma bad : ¬ IsFaithful (diaFunctor B ParPair) := by
  intro h
  have t := h (X := zero) (Y := zero) (Quot.mk (ModRel zero zero) (twist false))
    (Quot.mk (ModRel zero zero) (twist true)) rfl
  exact Bool.false_ne_true (congrArg parity t)

def loop : Functor BZ2 (HoCat B) where
  obj := fun _ => ()
  map := fun u => Quot.mk (Hom2Rel B () ()) u
  map_id := by intros; rfl
  map_comp := by intros; rfl

def readBit {a b : B.Obj} : (HoCat B).Hom a b → Bool :=
  Quot.lift (fun x => x) (fun _ _ ⟨m⟩ => m.property)

lemma obstruction : ¬ IsEssSurj (diaFunctor B BZ2) := by
  intro h
  obtain ⟨F,⟨e⟩⟩ := h loop
  change PsFunctor BZ2 B at F
  have t : NatTrans (underlyingDiagObj F) loop := e.hom
  have p := congrArg readBit (t.naturality (X := PUnit.unit) (Y := PUnit.unit) true)
  let a : BZ2.Obj := PUnit.unit
  let f := @F.map a a
  have hf : f true = true := by
    generalize t.app a = z at p
    revert p
    induction z using Quot.ind with
    | _ z =>
      change (f true ^^ z) = (z ^^ true) → _
      cases z <;> cases f true <;> intro H <;> first | rfl | contradiction
  let c := fun x y => (@F.compIso a a a x y).val
  let u := (F.unitIso a).val
  have l : (u ^^ c false true) = false :=
    congrArg Subtype.val (@F.left_unit a a true)
  have r : (u ^^ c true false) = false :=
    congrArg Subtype.val (@F.right_unit a a true)
  have s : (c true true ^^ c false true) =
      ((f true && f true && f true) ^^ (c true true ^^ c true false)) :=
    congrArg Subtype.val (@F.assoc a a a a true true true)
  rw [hf] at s
  revert l r s
  cases u <;> cases c false true <;> cases c true false <;> cases c true true <;> decide

variable {C D E : Cat}

def paste {A : Cat} {U : Functor A C} {V : Functor A D}
    {W : Functor C D} {T : Functor D E} {S : Functor A E}
    (i : NatIso (U.compCat W) V) (j : NatIso (V.compCat T) S) :
    NatIso ((U.compCat W).compCat T) S where
  hom := NatTrans.vcomp (G := V.compCat T) {
    app := fun a => T.map (i.hom.app a)
    naturality := by
      intro a b f
      dsimp only [Functor.compCat]
      rw [← T.map_comp, ← T.map_comp]
      exact congrArg T.map (i.hom.naturality f)
  } j.hom
  inv := NatTrans.vcomp (G := V.compCat T) j.inv {
    app := fun a => T.map (i.inv.app a)
    naturality := by
      intro a b f
      dsimp only [Functor.compCat]
      rw [← T.map_comp, ← T.map_comp]
      exact congrArg T.map (i.inv.naturality f)
  }
  hom_inv := by
    intro a
    dsimp only [NatTrans.vcomp]
    erw [E.comp_assoc, ← E.comp_assoc (j.hom.app _), j.hom_inv, E.id_comp,
      ← T.map_comp, i.hom_inv, T.map_id]
    rfl
  inv_hom := by
    intro a
    dsimp only [NatTrans.vcomp]
    erw [E.comp_assoc, ← E.comp_assoc (T.map _), ← T.map_comp, i.inv_hom,
      T.map_id, E.id_comp, j.inv_hom]

def tr {a b c d : C.Obj} (p : a = b) (q : c = d) (x : C.Hom b d) : C.Hom a c :=
  p ▸ q ▸ x


lemma trPaste (T : Functor C D) {a b c d : C.Obj} {y z : D.Obj}
    (p : a = b) (q : c = d) (r : y = z) (u : C.Hom b d) (v : D.Hom (T.obj d) z) :
    D.comp (T.map (tr p q u)) (tr (congrArg T.obj q) r v) =
    tr (congrArg T.obj p) r (D.comp (T.map u) v) := by
  cases p; cases q; cases r; rfl

variable {R S T : Prederivator}


lemma pasteId (M : Functor C D) (N : Functor D E) (x : C.Obj)
    {r : Functor C C} {s : Functor D D} {t : Functor E E}
    (p : r = .idCat C) (q : s = .idCat D) (h : t = .idCat E) :
    E.comp (N.map (show D.Hom ((r.compCat M).obj x) ((M.compCat s).obj x) from
      congrArg (fun F => M.obj (F.obj x)) p ▸
        congrArg (fun F => F.obj (M.obj x)) q ▸ D.id (M.obj x)))
      (show E.Hom ((s.compCat N).obj (M.obj x)) ((N.compCat t).obj (M.obj x)) from
        congrArg (fun F => N.obj (F.obj (M.obj x))) q ▸
          congrArg (fun F => F.obj (N.obj (M.obj x))) h ▸ E.id (N.obj (M.obj x))) =
      (show E.Hom ((r.compCat (M.compCat N)).obj x) (((M.compCat N).compCat t).obj x) from
        congrArg (fun F => (M.compCat N).obj (F.obj x)) p ▸
        congrArg (fun F => F.obj ((M.compCat N).obj x)) h ▸ E.id ((M.compCat N).obj x)) := by
  subst r s t
  exact (congrArg (fun k => E.comp k (E.id _)) (N.map_id _)).trans (E.id_comp _)

def glue (M : PrederivatorMor R S) (N : PrederivatorMor S T) : PrederivatorMor R T where
  comp := fun A => (M.comp A).compCat (N.comp A)
  comm := fun {A B} u => paste (U := R.pull u) (W := M.comp A) (T := N.comp A)
    (M.comm u) {
      hom := { app := fun x => (N.comm u).hom.app ((M.comp B).obj x)
               naturality := fun f => (N.comm u).hom.naturality ((M.comp B).map f) }
      inv := { app := fun x => (N.comm u).inv.app ((M.comp B).obj x)
               naturality := fun f => (N.comm u).inv.naturality ((M.comp B).map f) }
      hom_inv := fun _ => (N.comm u).hom_inv _
      inv_hom := fun _ => (N.comm u).inv_hom _
    }
  comm_id := by
    intro A X
    dsimp only [paste, NatTrans.vcomp]
    rw [M.comm_id, N.comm_id]
    exact pasteId (M.comp A) (N.comp A) X (R.pull_id A) (S.pull_id A) (T.pull_id A)
  comm_comp := by
    intro A B C u v X
    dsimp only [paste, NatTrans.vcomp]
    rw [M.comm_comp, N.comm_comp]
    erw [trPaste (N.comp A)
      (congrArg (fun F => (M.comp A).obj (F.obj X)) (R.pull_comp u v))
      (congrArg (fun F => F.obj ((M.comp C).obj X)) (S.pull_comp u v))
      (congrArg (fun F => F.obj ((N.comp C).obj ((M.comp C).obj X))) (T.pull_comp u v))]
    apply congrArg (tr _ _)
    have h := (N.comm u).hom.naturality ((M.comm v).hom.app X)
    dsimp only [Functor.compCat] at h
    erw [(N.comp A).map_comp, (T.pull u).map_comp, (T.cat A).comp_assoc,
      ← (T.cat A).comp_assoc _ ((N.comm u).hom.app _), h,
      (T.cat A).comp_assoc, (T.cat A).comp_assoc]
    rfl

def disc (A : Type) : Cat where
  Obj := A
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  comp_assoc := by intros; rfl

def fixed : Prederivator where
  cat := fun _ => disc Bool
  pull := fun _ => .idCat _
  pull_id := fun _ => rfl
  pull_comp := fun _ _ => rfl

open Classical in
def components (J : Cat) : Functor (fixed.cat J) (fixed.cat J) where
  obj := fun _ => if Nonempty J.Obj then true else false
  map := fun _ => ⟨rfl⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

lemma incompatible : ¬ ∃ G : PrederivatorMor fixed fixed, ∀ J, G.comp J = components J := by
  rintro ⟨G,h⟩
  let u : Functor (disc Empty) (disc Unit) :=
    ⟨fun _ => (), fun _ => ⟨rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  have p : (G.comp (disc Empty)).obj false = (G.comp (disc Unit)).obj false :=
    ((G.comm u).hom.app false).down
  rw [h, h] at p
  unfold components at p
  dsimp only at p
  erw [if_neg (show ¬ Nonempty (disc Empty).Obj from fun ⟨e⟩ => nomatch e),
    if_pos (show Nonempty (disc Unit).Obj from ⟨()⟩)] at p
  exact Bool.false_ne_true p

def forget : Functor BZ2 (disc Unit) where
  obj := fun _ => ()
  map := fun _ => ⟨rfl⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

lemma forgetSm : IsSmothering forget := by
  constructor
  · intro X Y f _
    exact ⟨f, by cases f <;> rfl, by cases f <;> rfl⟩
  constructor
  · intro X Y g
    exact ⟨false,rfl⟩
  · intro Y
    exact ⟨PUnit.unit,rfl⟩

end
end Lift
open Lift

theorem OMA.solution : type_of% @OMA.S_mo_293519.main := by
  refine ⟨?_, ?_, fun K => ⟨sm free0 onto0, sm free1 onto1⟩,
    ⟨B, sm free0 onto0, bad⟩, ⟨B, obstruction⟩, ?_, ⟨fixed, fixed, components, incompatible⟩⟩
  · intro C D E F H h
    refine ⟨h.2.2, ?_⟩
    intro X Y φ
    obtain ⟨f,hf⟩ := h.2.1 φ.hom
    obtain ⟨g,p,q⟩ := h.1 f (by rw [hf]; exact ⟨φ.inv,φ.hom_inv,φ.inv_hom⟩)
    exact ⟨⟨f,g,p,q⟩,hf,⟨⟨H.map f,H.map g,by rw [← H.map_comp,p,H.map_id],
      by rw [← H.map_comp,q,H.map_id]⟩⟩⟩
  · refine ⟨BZ2, disc Unit, forget, forgetSm, ?_, PUnit.unit,
      ⟨false,false,rfl,rfl⟩, ⟨true,true,rfl,rfl⟩, Bool.false_ne_true,rfl,rfl⟩
    intro h
    exact Bool.false_ne_true (h (X := PUnit.unit) (Y := PUnit.unit) false true rfl)
  · intro D E I Φ L
    exact ⟨glue Φ ⟨L.holim, @L.bcIso, L.bc_id, @L.bc_comp⟩, fun _ => rfl⟩
