import OMAStatements.S_mo_438484

namespace OMA.S_mo_438484.Rectification

private theorem degZero (S : SimpCat) {a b : S.Obj} (t : S.Hom 0 a b) :
    S.deg0 0 t = t := by
  have h : SimplexMap.constDeg 0 = SimplexMap.id 0 := by
    unfold SimplexMap.constDeg SimplexMap.id
    congr 1
    funext i
    cases i with
    | mk v hv =>
      have e : v = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hv)
      subst v
      rfl
  unfold SimpCat.deg0
  rw [h, S.sMap_id]

private theorem degId (S : SimpCat) (n : Nat) (a : S.Obj) :
    S.deg0 n (S.id 0 a) = S.id n a :=
  S.sMap_id_hom _ _

private theorem degComp (S : SimpCat) (n : Nat) {a b c : S.Obj}
    (t : S.Hom 0 b c) (s : S.Hom 0 a b) :
    S.deg0 n (S.comp 0 t s) = S.comp n (S.deg0 n t) (S.deg0 n s) :=
  S.sMap_comp_hom _ _ _

private theorem mapDeg {A B : SimpCat} (K : SimpFunctor A B) (n : Nat) {a b : A.Obj}
    (s : A.Hom 0 a b) :
    K.onHom n (A.deg0 n s) = B.deg0 n (K.onHom 0 s) :=
  K.map_sMap _ _

private theorem sDeg (S : SimpCat) {m n : Nat} {a b : S.Obj}
    (θ : SimplexMap m n) (t : S.Hom 0 a b) :
    S.sMap θ (S.deg0 n t) = S.deg0 m t :=
  (S.sMap_comp (SimplexMap.constDeg n) θ t).symm

private theorem funExtSC {A B : SimpCat} {K L : SimpFunctor A B}
    (ho : K.onObj = L.onObj)
    (hm : ∀ (n : Nat) (a b : A.Obj) (s : A.Hom n a b),
      HEq (K.onHom n s) (L.onHom n s)) : K = L := by
  cases K
  cases L
  simp only at ho hm
  subst ho
  congr
  funext n a b s
  exact eq_of_heq (hm n a b s)

private def Split (S : SimpCat) {a b : S.Obj} (f : S.Hom 0 a b) : Prop :=
  ∃ g : S.Hom 0 b a, S.comp 0 f g = S.id 0 b

private theorem splitComp {S : SimpCat} {a b c : S.Obj}
    {g : S.Hom 0 b c} {f : S.Hom 0 a b} (hg : Split S g) (hf : Split S f) :
    Split S (S.comp 0 g f) := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨l, hl⟩ := hf
  exact ⟨S.comp 0 l k, by
    rw [S.comp_assoc, ← S.comp_assoc 0 f, hl, S.id_comp, hk]⟩

private theorem cancel {S : SimpCat} {n : Nat} {a b c : S.Obj}
    {u : S.Hom 0 a b} (hu : Split S u) {s t : S.Hom n b c}
    (h : S.comp n s (S.deg0 n u) = S.comp n t (S.deg0 n u)) : s = t := by
  obtain ⟨k, hk⟩ := hu
  have e := congrArg (fun r => S.comp n r (S.deg0 n k)) h
  simp only [S.comp_assoc, ← degComp, hk, degId, S.comp_id] at e
  exact e

private theorem compareMaps {S : SimpCat} {n : Nat} {a b c d c' d' : S.Obj}
    {s : S.Hom n c d} {t : S.Hom n c' d'} (hc : c = c') (hd : d = d')
    (u : S.Hom 0 a c) (v : S.Hom 0 b d) (w : S.Hom n a b) (hu : Split S u)
    (hs : S.comp n s (S.deg0 n u) = S.comp n (S.deg0 n v) w)
    (ht : S.comp n t (S.deg0 n (eqHom0R hc u)) =
      S.comp n (S.deg0 n (eqHom0R hd v)) w) : HEq s t := by
  cases hc
  cases hd
  exact heq_of_eq (cancel hu (hs.trans ht.symm))

variable {C : Strict2Cat} (F : PseudoFunctorSCat C)

private structure Point (F : PseudoFunctorSCat C) (x : C.Obj) where
  src : C.Obj
  mor : C.Hom1 src x
  val : (F.obj src).Obj

private abbrev Point.eval {F : PseudoFunctorSCat C} {x : C.Obj}
    (p : Point F x) : (F.obj x).Obj :=
  (F.on1 p.mor).onObj p.val

private abbrev fiber (x : C.Obj) : SimpCat where
  Obj := Point F x
  Hom := fun n p q => (F.obj x).Hom n p.eval q.eval
  sMap := fun θ s => (F.obj x).sMap θ s
  sMap_id := fun s => (F.obj x).sMap_id s
  sMap_comp := fun g f s => (F.obj x).sMap_comp g f s
  id := fun n p => (F.obj x).id n p.eval
  comp := fun n {_ _ _} t s => (F.obj x).comp n t s
  sMap_id_hom := fun θ p => (F.obj x).sMap_id_hom θ p.eval
  sMap_comp_hom := fun θ t s => (F.obj x).sMap_comp_hom θ t s
  id_comp := fun n {_ _} s => (F.obj x).id_comp n s
  comp_id := fun n {_ _} s => (F.obj x).comp_id n s
  comp_assoc := fun n {_ _ _ _} u t s => (F.obj x).comp_assoc n u t s

variable {x y z : C.Obj}

private abbrev push (g : C.Hom1 x y) (p : Point F x) : Point F y :=
  ⟨p.src, C.comp1 g p.mor, p.val⟩

private def move (g : C.Hom1 x y) (n : Nat) (p q : Point F x)
    (s : (F.obj x).Hom n p.eval q.eval) :
    (F.obj y).Hom n (push F g p).eval (push F g q).eval :=
  (F.obj y).comp n ((F.obj y).deg0 n ((F.compositor g q.mor).fwd.comp0 q.val))
    ((F.obj y).comp n ((F.on1 g).onHom n s)
      ((F.obj y).deg0 n ((F.compositor g p.mor).bwd.comp0 p.val)))

private theorem forward (g : C.Hom1 x y) (n : Nat) (p q : Point F x)
    (s : (F.obj x).Hom n p.eval q.eval) :
    (F.obj y).comp n (move F g n p q s)
      ((F.obj y).deg0 n ((F.compositor g p.mor).fwd.comp0 p.val)) =
    (F.obj y).comp n ((F.obj y).deg0 n ((F.compositor g q.mor).fwd.comp0 q.val))
      ((F.on1 g).onHom n s) := by
  unfold move
  rw [(F.obj y).comp_assoc, (F.obj y).comp_assoc, ← degComp,
    (F.compositor g p.mor).bwd_fwd, degId, (F.obj y).comp_id]

private abbrev act (g : C.Hom1 x y) : SimpFunctor (fiber F x) (fiber F y) where
  onObj := push F g
  onHom := fun n {p q} s => move F g n p q s
  map_sMap := fun {_ _ _ _} θ s => by
    simp only [fiber, move, SimpCat.sMap_comp_hom, sDeg, SimpFunctor.map_sMap]
  map_id := fun n p => by
    simp only [fiber, move, SimpFunctor.map_id, SimpCat.id_comp, ← degComp,
      SimpNatIso.fwd_bwd, degId, push, Point.eval]
  map_comp := fun n {p q r} t s => by
    change move F g n p r ((F.obj x).comp n t s) =
      (F.obj y).comp n (move F g n q r t) (move F g n p q s)
    unfold move
    simp only [SimpFunctor.map_comp, SimpCat.comp_assoc]
    rw [← (F.obj y).comp_assoc n ((F.obj y).deg0 n ((F.compositor g q.mor).bwd.comp0 q.val)),
      ← degComp, (F.compositor g q.mor).bwd_fwd, degId, (F.obj y).id_comp]

private theorem splitIso {A B : SimpCat} {K L : SimpFunctor A B}
    (i : SimpNatIso K L) (a : A.Obj) : Split B (i.fwd.comp0 a) :=
  ⟨_, i.fwd_bwd a⟩

private theorem actId (x : C.Obj) :
    act F (C.id1 x) = SimpFunctor.id (fiber F x) := by
  apply funExtSC
  · funext p
    cases p
    simp only [act, push, SimpFunctor.id, C.id1_comp1]
  · intro n p q s
    refine compareMaps (S := F.obj x)
      (congrArg (fun k => (F.on1 k).onObj p.val) (C.id1_comp1 p.mor))
      (congrArg (fun k => (F.on1 k).onObj q.val) (C.id1_comp1 q.mor))
      _ _ _ (splitIso (F.compositor (C.id1 x) p.mor) p.val)
      (forward F (C.id1 x) n p q s) ?_
    rw [F.left_unit, F.left_unit]
    exact ((F.unitor x).bwd.naturality n s).symm

private theorem actComp (g : C.Hom1 y z) (f : C.Hom1 x y) :
    act F (C.comp1 g f) = SimpFunctor.comp (act F g) (act F f) := by
  apply funExtSC
  · funext p
    cases p
    simp only [act, push, SimpFunctor.comp, C.comp1_assoc]
  · intro n p q s
    refine compareMaps (S := F.obj z)
      (congrArg (fun k => (F.on1 k).onObj p.val) (C.comp1_assoc g f p.mor))
      (congrArg (fun k => (F.on1 k).onObj q.val) (C.comp1_assoc g f q.mor))
      _ ((F.obj z).comp 0 ((F.compositor (C.comp1 g f) q.mor).fwd.comp0 q.val)
        ((F.compositor g f).fwd.comp0 q.eval))
      ((F.on1 g).onHom n ((F.on1 f).onHom n s))
      (splitComp (splitIso (F.compositor (C.comp1 g f) p.mor) p.val)
        (splitIso (F.compositor g f) p.eval)) ?_ ?_
    · simp only [act, degComp]
      rw [← (F.obj z).comp_assoc, forward, (F.obj z).comp_assoc,
        ← (F.compositor g f).fwd.naturality n s, (F.obj z).comp_assoc]
    · rw [F.pentagon, F.pentagon]
      simp only [SimpFunctor.comp, act, degComp, ← mapDeg]
      rw [← (F.obj z).comp_assoc, forward, (F.obj z).comp_assoc,
        ← (F.on1 g).map_comp, forward, (F.on1 g).map_comp, (F.obj z).comp_assoc]

private theorem whisker {f f' : C.Hom1 x y} (α : C.Hom2 f f')
    {w : C.Obj} (k : C.Hom1 w x) (a : (F.obj w).Obj) :
    (F.obj y).comp 0 ((F.on2 (C.hComp α (C.id2 k))).comp0 a)
      ((F.compositor f k).fwd.comp0 a) =
    (F.obj y).comp 0 ((F.compositor f' k).fwd.comp0 a)
      ((F.on2 α).comp0 ((F.on1 k).onObj a)) := by
  have h := F.compositor_nat α (C.id2 k) a
  simp only [SimpNatTrans.hComp, F.on2_id, SimpFunctor.map_id, SimpCat.comp_id] at h
  exact h

private def cell {f f' : C.Hom1 x y} (α : C.Hom2 f f') :
    SimpNatTrans (act F f) (act F f') where
  comp0 := fun p => (F.on2 (C.hComp α (C.id2 p.mor))).comp0 p.val
  naturality := fun n {p q} s => by
    change (F.obj y).comp n
      ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 q.mor))).comp0 q.val))
      (move F f n p q s) =
      (F.obj y).comp n (move F f' n p q s)
        ((F.obj y).deg0 n ((F.on2 (C.hComp α (C.id2 p.mor))).comp0 p.val))
    apply cancel (splitIso (F.compositor f p.mor) p.val)
    rw [(F.obj y).comp_assoc, forward, ← (F.obj y).comp_assoc,
      ← degComp, whisker, degComp, (F.obj y).comp_assoc, (F.on2 α).naturality n s,
      (F.obj y).comp_assoc n (move F f' n p q s), ← degComp, whisker, degComp,
      ← (F.obj y).comp_assoc n (move F f' n p q s), forward, (F.obj y).comp_assoc]

private theorem transportCell {p q p' q' : Point F x} (hp : p = p') (hq : q = q')
    (s : (fiber F x).Hom 0 p q) :
    eqHom0L (S := fiber F x) hp (eqHom0R (S := fiber F x) hq s) =
      eqHom0L (S := F.obj x) (congrArg Point.eval hp)
        (eqHom0R (S := F.obj x) (congrArg Point.eval hq) s) := by
  cases hp
  cases hq
  rfl

private theorem transportTwo {f f' g g' : C.Hom1 x y}
    (hf : f = f') (hg : g = g') (α : C.Hom2 f g) (a : (F.obj x).Obj) :
    eqHom0L (congrArg (fun k => (F.on1 k).onObj a) hf)
      (eqHom0R (congrArg (fun k => (F.on1 k).onObj a) hg) ((F.on2 α).comp0 a)) =
    (F.on2 (eqHom2 hf hg α)).comp0 a := by
  cases hf
  cases hg
  rfl

private theorem horizontal {f f' : C.Hom1 x y} {g g' : C.Hom1 y z}
    (β : C.Hom2 g g') (α : C.Hom2 f f') (a : (F.obj x).Obj) :
    (F.on2 (C.hComp β α)).comp0 a =
      (F.obj z).comp 0 ((F.on2 (C.hComp β (C.id2 f'))).comp0 a)
        ((F.obj z).comp 0 ((F.compositor g f').fwd.comp0 a)
          ((F.obj z).comp 0 ((F.on1 g).onHom 0 ((F.on2 α).comp0 a))
            ((F.compositor g f).bwd.comp0 a))) := by
  apply cancel (splitIso (F.compositor g f) a)
  simp only [degZero, F.compositor_nat β α, SimpNatTrans.hComp,
    SimpCat.comp_assoc, SimpNatIso.bwd_fwd, SimpCat.comp_id]
  rw [← (F.obj z).comp_assoc, ← (F.obj z).comp_assoc, whisker]

private def strict : Strict2FunctorSCat C where
  obj := fiber F
  on1 := act F
  on2 := cell F
  strict_id := actId F
  strict_comp := actComp F
  strict_vId := fun f p => by
    simp only [cell, fiber, act, push, Point.eval, C.hComp_id2, F.on2_id]
  strict_vComp := fun β α p => by
    simp only [cell, fiber]
    rw [← F.on2_vComp, C.interchange, C.id2_vComp]
  strict_hComp := fun {x y z f f' g g'} β α p => by
    refine (transportCell F _ _ _).trans ?_
    refine (transportTwo F (C.comp1_assoc g f p.mor) (C.comp1_assoc g' f' p.mor)
      (C.hComp (C.hComp β α) (C.id2 p.mor)) p.val).trans ?_
    rw [C.hComp_assoc]
    simp only [SimpNatTrans.hComp, cell, act, move, fiber, degZero]
    exact horizontal F β (C.hComp α (C.id2 p.mor)) p.val

private def equivAt (x : C.Obj) : SimpEquiv (fiber F x) (F.obj x) where
  toFun :=
    { onObj := Point.eval
      onHom := fun _ {_ _} s => s
      map_sMap := fun {_ _ _ _} _ _ => rfl
      map_id := fun _ _ => rfl
      map_comp := fun _ {_ _ _} _ _ => rfl }
  invFun :=
    { onObj := fun a => ⟨x, C.id1 x, a⟩
      onHom := fun n {_ _} s => (F.on1 (C.id1 x)).onHom n s
      map_sMap := fun {_ _ _ _} θ s => (F.on1 (C.id1 x)).map_sMap θ s
      map_id := fun n a => (F.on1 (C.id1 x)).map_id n a
      map_comp := fun n {_ _ _} t s => (F.on1 (C.id1 x)).map_comp n t s }
  rightIso :=
    { fwd := (F.unitor x).bwd
      bwd := (F.unitor x).fwd
      bwd_fwd := (F.unitor x).fwd_bwd
      fwd_bwd := (F.unitor x).bwd_fwd }
  leftIso :=
    { fwd :=
        { comp0 := fun p => (F.unitor x).bwd.comp0 p.eval
          naturality := fun n {_ _} s => (F.unitor x).bwd.naturality n s }
      bwd :=
        { comp0 := fun p => (F.unitor x).fwd.comp0 p.eval
          naturality := fun n {_ _} s => (F.unitor x).fwd.naturality n s }
      bwd_fwd := fun p => (F.unitor x).fwd_bwd p.eval
      fwd_bwd := fun p => (F.unitor x).bwd_fwd p.eval }
  fullyFaithful := fun _ _ _ => ⟨fun _ _ h => h, fun t => ⟨t, rfl⟩⟩

private theorem transportEnd {p q : Point F x} {a : (F.obj x).Obj} (h : p = q)
    {s : (F.obj x).Hom 0 a p.eval} {t : (F.obj x).Hom 0 a q.eval}
    (e : eqHom0R (congrArg Point.eval h) s = t) :
    s = (F.obj x).comp 0
      (eqHom0R (S := fiber F x) h.symm ((fiber F x).id 0 q)) t := by
  cases h
  exact e.trans ((F.obj x).id_comp 0 t).symm

private theorem transportComp {S : SimpCat} {a b c d : S.Obj} (h : c = d)
    (t : S.Hom 0 b c) (s : S.Hom 0 a b) :
    eqHom0R h (S.comp 0 t s) = S.comp 0 (eqHom0R h t) s := by
  cases h
  rfl

private def comparison (g : C.Hom1 x y) :
    SimpNatIso (SimpFunctor.comp (F.on1 g) (equivAt F x).toFun)
      (SimpFunctor.comp (equivAt F y).toFun (act F g)) where
  fwd :=
    { comp0 := fun p => (F.compositor g p.mor).fwd.comp0 p.val
      naturality := fun n {p q} s => (forward F g n p q s).symm }
  bwd :=
    { comp0 := fun p => (F.compositor g p.mor).bwd.comp0 p.val
      naturality := fun n {p q} s => by
        simp only [SimpFunctor.comp, equivAt, act, move]
        rw [← (F.obj y).comp_assoc, ← degComp,
          (F.compositor g q.mor).bwd_fwd, degId, (F.obj y).id_comp] }
  bwd_fwd := fun p => (F.compositor g p.mor).bwd_fwd p.val
  fwd_bwd := fun p => (F.compositor g p.mor).fwd_bwd p.val

private def equivalence : PseudoNatEquiv (strict F).toPseudo F where
  comp := equivAt F
  natIso := comparison F
  nat_unit := fun x p => by
    have h : push F (C.id1 x) p = p := congrArg (fun K => K.onObj p) (actId F x)
    have e := transportEnd F h (a := p.eval)
      (s := (F.obj x).comp 0 ((F.compositor (C.id1 x) p.mor).fwd.comp0 p.val)
        ((F.unitor x).fwd.comp0 p.eval))
      (t := (F.obj x).id 0 p.eval) (by
        rw [transportComp, F.left_unit, (F.unitor x).bwd_fwd])
    rw [(F.obj x).comp_id] at e
    exact e
  nat_comp := fun {x y z} g f p => by
    have h : push F (C.comp1 g f) p = push F g (push F f p) :=
      congrArg (fun K => K.onObj p) (actComp F g f)
    exact transportEnd F h (F.pentagon g f p.mor p.val)
  nat_hom2 := fun α p => whisker F α p.mor p.val

end OMA.S_mo_438484.Rectification

open OMA.S_mo_438484.Rectification

theorem OMA.solution : type_of% @OMA.S_mo_438484.main := by
  refine ⟨fun _ F => ⟨strict F, ⟨equivalence F⟩⟩, ?_, ?_, ?_⟩
  · intro C P Φ
    exact ⟨strict (P.toPseudo Φ), P.represents_of_equiv _ Φ ⟨equivalence (P.toPseudo Φ)⟩⟩
  · exact Bool.false_ne_true
  · exact ⟨strict OMA.S_mo_438484.nonStrictZ2Pseudo, ⟨equivalence _⟩⟩
