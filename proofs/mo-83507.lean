import OMAStatements.S_mo_83507

open OMA.S_mo_83507

namespace PolyProof

noncomputable section

variable {E : CellularExtensionEnv} {X Y Z W : E.Obj}

theorem cellComp {A B C : E.Obj} (f : E.Hom A B) (g : E.Hom B C)
    (n : Nat) (x : (E.glob A).cell n) :
    (E.globHom (E.comp f g)).onCell n x =
      (E.globHom g).onCell n ((E.globHom f).onCell n x) := by
  rw [E.globHom_comp]
  rfl

theorem parallelMap {G H : GlobSet} (p : GlobHom G H)
    {n : Nat} {u v : G.cell n} (h : Parallel G u v) :
    Parallel H (p.onCell n u) (p.onCell n v) := by
  cases n with
  | zero => trivial
  | succ m =>
    exact ⟨by rw [p.map_src, p.map_src, h.1], by rw [p.map_tgt, p.map_tgt, h.2]⟩

abbrev j (P : RelPolygraph E X) (n : Nat) : E.Hom (P.obj n) P.realize :=
  (E.seqColim P.obj P.inc).colimIn n

theorem comm (P : RelPolygraph E X) (n : Nat) :
    E.comp (P.inc n) (j P (n+1)) = j P n :=
  (E.seqColim P.obj P.inc).colimComm n

theorem realizeComm {P Q : RelPolygraph E X} (a : RelPolyHom P Q) (n : Nat) :
    E.comp (j P n) a.realizeHom = E.comp (a.stageHom n) (j Q n) := by
  unfold RelPolyHom.realizeHom
  apply (E.seqColim P.obj P.inc).desc_comp

theorem colimExt (P : RelPolygraph E X) {u v : E.Hom P.realize Y}
    (h : ∀ n, E.comp (j P n) u = E.comp (j P n) v) : u = v := by
  let c := fun n => E.comp (j P n) v
  have hc : ∀ n, E.comp (P.inc n) (c (n+1)) = c n := by
    intro n
    unfold c
    rw [← E.comp_assoc, comm]
  have d := (E.seqColim P.obj P.inc).desc_uniq Y c hc
  exact (d u h).trans (d v (fun _ => rfl)).symm

theorem zeroExt (P : RelPolygraph E X) {u v : E.Hom (P.obj 0) Y}
    (h : E.comp P.ext0.incl u = E.comp P.ext0.incl v)
    (e : ∀ a, (E.globHom u).onCell 0 (P.ext0.genMap a) =
      (E.globHom v).onCell 0 (P.ext0.genMap a)) : u = v := by
  have d := P.ext0.extend_uniq Y (E.comp P.ext0.incl v)
    (fun a => (E.globHom v).onCell 0 (P.ext0.genMap a))
  exact (d u h e).trans (d v rfl (fun _ => rfl)).symm

theorem succExt (P : RelPolygraph E X) (n : Nat) {u v : E.Hom (P.obj (n+1)) Y}
    (h : E.comp (P.inc n) u = E.comp (P.inc n) v)
    (e : ∀ a, (E.globHom u).onCell (n+1) ((P.extSucc n).genMap a) =
      (E.globHom v).onCell (n+1) ((P.extSucc n).genMap a)) : u = v := by
  have d := (P.extSucc n).extend_uniq Y (E.comp (P.inc n) v)
    (fun a => (E.globHom v).onCell (n+1) ((P.extSucc n).genMap a))
    (fun a => by rw [(E.globHom v).map_src, (P.extSucc n).genMap_src, cellComp])
    (fun a => by rw [(E.globHom v).map_tgt, (P.extSucc n).genMap_tgt, cellComp])
  exact (d u h e).trans (d v rfl (fun _ => rfl)).symm

structure Stage (E : CellularExtensionEnv) (Y : E.Obj) where
  obj : E.Obj
  p : E.Hom obj Y

structure Gen (n : Nat) (S : Stage E Y) where
  s : (E.glob S.obj).cell n
  t : (E.glob S.obj).cell n
  y : (E.glob Y).cell (n+1)
  par : Parallel (E.glob S.obj) s t
  hs : (E.glob Y).src y = (E.globHom S.p).onCell n s
  ht : (E.glob Y).tgt y = (E.globHom S.p).onCell n t

def step (n : Nat) (S : Stage E Y) : Stage E Y where
  obj := E.extSuccObj S.obj n (Gen n S) Gen.s Gen.t Gen.par
  p := (E.extSuccData S.obj n (Gen n S) Gen.s Gen.t Gen.par).extend
    Y S.p Gen.y Gen.hs Gen.ht

variable (f : E.Hom X Y)

def tower : Nat → Stage E Y :=
  Nat.rec (motive := fun _ => Stage E Y)
    ⟨E.ext0Obj X ((E.glob Y).cell 0),
      (E.ext0Data X ((E.glob Y).cell 0)).extend Y f id⟩ step

abbrev U : RelPolygraph E X where
  gen0 := (E.glob Y).cell 0
  obj n := (tower f n).obj
  inc n := E.extSuccInc (tower f n).obj n (Gen n (tower f n)) Gen.s Gen.t Gen.par
  gen n := Gen n (tower f n)
  srcGen _ := Gen.s
  tgtGen _ := Gen.t
  parGen _ := Gen.par
  ext0 := E.ext0Data X ((E.glob Y).cell 0)
  extSucc n := E.extSuccData (tower f n).obj n (Gen n (tower f n)) Gen.s Gen.t Gen.par

def p (n : Nat) : E.Hom ((U f).obj n) Y := (tower f n).p

theorem pComm (n : Nat) : E.comp ((U f).inc n) (p f (n+1)) = p f n :=
  ((U f).extSucc n).extend_inc Y (p f n) Gen.y Gen.hs Gen.ht

theorem pIncl : E.comp (U f).ext0.incl (p f 0) = f :=
  (E.ext0Data X ((E.glob Y).cell 0)).extend_incl Y f id

theorem pZero (a : (U f).gen0) :
    (E.globHom (p f 0)).onCell 0 ((U f).ext0.genMap a) = a :=
  (E.ext0Data X ((E.glob Y).cell 0)).extend_gen Y f id a

theorem pSucc (n : Nat) (a : Gen n (tower f n)) :
    (E.globHom (p f (n+1))).onCell (n+1) (((U f).extSucc n).genMap a) = a.y :=
  ((U f).extSucc n).extend_gen Y (p f n) Gen.y Gen.hs Gen.ht a

def proj : E.Hom (U f).realize Y :=
  (E.seqColim (U f).obj (U f).inc).desc Y (p f) (pComm f)

theorem projComm (n : Nat) : E.comp (j (U f) n) (proj f) = p f n :=
  (E.seqColim (U f).obj (U f).inc).desc_comp Y (p f) (pComm f) n

def res : RelPolyFactorization f where
  poly := U f
  proj := proj f
  factors := by
    change E.comp (E.comp (U f).ext0.incl (j (U f) 0)) (proj f) = f
    rw [E.comp_assoc, projComm, pIncl]

theorem reflectParallel (P : RelPolygraph E X) (n : Nat) (u v : (E.glob (P.obj n)).cell n)
    (h : Parallel (E.glob P.realize) ((E.globHom (j P n)).onCell n u)
      ((E.globHom (j P n)).onCell n v)) : Parallel (E.glob (P.obj n)) u v := by
  cases n with
  | zero => trivial
  | succ m =>
    have inj := E.colim_cell_inj P.obj P.inc P.gen P.srcGen P.tgtGen P.parGen P.extSucc
      m (m+1) (Nat.le_succ m)
    have hs := h.1
    have ht := h.2
    rw [(E.globHom (j P (m+1))).map_src, (E.globHom (j P (m+1))).map_src] at hs
    rw [(E.globHom (j P (m+1))).map_tgt, (E.globHom (j P (m+1))).map_tgt] at ht
    exact ⟨inj _ _ hs, inj _ _ ht⟩

theorem fib : IsTrivialFibration (E.globHom (proj f)) := by
  constructor
  · intro y
    refine ⟨(E.globHom (j (U f) 0)).onCell 0 ((U f).ext0.genMap y), ?_⟩
    rw [← cellComp, projComm, pZero]
  · intro n u v hp y hs ht
    have sur : ∀ y : (E.glob (U f).realize).cell n,
        ∃ x, (E.globHom (j (U f) n)).onCell n x = y :=
      E.colim_cell_surj (U f).obj (U f).inc (U f).gen (U f).srcGen
        (U f).tgtGen (U f).parGen (U f).extSucc n n (Nat.le_refl n)
    obtain ⟨u', hu⟩ := sur u
    obtain ⟨v', hv⟩ := sur v
    subst u
    subst v
    rw [← cellComp, projComm] at hs ht
    let a : Gen n (tower f n) := ⟨u', v', y, reflectParallel (U f) n u' v' hp, hs, ht⟩
    refine ⟨(E.globHom (j (U f) (n+1))).onCell (n+1)
      (((U f).extSucc n).genMap a), ?_, ?_, ?_⟩
    · rw [(E.globHom (j (U f) (n+1))).map_src, ((U f).extSucc n).genMap_src,
        ← cellComp, comm]
    · rw [(E.globHom (j (U f) (n+1))).map_tgt, ((U f).extSucc n).genMap_tgt,
        ← cellComp, comm]
    · rw [← cellComp, projComm, pSucc]

variable {f} (F : RelPolyFactorization f)

def q (n : Nat) := E.comp (j F.poly n) F.proj

theorem qComm (n : Nat) : E.comp (F.poly.inc n) (q F (n+1)) = q F n := by
  unfold q
  rw [← E.comp_assoc, comm]

structure Lift (n : Nat) where
  hom : E.Hom (F.poly.obj n) ((U f).obj n)
  over : E.comp hom (p f n) = q F n

def label0 (a : F.poly.gen0) : (U f).gen0 :=
  (E.globHom (q F 0)).onCell 0 (F.poly.ext0.genMap a)

def first : Lift F 0 where
  hom := F.poly.ext0.extend _ (U f).ext0.incl (fun a => (U f).ext0.genMap (label0 F a))
  over := by
    apply zeroExt F.poly
    · rw [← E.comp_assoc, F.poly.ext0.extend_incl, pIncl]
      unfold q
      rw [← E.comp_assoc]
      exact F.factors.symm
    · intro a
      rw [cellComp, F.poly.ext0.extend_gen, pZero]
      rfl

def label {n : Nat} (l : Lift F n) (a : F.poly.gen n) : Gen n (tower f n) where
  s := (E.globHom l.hom).onCell n (F.poly.srcGen n a)
  t := (E.globHom l.hom).onCell n (F.poly.tgtGen n a)
  y := (E.globHom (q F (n+1))).onCell (n+1) ((F.poly.extSucc n).genMap a)
  par := parallelMap (E.globHom l.hom) (F.poly.parGen n a)
  hs := by
    rw [(E.globHom (q F (n+1))).map_src, (F.poly.extSucc n).genMap_src,
      ← cellComp, qComm, ← l.over, cellComp]
    rfl
  ht := by
    rw [(E.globHom (q F (n+1))).map_tgt, (F.poly.extSucc n).genMap_tgt,
      ← cellComp, qComm, ← l.over, cellComp]
    rfl

def advance (n : Nat) (l : Lift F n) : Lift F (n+1) where
  hom := (F.poly.extSucc n).extend _ (E.comp l.hom ((U f).inc n))
    (fun a => ((U f).extSucc n).genMap (label F l a))
    (fun a => by rw [((U f).extSucc n).genMap_src, cellComp]; rfl)
    (fun a => by rw [((U f).extSucc n).genMap_tgt, cellComp]; rfl)
  over := by
    apply succExt F.poly n
    · rw [← E.comp_assoc, (F.poly.extSucc n).extend_inc, E.comp_assoc, pComm, l.over, qComm]
    · intro a
      rw [cellComp, (F.poly.extSucc n).extend_gen, pSucc]
      rfl

def lifts : ∀ n, Lift F n := Nat.rec (motive := Lift F) (first F) (advance F)

def terminal : RelPolyHom F.poly (U f) where
  mapGen0 := label0 F
  mapGen n := label F (lifts F n)
  stageHom n := (lifts F n).hom
  stage0_incl := F.poly.ext0.extend_incl _ (U f).ext0.incl
    (fun a => (U f).ext0.genMap (label0 F a))
  stage0_gen a := F.poly.ext0.extend_gen _ (U f).ext0.incl
    (fun b => (U f).ext0.genMap (label0 F b)) a
  stage_comm n := by
    change E.comp (F.poly.inc n) (advance F n (lifts F n)).hom = _
    unfold advance
    apply (F.poly.extSucc n).extend_inc
  stage_src _ _ := rfl
  stage_tgt _ _ := rfl
  stage_gen n a := by
    change (E.globHom (advance F n (lifts F n)).hom).onCell (n+1) _ = _
    unfold advance
    apply (F.poly.extSucc n).extend_gen

theorem terminalComm : E.comp (terminal F).realizeHom (proj f) = F.proj := by
  apply colimExt F.poly
  intro n
  rw [← E.comp_assoc, realizeComm, E.comp_assoc, projComm]
  exact (lifts F n).over

theorem genExt {n : Nat} {S : Stage E Y} {a b : Gen n S}
    (hs : a.s = b.s) (ht : a.t = b.t) (hy : a.y = b.y) : a = b := by
  cases a
  cases b
  cases hs
  cases ht
  cases hy
  rfl

theorem homExt {P Q : RelPolygraph E X} {a b : RelPolyHom P Q}
    (h : a.mapGen0 = b.mapGen0) (k : a.mapGen = b.mapGen)
    (l : a.stageHom = b.stageHom) : a = b := by
  cases a
  cases b
  cases h
  cases k
  cases l
  rfl

theorem unique (b : RelPolyHom F.poly (U f))
    (hb : E.comp b.realizeHom (proj f) = F.proj) : b = terminal F := by
  have over (n : Nat) : E.comp (b.stageHom n) (p f n) = q F n := by
    rw [← projComm, ← E.comp_assoc, ← realizeComm, E.comp_assoc, hb]
    rfl
  have h0 : b.mapGen0 = (terminal F).mapGen0 := by
    funext a
    rw [← pZero f (b.mapGen0 a), ← b.stage0_gen, ← cellComp, over]
    rfl
  have hg (n : Nat) (ih : b.stageHom n = (terminal F).stageHom n) :
      b.mapGen n = (terminal F).mapGen n := by
    funext a
    apply genExt (S := tower f n)
    · exact (b.stage_src n a).trans (by rw [ih, ← (terminal F).stage_src])
    · exact (b.stage_tgt n a).trans (by rw [ih, ← (terminal F).stage_tgt])
    · rw [← pSucc f n (b.mapGen n a), ← b.stage_gen, ← cellComp, over]
      rfl
  have hs (n : Nat) : b.stageHom n = (terminal F).stageHom n := by
    induction n with
    | zero =>
      apply zeroExt F.poly
      · rw [b.stage0_incl, (terminal F).stage0_incl]
      · intro a
        rw [b.stage0_gen, (terminal F).stage0_gen, h0]
    | succ n ih =>
      apply succExt F.poly n
      · rw [b.stage_comm, (terminal F).stage_comm, ih]
      · intro a
        rw [b.stage_gen, (terminal F).stage_gen, hg n ih]
  exact homExt h0 (funext fun n => hg n (hs n)) (funext hs)

variable {f' : E.Hom X Z} {f'' : E.Hom X W}

def post (g : E.Hom Y Z) (h : E.comp f g = f') : RelPolyFactorization f' where
  poly := U f
  proj := E.comp (proj f) g
  factors := by
    rw [← E.comp_assoc]
    exact (congrArg (fun u => E.comp u g) (res f).factors).trans h

def action (g : E.Hom Y Z) (h : E.comp f g = f') : RelPolyHom (U f) (U f') :=
  terminal (post g h)

theorem natural (g : E.Hom Y Z) (h : E.comp f g = f') :
    E.comp (action g h).realizeHom (proj f') = E.comp (proj f) g :=
  terminalComm (post g h)

theorem actionId (u : E.Hom X Y) :
    action (E.id Y) (E.comp_id u) = relPolyId (U u) := by
  have hi : (relPolyId (U u)).realizeHom = E.id (U u).realize := by
    apply colimExt (U u)
    intro n
    rw [realizeComm, E.comp_id]
    exact E.id_comp _
  symm
  apply unique (post (E.id Y) (E.comp_id u))
  change E.comp (relPolyId (U u)).realizeHom (proj u) = E.comp (proj u) (E.id Y)
  rw [hi, E.id_comp, E.comp_id]

theorem realizeComp {P Q R : RelPolygraph E X} (a : RelPolyHom P Q) (b : RelPolyHom Q R) :
    (relPolyComp a b).realizeHom = E.comp a.realizeHom b.realizeHom := by
  apply colimExt P
  intro n
  rw [realizeComm, ← E.comp_assoc, realizeComm, E.comp_assoc, realizeComm, ← E.comp_assoc]
  rfl

theorem actionComp (g : E.Hom Y Z) (k : E.Hom Z W)
    (h : E.comp f g = f') (l : E.comp f' k = f'') :
    action (E.comp g k) (f := f) (f' := f'') (by rw [← E.comp_assoc, h, l]) =
      relPolyComp (action g h) (action k l) := by
  symm
  apply unique (post (E.comp g k) (f := f) (f' := f'') (by rw [← E.comp_assoc, h, l]))
  change E.comp (relPolyComp (action g h) (action k l)).realizeHom (proj f'') =
    E.comp (proj f) (E.comp g k)
  rw [realizeComp, E.comp_assoc, natural, ← E.comp_assoc, natural, E.comp_assoc]

def point : GlobSet where
  cell _ := Unit
  src _ := ()
  tgt _ := ()
  src_src _ := rfl
  tgt_src _ := rfl

def exampleEnv : CellularExtensionEnv where
  Obj := ULift.{1} Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  glob _ := point
  globHom _ := globId point
  globHom_id _ := rfl
  globHom_comp _ _ := rfl
  ext0Obj A _ := A
  ext0Data _ _ :=
    { incl := ()
      genMap := fun _ => ()
      extend := fun _ _ _ => ()
      extend_incl := fun _ _ _ => rfl
      extend_gen := fun _ _ _ _ => rfl
      extend_uniq := fun _ _ _ _ _ _ => rfl }
  extSuccObj A _ _ _ _ _ := A
  extSuccInc _ _ _ _ _ _ := ()
  extSuccData _ _ _ _ _ _ :=
    { genMap := fun _ => ()
      genMap_src := fun _ => rfl
      genMap_tgt := fun _ => rfl
      extend := fun _ _ _ _ _ => ()
      extend_inc := fun _ _ _ _ _ => rfl
      extend_gen := fun _ _ _ _ _ _ => rfl
      extend_uniq := fun _ _ _ _ _ _ _ _ => rfl }
  seqColim A _ :=
    { colimObj := A 0
      colimIn := fun _ => ()
      colimComm := fun _ => rfl
      desc := fun _ _ _ => ()
      desc_comp := fun _ _ _ _ => rfl
      desc_uniq := fun _ _ _ _ _ => rfl }
  colim_cell_surj _ _ _ _ _ _ _ _ _ _ y := ⟨y, rfl⟩
  colim_cell_inj _ _ _ _ _ _ _ _ _ _ _ _ h := h

end

end PolyProof

open PolyProof

theorem OMA.solution : type_of% @OMA.S_mo_83507.main := by
  constructor
  · intro E X
    refine ⟨fun {_} f => res f, ?_, ?_, ?_⟩
    · intro Y f
      exact fib f
    · intro Y f F
      exact ⟨terminal F, terminalComm F, PolyProof.unique F⟩
    · refine ⟨fun {_ _ _ _} g h => action g h, ?_, ?_, ?_⟩
      · intro Y Z f f' g h
        exact natural g h
      · intro Y f
        exact actionId f
      · intro Y Z W f f' f'' g k h l
        exact actionComp g k h l
  · exact ⟨exampleEnv, ULift.up (), fun _ => ⟨()⟩⟩
