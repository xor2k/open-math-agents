import OMAStatements.S_mo_496014

namespace OMA.S_mo_496014.Proof

private lemma iso_ext {C : SmallCat} {x y : C.Obj} {e f : CatIso C x y}
    (h : e.toFun = f.toFun) : e = f := by
  have hi : e.invFun = f.invFun := by
    calc
      e.invFun = C.comp e.invFun (C.id y) := (C.comp_id _).symm
      _ = C.comp e.invFun (C.comp f.toFun f.invFun) := by rw [f.right_inv]
      _ = f.invFun := by rw [← h, ← C.assoc, e.left_inv, C.id_comp]
  cases e
  cases f
  simp only [CatIso.mk.injEq]
  exact ⟨h, hi⟩

private lemma cocone_ext {J C : SmallCat} {D : Functor J C} {x : C.Obj}
    {c d : Cocone D x} (h : ∀ j, c.leg j = d.leg j) : c = d := by
  cases c
  cases d
  simp only [Cocone.mk.injEq]
  exact funext h

private def isoId (C : SmallCat) (x : C.Obj) : CatIso C x x :=
  ⟨C.id x, C.id x, C.id_comp _, C.id_comp _⟩

private def isoComp {C : SmallCat} {x y z : C.Obj}
    (g : CatIso C y z) (f : CatIso C x y) : CatIso C x z where
  toFun := C.comp g.toFun f.toFun
  invFun := C.comp f.invFun g.invFun
  left_inv := by
    rw [C.assoc, ← C.assoc g.invFun g.toFun f.toFun, g.left_inv, C.id_comp, f.left_inv]
  right_inv := by
    rw [C.assoc, ← C.assoc f.toFun f.invFun g.invFun, f.right_inv, C.id_comp, g.right_inv]

private lemma yoneda (F : FlaggedCat) (a b : F.G.toCat.Obj)
    (h : Nonempty (RepNatIso F.C (F.flag.obj a) (F.flag.obj b))) : WeakIso F a b := by
  rcases h with ⟨e⟩
  refine ⟨⟨e.invFun _ (F.C.id (F.flag.obj b)), e.toFun _ (F.C.id (F.flag.obj a)), ?_, ?_⟩⟩
  · rw [← e.nat_inv, F.C.comp_id, e.left_inv]
  · rw [← e.nat_to, F.C.comp_id, e.right_inv]

private lemma roundTrip {J C : SmallCat} {D : Functor J C} {x y : C.Obj}
    {c : Cocone D x} {d : Cocone D y} {f : C.Hom x y} {g : C.Hom y x}
    (hc : IsBijective (fun u : C.Hom x x => coconePostcomp u c))
    (hf : coconePostcomp f c = d) (hg : coconePostcomp g d = c) :
    C.comp g f = C.id x := by
  rcases hc with ⟨r, hr, _⟩
  have he : coconePostcomp (C.comp g f) c = coconePostcomp g (coconePostcomp f c) :=
    cocone_ext (fun j => C.assoc g f (c.leg j))
  have hi : coconePostcomp (C.id x) c = c :=
    cocone_ext (fun j => C.id_comp (c.leg j))
  rw [hf, hg] at he
  exact (hr _).symm.trans ((congrArg r (he.trans hi.symm)).trans (hr _))

private lemma weakUnique (F : FlaggedCat) (J : SmallCat) (D : Functor J F.C)
    (a b : F.G.toCat.Obj) (ha : IsWeakColimit F D a) (hb : IsWeakColimit F D b) :
    WeakIso F a b := by
  rcases ha with ⟨c, hc⟩
  rcases hb with ⟨d, hd⟩
  rcases hc (F.flag.obj b) with ⟨r, _, hr⟩
  rcases hd (F.flag.obj a) with ⟨s, _, hs⟩
  have hf : coconePostcomp (r d) c = d := hr d
  have hg : coconePostcomp (s c) d = c := hs c
  exact ⟨⟨r d, s c, roundTrip (hc _) hf hg, roundTrip (hd _) hg hf⟩⟩

private def point (C : SmallCat) (x : C.Obj) : Functor terminalCat C where
  obj := fun _ => x
  map := fun _ => C.id x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp (C.id x)).symm

private lemma pointColimit (F : FlaggedCat) (x : F.C.Obj)
    (b : F.G.toCat.Obj) (e : CatIso F.C x (F.flag.obj b)) :
    IsWeakColimit F (point F.C x) b := by
  refine ⟨{ leg := fun _ => e.toFun, comm := fun _ => F.C.comp_id e.toFun }, ?_⟩
  intro z
  refine ⟨fun c => F.C.comp (c.leg ()) e.invFun, ?_, ?_⟩
  · intro h
    change F.C.comp (F.C.comp h e.toFun) e.invFun = h
    rw [F.C.assoc, e.right_inv, F.C.comp_id]
  · intro c
    apply cocone_ext
    intro j
    cases j
    have cancel (k : F.C.Hom x z) : F.C.comp (F.C.comp k e.invFun) e.toFun = k := by
      rw [F.C.assoc, e.left_inv, F.C.comp_id]
    exact cancel (c.leg ())

private lemma strongIff (F : FlaggedCat) :
    HasStrongUniqueColimits F ↔ (∀ a b : F.G.toCat.Obj, WeakIso F a b → StrongIso F a b) := by
  constructor
  · rintro h a b ⟨e⟩
    exact h terminalCat (point F.C (F.flag.obj a)) a b
      (pointColimit F _ a (isoId F.C _)) (pointColimit F _ b e)
  · intro h J D a b ha hb
    exact h a b (weakUnique F J D a b ha hb)

private lemma completeUnique (F : FlaggedCat) (hc : IsComplete F) :
    (∀ a b : F.G.toCat.Obj, StrongIso F a b ↔ WeakIso F a b) ∧
    HasStrongUniqueColimits F := by
  have liftIso : ∀ a b : F.G.toCat.Obj, WeakIso F a b → StrongIso F a b := by
    rintro a b ⟨e⟩
    rcases hc a b with ⟨r, _, _⟩
    exact ⟨r e⟩
  exact ⟨fun a b => ⟨fun ⟨u⟩ => ⟨flagOnIso F u⟩, liftIso a b⟩, (strongIff F).mpr liftIso⟩

private def coreGroupoid (C : SmallCat) : Groupoid where
  toCat := {
    Obj := C.Obj
    Hom := CatIso C
    id := isoId C
    comp := isoComp
    id_comp := fun f => iso_ext (C.id_comp f.toFun)
    comp_id := fun f => iso_ext (C.comp_id f.toFun)
    assoc := fun h g f => iso_ext (C.assoc h.toFun g.toFun f.toFun)
  }
  inv := fun f => ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  inv_comp := fun f => iso_ext f.left_inv
  comp_inv := fun f => iso_ext f.right_inv

private def completion (F : FlaggedCat) : FlaggedCat where
  G := coreGroupoid F.C
  C := F.C
  flag := {
    obj := fun x => x
    map := fun e => e.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  essSurj := fun d => ⟨d, ⟨isoId F.C d⟩⟩

private def completionMor (F : FlaggedCat) : FlaggedMor F (completion F) where
  onG := {
    obj := F.flag.obj
    map := fun u => flagOnIso F u
    map_id := fun a => iso_ext (F.flag.map_id a)
    map_comp := fun g f => iso_ext (F.flag.map_comp g f)
  }
  onC := {
    obj := fun x => x
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  comm_obj := fun _ => rfl
  comm_map := fun _ => rfl

private lemma rezk (F : FlaggedCat) :
    ∃ (Fhat : FlaggedCat) (M : FlaggedMor F Fhat),
      IsComplete Fhat ∧ IsDKEquiv M ∧
      (∀ a b : Fhat.G.toCat.Obj, StrongIso Fhat a b ↔ WeakIso Fhat a b) ∧
      HasStrongUniqueColimits Fhat := by
  have hc : IsComplete (completion F) := by
    intro a b
    exact ⟨fun e => e, fun _ => rfl, fun _ => rfl⟩
  refine ⟨completion F, completionMor F, hc, ?_, completeUnique _ hc⟩
  exact ⟨fun d => ⟨d, ⟨isoId F.C d⟩⟩, fun _ _ => ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩⟩

private lemma emptyColimit (b : Bool) :
    IsWeakColimit nonCompleteFlagged (emptyDiagram terminalCat) b := by
  refine ⟨{ leg := fun j => Empty.elim j, comm := fun {j _} _ => Empty.elim j }, ?_⟩
  intro x
  exact ⟨fun _ => (), fun _ => rfl, fun _ => cocone_ext (fun j => Empty.elim j)⟩

end OMA.S_mo_496014.Proof

open OMA.S_mo_496014 OMA.S_mo_496014.Proof

theorem OMA.solution : type_of% @OMA.S_mo_496014.main := by
  refine ⟨yoneda, weakUnique, strongIff, completeUnique, ?_, rezk, ?_⟩
  · intro F P hinv huniq a b ha hw
    exact huniq a b ha ((hinv a b hw).mp ha)
  · have hw : WeakIso nonCompleteFlagged false true := ⟨isoId terminalCat ()⟩
    have hn : ¬ StrongIso nonCompleteFlagged false true := by
      rintro ⟨⟨h⟩⟩
      cases h
    have hu : ¬ HasStrongUniqueColimits nonCompleteFlagged :=
      fun h => hn ((strongIff _).mp h false true hw)
    exact ⟨fun h => hu (completeUnique _ h).2, hu, emptyColimit false, emptyColimit true, hw, hn⟩
