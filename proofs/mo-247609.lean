import OMAStatements.S_mo_247609

open OMA.S_mo_247609
namespace H
noncomputable section
variable {A B C D : SmallCat} {R : RelCat}

def ev (F : Functor R.cat C) (h : ∀ {x y} {f : R.cat.Hom x y}, R.W f → IsIso (F.map f))
    {x y} : ZigZag R x y → C.Hom (F.obj x) (F.obj y)
  | .nil _ => C.id _
  | .fwd f p => C.comp (F.map f) (ev F h p)
  | .bwd _w hw p => C.comp (h hw).choose (ev F h p)

def liftF (F : Functor R.cat C) (h : ∀ {x y} {f : R.cat.Hom x y}, R.W f → IsIso (F.map f)) :
    Functor (hoCat R) C where
  obj := F.obj
  map := Quot.lift (ev F h) (by
    intro p q e
    induction e with
    | id_fwd p => simp only [ev, F.map_id, C.id_comp]
    | comp_fwd f g p => simp only [ev, F.map_comp, C.comp_assoc]
    | fwd_bwd w hw p => rw [ev, ev, ← C.comp_assoc, (h hw).choose_spec.1, C.id_comp]
    | bwd_fwd w hw p => rw [ev, ev, ← C.comp_assoc, (h hw).choose_spec.2, C.id_comp]
    | fwd_congr f _ ih => rw [ev, ev, ih]
    | bwd_congr w hw _ ih => rw [ev, ev, ih])
  map_id _ := rfl
  map_comp := by
    intro x y z p q
    induction p using Quot.ind with
    | _ p =>
      induction q using Quot.ind with
      | _ q =>
        change ev F h (p.append q) = C.comp (ev F h p) (ev F h q)
        induction p with
        | nil => exact (C.id_comp _).symm
        | fwd f p ih => simp only [ZigZag.append, ev, ih, C.comp_assoc]
        | bwd w hw p ih => simp only [ZigZag.append, ev, ih, C.comp_assoc]

lemma extF {F G : Functor A B} (e : F.obj = G.obj)
    (m : HEq (@F.map) (@G.map)) : F = G := by
  cases F
  cases G
  cases e
  cases m
  rfl

lemma fac (F : Functor R.cat C) (h : ∀ {x y} {f : R.cat.Hom x y}, R.W f → IsIso (F.map f)) :
    (locFunctor R).comp (liftF F h) = F := by
  refine extF rfl ?_
  apply heq_of_eq
  funext x y f
  exact C.comp_id (F.map f)

lemma cancel {x y z : C.Obj} {f : C.Hom x y} (h : IsIso f)
    {g k : C.Hom y z} (e : C.comp f g = C.comp f k) : g = k := by
  obtain ⟨i, _, hi⟩ := h
  have t := congrArg (C.comp i) e
  rwa [← C.comp_assoc, ← C.comp_assoc, hi, C.id_comp, C.id_comp] at t

lemma uniq (F G : Functor (hoCat R) C)
    (e : (locFunctor R).comp F = (locFunctor R).comp G) : F = G := by
  cases F with
  | mk a m mi mc =>
    cases G with
    | mk b n ni nc =>
      have ab : a = b := congrArg Functor.obj e
      subst b
      have t : ∀ {x y} (f : R.cat.Hom x y), m ((locFunctor R).map f) = n ((locFunctor R).map f) := by
        have u := Functor.mk.inj e
        exact fun {x y} f => congrFun (congrFun (congrFun (eq_of_heq u.2) x) y) f
      refine extF rfl ?_
      apply heq_of_eq
      funext x y p
      induction p using Quot.ind with
      | _ p =>
        change m (Quot.mk (LocStep R) p) = n (Quot.mk (LocStep R) p)
        induction p with
        | nil x => exact (mi x).trans (ni x).symm
        | fwd f p ih =>
          exact (mc ((locFunctor R).map f) (Quot.mk _ p)).trans
            ((congrArg₂ C.comp (t f) ih).trans (nc _ _).symm)
        | bwd w hw p ih =>
          let M : Functor (hoCat R) C := ⟨a, @m, mi, mc⟩
          apply cancel (C := C) (f := m ((locFunctor R).map w))
            ((isoRelMap M).map_W ((unitRel R).map_W hw))
          erw [← mc, t, ← nc]
          have r := Quot.sound (LocStep.fwd_bwd w hw p)
          exact (congrArg m r).trans (ih.trans (congrArg n r).symm)

def whisk (L : Functor A B) {F G : Functor B C} (i : NatIso F G) (K : Functor C D) :
    NatIso ((L.comp F).comp K) ((L.comp G).comp K) where
  hom x := K.map (i.hom (L.obj x))
  inv x := K.map (i.inv (L.obj x))
  hom_inv_id x := by erw [← K.map_comp, i.hom_inv_id, K.map_id]; rfl
  inv_hom_id x := by erw [← K.map_comp, i.inv_hom_id, K.map_id]; rfl
  naturality f := by
    simp only [Functor.comp, ← K.map_comp, i.naturality]

lemma post (F : Functor A B) (L : Functor B C) (K : Functor C B)
    (u : L.comp K = Functor.id B) (v : K.comp L = Functor.id C)
    (h : IsEquiv F) : IsEquiv (F.comp L) := by
  obtain ⟨G, ⟨i⟩, ⟨j⟩⟩ := h
  refine ⟨K.comp G, ?_, ?_⟩
  · change Nonempty (NatIso (Functor.id A) ((F.comp (L.comp K)).comp G))
    rw [u]
    exact ⟨i⟩
  · have t : Nonempty (NatIso ((K.comp G).comp (F.comp L)) (K.comp L)) :=
      ⟨whisk K j L⟩
    rw [v] at t
    exact t

lemma eqv (F : Functor A B) (L : Functor B C) (K : Functor C B)
    (u : L.comp K = Functor.id B) (v : K.comp L = Functor.id C) :
    IsEquiv (F.comp L) ↔ IsEquiv F := by
  refine ⟨fun h => ?_, post F L K u v⟩
  have t : IsEquiv (F.comp (L.comp K)) := post _ K L v u h
  rw [u] at t
  exact t

lemma transfer (f : RelFunctor R (isoRel C)) (G : Functor (hoCat R) C)
    (e : (locFunctor R).comp G = f.toFunctor) : IsWeakEquiv f ↔ IsEquiv G := by
  let L := locFunctor (isoRel C)
  let K := liftF (R := isoRel C) (Functor.id C) (fun h => h)
  have u : L.comp K = Functor.id C := fac (R := isoRel C) _ _
  have v : K.comp L = Functor.id _ := by
    apply uniq
    change (L.comp K).comp L = L
    rw [u]
    rfl
  have a : hoMap f = G.comp L := by
    apply uniq
    change f.toFunctor.comp L = ((locFunctor R).comp G).comp L
    rw [e]
    rfl
  unfold IsWeakEquiv
  rw [a]
  exact eqv G L K u v

lemma unitW (R : RelCat) : IsWeakEquiv (unitRel R) := by
  apply (transfer (unitRel R) (Functor.id _) rfl).2
  let C := hoCat R
  let i : NatIso (Functor.id C) (Functor.id C) :=
    ⟨C.id, C.id, fun _ => C.id_comp _, fun _ => C.id_comp _,
      fun f => (C.comp_id f).trans (C.id_comp f).symm⟩
  exact ⟨Functor.id _, ⟨i⟩, ⟨i⟩⟩

structure Twist (C : SmallCat) (x : C.Obj) where
  y : C.Obj
  f : C.Hom y x
  g : C.Hom x y
  fg : C.comp f g = C.id y
  gf : C.comp g f = C.id x

def twist (F : Functor A C) (s : ∀ a, Twist C (F.obj a)) : Functor A C where
  obj a := (s a).y
  map {a b} f := C.comp (C.comp (s a).f (F.map f)) (s b).g
  map_id a := by rw [F.map_id, C.comp_id, (s a).fg]
  map_comp {a b c} f g := by
    rw [F.map_comp, C.comp_assoc, C.comp_assoc, C.comp_assoc,
      ← C.comp_assoc (s b).g, ← C.comp_assoc (s b).g, (s b).gf, C.id_comp,
      C.comp_assoc]

lemma strict (J : Functor A B) (inj : Function.Injective J.obj)
    (F : Functor A C) (G : Functor B C) (i : NatIso F (J.comp G)) :
    ∃ L : Functor B C, J.comp L = F := by
  classical
  let t : ∀ a, Twist C (G.obj (J.obj a)) := fun a =>
    ⟨F.obj a, i.hom a, i.inv a, i.hom_inv_id a, i.inv_hom_id a⟩
  let s : ∀ b, Twist C (G.obj b) := fun b =>
    if h : ∃ a, J.obj a = b then h.choose_spec ▸ t h.choose
    else ⟨_, C.id _, C.id _, C.id_comp _, C.id_comp _⟩
  have st : (fun a => s (J.obj a)) = t := by
    funext a
    have h : ∃ x, J.obj x = J.obj a := ⟨a, rfl⟩
    dsimp only [s]
    rw [dif_pos h]
    have aux (x) (e : J.obj x = J.obj a) : (e ▸ t x : Twist C (G.obj (J.obj a))) = t a := by
      have ex := inj e
      subst x
      rfl
    exact aux _ h.choose_spec
  refine ⟨twist G s, ?_⟩
  change twist (J.comp G) (fun a => s (J.obj a)) = F
  rw [st]
  refine extF rfl ?_
  apply heq_of_eq
  funext a b f
  change C.comp (C.comp (i.hom a) ((J.comp G).map f)) (i.inv b) = F.map f
  rw [← i.naturality, C.comp_assoc, i.hom_inv_id, C.comp_id]

lemma relExt {X Y : RelCat} {f g : RelFunctor X Y} (h : f.toFunctor = g.toFunctor) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

lemma sat (X : RelCat) (h : IsFibrant X) :
    IsSaturated X ∧ ∀ {x y} (f : X.cat.Hom x y), X.W f → IsIso f := by
  let I : RelFunctor X X := ⟨Functor.id _, fun h => h⟩
  obtain ⟨L, e⟩ := h (unitRel X) ⟨fun _ _ h => h, unitW X⟩ I
  have a : ∀ {x y} (f : X.cat.Hom x y), IsIso ((locFunctor X).map f) →
      X.W (I.toFunctor.map f) := by
    rw [← e]
    exact fun _ h => L.map_W h
  have b : ∀ {x y} (f : X.cat.Hom x y), X.W f → IsIso (I.toFunctor.map f) := by
    rw [← e]
    exact fun _ h => (isoRelMap L.toFunctor).map_W ((unitRel X).map_W h)
  exact ⟨a, b⟩

lemma fib (X : RelCat) : IsFibrant X ↔
    ∀ {x y} (f : X.cat.Hom x y), X.W f ↔ IsIso f := by
  constructor
  · intro h x y f
    exact ⟨(sat X h).2 f, fun i => (sat X h).1 f ((isoRelMap (locFunctor X)).map_W i)⟩
  intro h P Q j hj f
  obtain ⟨G, ⟨i⟩, _⟩ := hj.2
  let F := liftF (R := P) f.toFunctor (fun w => (h _).1 (f.map_W w))
  obtain ⟨L, e⟩ := strict (hoMap j) hj.1 F (G.comp F) (whisk (Functor.id _) i F)
  refine ⟨⟨(locFunctor Q).comp L, fun w =>
    (h _).2 ((isoRelMap L).map_W ((unitRel Q).map_W w))⟩, relExt ?_⟩
  change (locFunctor P).comp ((hoMap j).comp L) = f.toFunctor
  rw [e]
  exact fac (R := P) _ _

def exampleCat : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp a b := a && b
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  comp_assoc f g k := by cases f <;> cases g <;> cases k <;> rfl

def exampleRel : RelCat where
  cat := exampleCat
  W _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

lemma counter : ∃ X : RelCat, IsSaturated X ∧ ¬ IsFibrant X := by
  refine ⟨exampleRel, fun _ _ => trivial, ?_⟩
  intro h
  obtain ⟨g, e, _⟩ := ((fib exampleRel).1 h (x := ()) (y := ()) false).1 trivial
  change (false && g) = true at e
  cases g <;> contradiction

end
end H

theorem OMA.solution : type_of% @OMA.S_mo_247609.main := by
  refine ⟨?_, H.unitW, H.fib, fun X h => (H.sat X h).1, H.counter⟩
  intro R C f
  let G := H.liftF (R := R) (C := C) f.toFunctor f.map_W
  have e : (locFunctor R).comp G = f.toFunctor := H.fac (R := R) _ _
  refine ⟨G, H.relExt e, ?_, H.transfer f G e⟩
  intro G' h
  exact H.uniq G' G ((congrArg RelFunctor.toFunctor h).trans e.symm)
