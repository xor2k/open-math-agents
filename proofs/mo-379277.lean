import OMAStatements.S_mo_379277

open OMA.S_mo_379277

namespace OMA.Mo379277

universe u v

private theorem isoOfEq {C : Groupoid.{u}} {x y : C.Obj}
    (h : Quot.mk (IsoRel C) x = Quot.mk (IsoRel C) y) : IsoRel C x y := by
  let s : Setoid C.Obj :=
    { r := IsoRel C
      iseqv := ⟨fun x => ⟨C.id x⟩, fun ⟨f⟩ => ⟨C.inv f⟩,
        fun ⟨f⟩ ⟨g⟩ => ⟨C.comp f g⟩⟩ }
  exact @Quotient.exact _ s _ _ h

private theorem criterion {C : Groupoid.{u}} {D : Groupoid.{v}} (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔ (Bijective (pi0Map F) ∧
      ∀ x : C.Obj, Bijective (fun (h : C.Hom x x) => F.map h)) := by
  constructor
  · intro ⟨full, ess⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b
      induction a using Quot.inductionOn with
      | _ x =>
        induction b using Quot.inductionOn with
        | _ y =>
          intro h
          obtain ⟨g⟩ := isoOfEq (C := D) h
          obtain ⟨f, _, _⟩ := full x y g
          exact Quot.sound ⟨f⟩
    · intro b
      induction b using Quot.inductionOn with
      | _ y =>
        obtain ⟨x, ⟨g⟩⟩ := ess y
        exact ⟨Quot.mk _ x, Quot.sound ⟨g⟩⟩
    · intro x
      constructor
      · intro a b h
        obtain ⟨f, _, unique⟩ := full x x (F.map b)
        exact (unique a h).trans (unique b rfl).symm
      · intro g
        obtain ⟨f, hf, _⟩ := full x x g
        exact ⟨f, hf⟩
  · intro ⟨⟨inj, surj⟩, aut⟩
    constructor
    · intro x y g
      have h : pi0Map F (Quot.mk _ x) = pi0Map F (Quot.mk _ y) :=
        Quot.sound ⟨g⟩
      obtain ⟨p⟩ := isoOfEq (C := C) (inj _ _ h)
      have hp : D.comp (F.map (C.inv p)) (F.map p) = D.id (F.obj y) := by
        rw [← F.map_comp, C.inv_comp, F.map_id]
      obtain ⟨a, ha⟩ := (aut x).2 (D.comp g (F.map (C.inv p)))
      change F.map a = D.comp g (F.map (C.inv p)) at ha
      have hf : F.map (C.comp a p) = g := by
        rw [F.map_comp, ha, D.comp_assoc, hp, D.comp_id]
      refine ⟨C.comp a p, hf, ?_⟩
      intro f' hf'
      have eq : C.comp f' (C.inv p) = a := by
        apply (aut x).1
        change F.map (C.comp f' (C.inv p)) = F.map a
        rw [F.map_comp, hf', ha]
      have h' := congrArg (fun k : C.Hom x x => C.comp k p) eq
      rwa [C.comp_assoc, C.inv_comp, C.comp_id] at h'
    · intro y
      obtain ⟨a, ha⟩ := surj (Quot.mk _ y)
      cases a using Quot.inductionOn with
      | _ x => exact ⟨x, isoOfEq (C := D) ha⟩

private theorem classHom_ext {G : Grp.{u}} {M : Groupoid.{u}}
    {f f' : ClassifyingFun G M} {a b : ClassifyingHom f f'}
    (h : ∀ x, a.atObj x = b.atObj x) : a = b := by
  cases a
  cases b
  congr
  exact funext h

private theorem bunHom_ext {G : Grp.{u}} {M : Groupoid.{u}}
    {P Q : PBun G M} {a b : PBunHom P Q}
    (h : ∀ x p, a.map x p = b.map x p) : a = b := by
  cases a
  cases b
  congr
  exact funext fun x => funext (h x)

private theorem bunIso_ext {G : Grp.{u}} {M : Groupoid.{u}}
    {P Q : PBun G M} {a b : PBunIso P Q}
    (h : ∀ x p, a.toFun.map x p = b.toFun.map x p) : a = b := by
  have ht : a.toFun = b.toFun := bunHom_ext h
  have hi : a.invFun = b.invFun := bunHom_ext (fun x q => by
    calc
      a.invFun.map x q = a.invFun.map x (b.toFun.map x (b.invFun.map x q)) :=
        congrArg (a.invFun.map x) (b.right_inv x q).symm
      _ = a.invFun.map x (a.toFun.map x (b.invFun.map x q)) :=
        congrArg (a.invFun.map x) (h x (b.invFun.map x q)).symm
      _ = b.invFun.map x q := a.left_inv x _)
  cases a
  cases b
  cases ht
  cases hi
  rfl

private theorem pullHom {G : Grp.{u}} {M : Groupoid.{u}} (f f' : ClassifyingFun G M) :
    Bijective (fun (a : (MapGrpoid G M).Hom f f') => (pullbackFunctor G M).map a) := by
  constructor
  · intro a b h
    apply classHom_ext
    intro x
    have e := congrArg (fun k : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f') =>
      k.down.toFun.map x G.one) h
    change G.mul (a.atObj x) G.one = G.mul (b.atObj x) G.one at e
    simpa only [G.mul_one] using e
  · intro b
    have hb (x : M.Obj) (p : G.Carrier) :
        b.down.toFun.map x p = G.mul (b.down.toFun.map x G.one) p := by
      have e := b.down.toFun.equivar x G.one p
      change b.down.toFun.map x (G.mul G.one p) = _ at e
      rwa [G.one_mul] at e
    let a : ClassifyingHom f f' :=
      { atObj := fun x => b.down.toFun.map x G.one
        nat := fun {x y} g => by
          have e := b.down.toFun.comm_trans g G.one
          change b.down.toFun.map y (G.mul (f.map g) G.one) =
            G.mul (f'.map g) (b.down.toFun.map x G.one) at e
          rwa [G.mul_one, hb] at e }
    refine ⟨a, ?_⟩
    apply congrArg ULift.up
    apply bunIso_ext
    exact fun x p => (hb x p).symm

private theorem pullEss {G : Grp.{u}} {M : Groupoid.{u}} (P : PBun G M) :
    ∃ f : ClassifyingFun G M, Nonempty ((PBunGrpoid G M).Hom (pullbackPBun f) P) := by
  let s (x : M.Obj) : (P.fiber x).Carrier := Classical.choice (P.fiber x).nonempty
  let act (x : M.Obj) := (P.fiber x).act (s x)
  let coord (x : M.Obj) (p : (P.fiber x).Carrier) : G.Carrier :=
    Classical.choose ((P.fiber x).free_trans (s x) p)
  have act_coord (x : M.Obj) (p : (P.fiber x).Carrier) : act x (coord x p) = p :=
    (Classical.choose_spec ((P.fiber x).free_trans (s x) p)).1
  have coord_eq (x : M.Obj) (p : (P.fiber x).Carrier) (g : G.Carrier)
      (h : act x g = p) : coord x p = g :=
    ((Classical.choose_spec ((P.fiber x).free_trans (s x) p)).2 g h).symm
  have coord_act (x : M.Obj) (g : G.Carrier) : coord x (act x g) = g :=
    coord_eq x _ g rfl
  have act_one (x : M.Obj) : act x G.one = s x := (P.fiber x).act_one (s x)
  have act_mul (x : M.Obj) (g h : G.Carrier) :
      (P.fiber x).act (act x g) h = act x (G.mul g h) :=
    (P.fiber x).act_mul (s x) g h
  have coord_mul (x : M.Obj) (p : (P.fiber x).Carrier) (g : G.Carrier) :
      coord x ((P.fiber x).act p g) = G.mul (coord x p) g := by
    apply coord_eq
    rw [← act_mul, act_coord]
  let f : ClassifyingFun G M :=
    { map := fun {x y} γ => coord y (P.trans γ (s x))
      map_id := fun x => by
        rw [P.trans_id]
        exact coord_eq x _ G.one (act_one x)
      map_comp := fun {x y z} γ δ => by
        rw [P.trans_comp]
        calc
          coord z (P.trans δ (P.trans γ (s x))) =
              coord z (P.trans δ (act y (coord y (P.trans γ (s x))))) :=
            congrArg (fun p => coord z (P.trans δ p)) (act_coord y _).symm
          _ = _ := by
            change coord z (P.trans δ ((P.fiber y).act (s y) _)) = _
            rw [P.trans_act, coord_mul] }
  have trans_act' {x y : M.Obj} (γ : M.Hom x y) (g : G.Carrier) :
      P.trans γ (act x g) = act y (G.mul (f.map γ) g) := by
    change P.trans γ ((P.fiber x).act (s x) g) = _
    rw [P.trans_act, ← act_mul]
    change (P.fiber y).act (P.trans γ (s x)) g =
      (P.fiber y).act (act y (coord y (P.trans γ (s x)))) g
    rw [act_coord]
  refine ⟨f, ⟨ULift.up ?_⟩⟩
  exact
    { toFun :=
        { map := act
          equivar := fun x g h => (act_mul x g h).symm
          comm_trans := fun γ g => (trans_act' γ g).symm }
      invFun :=
        { map := coord
          equivar := coord_mul
          comm_trans := fun {x y} γ p => by
            change coord y (P.trans γ p) = G.mul (f.map γ) (coord x p)
            calc
              coord y (P.trans γ p) =
                  coord y (P.trans γ (act x (coord x p))) := by rw [act_coord]
              _ = _ := by rw [trans_act', coord_act] }
      left_inv := coord_act
      right_inv := act_coord }

private theorem pullEquiv (G : Grp.{u}) (M : Groupoid.{u}) :
    IsEquivFunctor (pullbackFunctor G M) := by
  constructor
  · intro f f' b
    obtain ⟨a, ha⟩ := (pullHom f f').2 b
    exact ⟨a, ha, fun a' ha' => (pullHom f f').1 a' a (ha'.trans ha.symm)⟩
  · exact pullEss

private theorem cancelRight {G : Grp.{u}} {a b k : G.Carrier}
    (h : G.mul a k = G.mul b k) : a = b := by
  have e := congrArg (fun z => G.mul z (G.inv k)) h
  simpa only [G.mul_assoc, G.mul_inv_cancel, G.mul_one] using e

private def centralEval {G : Grp.{u}} {M : Groupoid.{u}} {f : ClassifyingFun G M}
    (o : M.Obj) (a : ClassifyingHom f f) : MonodromyCentralizer f o :=
  ⟨a.atObj o, fun γ => a.nat γ⟩

private theorem centralEval_bij {G : Grp.{u}} {M : Groupoid.{u}} (o : M.Obj)
    (conn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    Bijective (fun (a : ClassifyingHom f f) => centralEval o a) := by
  let p (x : M.Obj) := Classical.choice (conn o x)
  constructor
  · intro a b h
    have e : a.atObj o = b.atObj o := congrArg Subtype.val h
    apply classHom_ext
    intro x
    apply cancelRight (k := f.map (p x))
    rw [a.nat (p x), b.nat (p x), e]
  · intro g
    let a (x : M.Obj) :=
      G.mul (G.mul (f.map (p x)) g.val) (f.map (M.inv (p x)))
    have ha (x : M.Obj) :
        G.mul (a x) (f.map (p x)) = G.mul (f.map (p x)) g.val := by
      have h' : G.mul (f.map (M.inv (p x))) (f.map (p x)) = G.one := by
        rw [← f.map_comp, M.comp_inv, f.map_id]
      change G.mul (G.mul (G.mul (f.map (p x)) g.val) (f.map (M.inv (p x))))
        (f.map (p x)) = _
      rw [G.mul_assoc, h', G.mul_one]
    let η : ClassifyingHom f f :=
      { atObj := a
        nat := fun {x y} γ => by
          let l := M.comp (M.comp (p x) γ) (M.inv (p y))
          have h : G.mul (f.map (p y)) (f.map l) = G.mul (f.map γ) (f.map (p x)) := by
            rw [← f.map_comp, ← f.map_comp]
            change f.map (M.comp (M.comp (M.comp (p x) γ) (M.inv (p y))) (p y)) =
              f.map (M.comp (p x) γ)
            rw [M.comp_assoc (M.comp (p x) γ), M.inv_comp, M.comp_id]
          apply cancelRight (k := f.map (p x))
          calc
            G.mul (G.mul (a y) (f.map γ)) (f.map (p x)) =
                G.mul (a y) (G.mul (f.map (p y)) (f.map l)) := by
              rw [G.mul_assoc, h]
            _ = G.mul (G.mul (f.map (p y)) g.val) (f.map l) := by
              rw [← G.mul_assoc, ha]
            _ = G.mul (G.mul (f.map (p y)) (f.map l)) g.val := by
              rw [G.mul_assoc, g.property l, ← G.mul_assoc]
            _ = G.mul (G.mul (f.map γ) (f.map (p x))) g.val := by rw [h]
            _ = G.mul (G.mul (f.map γ) (a x)) (f.map (p x)) := by
              rw [G.mul_assoc, G.mul_assoc, ha] }
    refine ⟨η, Subtype.ext ?_⟩
    change a o = g.val
    apply cancelRight (k := f.map (p o))
    exact (ha o).trans (g.property (p o)).symm

private theorem centralizer (G : Grp.{u}) (M : Groupoid.{u}) (o : M.Obj)
    (conn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) →
        MonodromyCentralizer f o, Bijective e := by
  let pre (b : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f)) :
      ClassifyingHom f f := Classical.choose ((pullHom f f).2 b)
  have hp (b : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f)) :
      (pullbackFunctor G M).map (pre b) = b := Classical.choose_spec ((pullHom f f).2 b)
  refine ⟨fun b => centralEval o (pre b), ?_, ?_⟩
  · intro b b' h
    have e : pre b = pre b' := (centralEval_bij o conn f).1 _ _ h
    exact (hp b).symm.trans ((congrArg (fun a => (pullbackFunctor G M).map a) e).trans (hp b'))
  · intro g
    obtain ⟨a, ha⟩ := (centralEval_bij o conn f).2 g
    let b := (pullbackFunctor G M).map a
    have e : pre b = a := (pullHom f f).1 _ _ (hp b)
    exact ⟨b, (congrArg (centralEval o) e).trans ha⟩

end OMA.Mo379277

theorem OMA.solution : type_of% @OMA.S_mo_379277.main :=
  ⟨fun _ _ F => OMA.Mo379277.criterion F, OMA.Mo379277.pullEquiv,
    OMA.Mo379277.centralizer⟩
