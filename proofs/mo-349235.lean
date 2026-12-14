import OMAStatements.S_mo_349235

open OMA.S_mo_349235

namespace QuotientLimit

variable {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
  {S : ∀ P : C.Obj, GAction C G P → C.Hom P T → Prop}
  {P Q R : GTorsor S} {D : GDiagram I C G}

lemma cancelLeft {X Y Z : C.Obj} {f : C.Hom X Y} (e : Inv f)
    {g h : C.Hom Y Z} (w : C.comp f g = C.comp f h) : g = h := by
  have t := congrArg (fun a => C.comp e.inv a) w
  simpa only [← C.assoc, e.inv_hom, C.id_comp] using t

def reverseIso (e : TorsorIso P Q) : TorsorIso Q P where
  hom := e.inv.inv
  inv := ⟨e.hom, e.inv.inv_hom, e.inv.hom_inv⟩
  over := by rw [← e.over, ← C.assoc, e.inv.inv_hom, C.id_comp]
  equiv := by
    intro U g x
    have h := e.equiv g (C.comp x e.inv.inv)
    rw [C.assoc, e.inv.inv_hom, C.comp_id] at h
    rw [← h, C.assoc, e.inv.hom_inv, C.comp_id]

def chain (e : TorsorIso P Q) (d : TorsorIso Q R) : TorsorIso P R where
  hom := C.comp e.hom d.hom
  inv := {
    inv := C.comp d.inv.inv e.inv.inv
    hom_inv := by
      rw [C.assoc, ← C.assoc d.hom, d.inv.hom_inv, C.id_comp, e.inv.hom_inv]
    inv_hom := by
      rw [C.assoc, ← C.assoc e.inv.inv, e.inv.inv_hom, C.id_comp, d.inv.inv_hom]
  }
  over := by rw [C.assoc, d.over, e.over]
  equiv := by
    intro U g x
    rw [← C.assoc, e.equiv, d.equiv, C.assoc]

lemma parallel (H : IsCofiltered I) (Y : TwoLimObj S D)
    {i j : I.Obj} (u v : I.Hom i j) : (Y.trans u).hom = (Y.trans v).hom := by
  obtain ⟨k, w, hw⟩ := H.equalize u v
  apply cancelLeft (Y.trans w).inv
  rw [← Y.trans_comp, ← Y.trans_comp, hw]

lemma transport (H : IsCofiltered I) (Y : TwoLimObj S D) (b i : I.Obj) :
    ∃ e : TorsorIso (Y.obj b).torsor (Y.obj i).torsor,
      ∀ (k : I.Obj) (u : I.Hom k b) (v : I.Hom k i),
        C.comp (Y.trans u).hom e.hom = (Y.trans v).hom := by
  obtain ⟨l, ⟨p⟩, ⟨q⟩⟩ := H.span b i
  refine ⟨chain (reverseIso (Y.trans p)) (Y.trans q), ?_⟩
  intro k u v
  obtain ⟨m, ⟨s⟩, ⟨t⟩⟩ := H.span k l
  apply cancelLeft (Y.trans s).inv
  change C.comp _ (C.comp _ (C.comp (Y.trans p).inv.inv (Y.trans q).hom)) = _
  rw [← C.assoc, ← Y.trans_comp, parallel H Y (I.comp s u) (I.comp t p),
    Y.trans_comp, C.assoc, ← C.assoc (Y.trans p).hom, (Y.trans p).inv.hom_inv,
    C.id_comp, ← Y.trans_comp, ← Y.trans_comp]
  exact parallel H Y _ _

lemma descend (H : IsCofiltered I) (L : LimitCone D) (a : GAction C G L.pt)
    (hp : ∀ i, IsEquivariant a (D.act i) (L.proj i)) (Y : TwoLimObj S D) :
    ∃ A : QuotObj S a, Nonempty (TwoLimHom (phiObj L a hp A) Y) := by
  obtain ⟨b⟩ := H.nonempty
  obtain ⟨e, he⟩ := Classical.axiomOfChoice (transport H Y b)
  have compat : ∀ {i j : I.Obj} (u : I.Hom i j),
      C.comp (e i).hom (Y.trans u).hom = (e j).hom := by
    intro i j u
    obtain ⟨k, ⟨p⟩, ⟨q⟩⟩ := H.span b i
    apply cancelLeft (Y.trans p).inv
    rw [← C.assoc, he i k p q, ← Y.trans_comp, he j k p (I.comp q u)]
  let c := fun i => C.comp (e i).hom (Y.obj i).map
  have hc : ∀ {i j : I.Obj} (u : I.Hom i j), C.comp (c i) (D.map u) = c j := by
    intro i j u
    unfold c
    rw [C.assoc, ← Y.trans_map, ← C.assoc, compat]
  have eqv : IsEquivariant (Y.obj b).torsor.act a (L.lift c hc) := by
    intro U g x
    apply L.lift_unique
    intro i
    rw [C.assoc, L.lift_proj, hp, C.assoc, L.lift_proj]
    unfold c
    rw [← C.assoc, (e i).equiv, (Y.obj i).map_equiv, C.assoc]
  let A : QuotObj S a := ⟨(Y.obj b).torsor, L.lift c hc, eqv⟩
  refine ⟨A, ⟨⟨fun i => ⟨e i, (L.lift_proj c hc i).symm⟩, ?_⟩⟩⟩
  intro i j u
  change C.comp (e i).hom (Y.trans u).hom = C.comp (C.id _) (e j).hom
  rw [C.id_comp, compat]

def identityIso (P : GTorsor S) : TorsorIso P P where
  hom := C.id P.P
  inv := ⟨C.id P.P, C.id_comp _, C.id_comp _⟩
  over := C.id_comp _
  equiv := by
    intro U g x
    rw [C.comp_id, C.comp_id]

def pairObj {E : GDiagram boolCat C G} (F : ∀ i : Bool, QuotObj S (E.act i)) :
    TwoLimObj S E where
  obj := F
  trans := fun {i j} u => by
    obtain ⟨rfl⟩ := u
    exact identityIso _
  trans_map := by
    intro i j u
    obtain ⟨rfl⟩ := u
    change C.comp (C.id _) (F i).map = C.comp (F i).map (E.map (boolCat.id i))
    rw [E.map_id, C.id_comp, C.comp_id]
  trans_id := fun _ => rfl
  trans_comp := by
    intro i j k u v
    obtain ⟨rfl⟩ := u
    obtain ⟨rfl⟩ := v
    exact (C.id_comp (C.id _)).symm

end QuotientLimit

open QuotientLimit

theorem OMA.solution : type_of% @OMA.S_mo_349235.main := by
  constructor
  · intro I C G D L H
    let act : ∀ {U : C.Obj}, G.val U → C.Hom U L.pt → C.Hom U L.pt :=
      fun g x => L.lift (fun i => (D.act i).act g (C.comp x (L.proj i))) (by
        intro i j u
        rw [D.map_equiv, C.assoc, L.comm])
    have proj : ∀ {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) (i : I.Obj),
        C.comp (act g x) (L.proj i) = (D.act i).act g (C.comp x (L.proj i)) :=
      fun _ _ _ => L.lift_proj _ _ _
    let a : GAction C G L.pt := {
      act := act
      act_one := by
        intro U x
        apply L.lift_unique
        intro i
        rw [proj, (D.act i).act_one]
      act_mul := by
        intro U g h x
        apply L.lift_unique
        intro i
        rw [proj, proj, proj, (D.act i).act_mul]
      act_nat := by
        intro V U u g x
        apply L.lift_unique
        intro i
        rw [C.assoc, proj, proj, (D.act i).act_nat, C.assoc]
    }
    have hp : ∀ i, IsEquivariant a (D.act i) (L.proj i) :=
      fun i {_} g x => proj g x i
    refine ⟨a, hp, ?_, ?_⟩
    · intro a' hp' U g x
      apply L.lift_unique
      intro i
      rw [hp, hp']
    intro T S
    obtain ⟨b⟩ := H.nonempty
    refine ⟨fun _ _ _ _ h => h b, ?_, descend H L a hp⟩
    intro A B β
    let e : I.Obj → TorsorIso A.torsor B.torsor := fun i => (β.comp i).iso
    have same : ∀ {i j : I.Obj}, I.Hom i j → (e i).hom = (e j).hom := by
      intro i j u
      have h := β.compat u
      change C.comp (e i).hom (C.id _) = C.comp (C.id _) (e j).hom at h
      rwa [C.comp_id, C.id_comp] at h
    have fixed : ∀ i, (e b).hom = (e i).hom := by
      intro i
      obtain ⟨k, ⟨p⟩, ⟨q⟩⟩ := H.span b i
      exact (same p).symm.trans (same q)
    refine ⟨⟨e b, ?_⟩, fixed⟩
    apply L.lift_unique
    intro i
    rw [C.assoc, fixed i]
    exact (β.comp i).comm
  · intro C G D L a hp T S A₀ A₁ h
    let F : ∀ i : Bool, QuotObj S (D.act i)
      | false => A₀
      | true => A₁
    refine ⟨pairObj (E := D) F, ?_⟩
    rintro A ⟨β⟩
    exact h ⟨chain (reverseIso (β.comp false).iso) (β.comp true).iso⟩
