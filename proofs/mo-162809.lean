import OMAStatements.S_mo_162809
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Equiv.Set

namespace OMA.CylinderProof

open OMA.S_mo_162809

private theorem relativeExists (W : WaldhausenCat) (C : CylinderData W)
    {f f' : Arrow W.cat} (a : ArrowHom W.cat f f')
    (ha : W.Cof a.srcMap) (hb : W.Cof a.dstMap) :
    ∃ (Q : W.cat.Obj) (iA : W.cat.Hom f'.src Q) (iT : W.cat.Hom (C.T f) Q)
      (iB : W.cat.Hom f'.dst Q), IsRelCylPushout W C a iA iT iB ∧ W.Cof iT := by
  obtain ⟨P, u, v, hp, hv⟩ := W.pushout_exists a.srcMap (C.j1 f) ha
  obtain ⟨Q, iB, w, hq, hw⟩ := W.pushout_exists a.dstMap (W.cat.comp (C.j2 f) v) hb
  refine ⟨Q, W.cat.comp u w, W.cat.comp v w, iB, ⟨?_, ?_, ?_⟩, W.cof_comp hv hw⟩
  · rw [← W.cat.assoc, hp.1, W.cat.assoc]
  · rw [← W.cat.assoc, hq.1]
  · intro R x t y hx hy
    obtain ⟨s, hsx, hst, hs⟩ := hp.2 x t hx
    have hy' : W.cat.comp a.dstMap y = W.cat.comp (W.cat.comp (C.j2 f) v) s := by
      rw [W.cat.assoc, hst, hy]
    obtain ⟨k, hky, hks, hk⟩ := hq.2 y s hy'
    refine ⟨k, by rw [W.cat.assoc, hks, hsx], by rw [W.cat.assoc, hks, hst], hky, ?_⟩
    intro k' hx' ht' hy'
    apply hk k' hy'
    apply hs
    · rwa [← W.cat.assoc]
    · rwa [← W.cat.assoc]

private theorem gunnarImplies (W : WaldhausenCat) (C : CylinderData W)
    (h : IsGunnarCylinder W C) : IsWeibelCylinder W C := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨h₁, h₂, h₃, ?_, ?_⟩
  · intro f f' a ha hb
    obtain ⟨Q, iA, iT, iB, hq, hiT⟩ := relativeExists W C a ha hb
    obtain ⟨k, hA, hT, hB, _⟩ :=
      hq.2.2 (C.j1 f') (C.TMap a) (C.j2 f') (C.j1_nat a) (C.j2_nat a)
    rw [← hT]
    exact W.cof_comp hiT (W.cof_of_iso (h₄ a iA iT iB k hq hA hT hB))
  · intro f f' a Q iA iT iB k _ _ hq hA hT hB
    exact W.cof_of_iso (h₄ a iA iT iB k hq hA hT hB)

private structure Pointed where
  carrier : Set ℕ
  pt : carrier

private structure Map (A B : Pointed) where
  fn : A.carrier → B.carrier
  point : fn A.pt = B.pt

private theorem Map.ext {A B : Pointed} {f g : Map A B}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  simp only [Map.mk.injEq]
  exact funext h

private abbrev cat : SmallCat where
  Obj := Pointed
  Hom := Map
  id A := ⟨id, rfl⟩
  comp f g := ⟨g.fn ∘ f.fn, by rw [Function.comp_apply, f.point, g.point]⟩
  id_comp _ := Map.ext fun _ => rfl
  comp_id _ := Map.ext fun _ => rfl
  assoc _ _ _ := Map.ext fun _ => rfl

private theorem eval {A B : Pointed} {f g : Map A B} (h : f = g) (x : A.carrier) :
    f.fn x = g.fn x := congrArg (fun k : Map A B => k.fn x) h

private def const (A B : Pointed) : Map A B := ⟨fun _ => B.pt, rfl⟩

private theorem isoSurj {A B : Pointed} {f : Map A B} (h : IsIso cat f) :
    Function.Surjective f.fn := by
  obtain ⟨g, _, hg⟩ := h
  exact fun x => ⟨g.fn x, eval hg x⟩

private noncomputable def coding (X : Type) [Countable X] :
    X ≃ Set.range (Classical.choose (Countable.exists_injective_nat X)) :=
  Equiv.ofInjective _ (Classical.choose_spec (Countable.exists_injective_nat X))

private noncomputable def model {X : Type} [Countable X] (x : X) : Pointed :=
  ⟨_, coding X x⟩

private noncomputable def code {X : Type} [Countable X] (x : X) :
    X ≃ (model x).carrier := coding X

private theorem code_pt {X : Type} [Countable X] (x : X) :
    code x x = (model x).pt := rfl

private def zero : Pointed := ⟨{n | n = 0}, ⟨0, rfl⟩⟩

private theorem zero_eq (x : zero.carrier) : x = zero.pt := Subtype.ext x.property

private theorem fromZero_unique {A : Pointed} (f : Map zero A) : f = const zero A :=
  Map.ext fun x => (congrArg f.fn (zero_eq x)).trans f.point

private noncomputable def extend {Z X : Pointed} {U : Type} (f : Map Z X)
    (inside : Z.carrier → U) (outside : {x : X.carrier // x ∉ Set.range f.fn} → U)
    (x : X.carrier) : U := by
  classical
  exact if h : x ∈ Set.range f.fn then inside (Classical.choose h) else outside ⟨x, h⟩

private theorem extend_inside {Z X : Pointed} {U : Type} (f : Map Z X)
    (hf : Function.Injective f.fn) (inside : Z.carrier → U)
    (outside : {x : X.carrier // x ∉ Set.range f.fn} → U) (z : Z.carrier) :
    extend f inside outside (f.fn z) = inside z := by
  classical
  have h : f.fn z ∈ Set.range f.fn := ⟨z, rfl⟩
  rw [extend, dif_pos h, hf (Classical.choose_spec h)]

private theorem extend_outside {Z X : Pointed} {U : Type} (f : Map Z X)
    (inside : Z.carrier → U) (outside : {x : X.carrier // x ∉ Set.range f.fn} → U)
    (x : {x : X.carrier // x ∉ Set.range f.fn}) :
    extend f inside outside x.val = outside x := by
  classical
  rw [extend, dif_neg x.property]

private theorem pushout {Z X Y : Pointed} (f : Map Z X) (g : Map Z Y)
    (hf : Function.Injective f.fn) :
    ∃ (P : Pointed) (i : Map X P) (j : Map Y P),
      IsPushout cat f g i j ∧ Function.Injective j.fn := by
  classical
  let base : Y.carrier ⊕ {x : X.carrier // x ∉ Set.range f.fn} := Sum.inl Y.pt
  let P := model base
  let e := code base
  let inX := extend f (Sum.inl ∘ g.fn) Sum.inr
  have hinX (z : Z.carrier) : inX (f.fn z) = Sum.inl (g.fn z) :=
    extend_inside f hf _ _ z
  let i : Map X P := ⟨e ∘ inX, by
    change e (inX X.pt) = P.pt
    rw [← f.point, hinX, g.point]
    rfl⟩
  let j : Map Y P := ⟨e ∘ Sum.inl, rfl⟩
  refine ⟨P, i, j, ⟨Map.ext fun z => congrArg e (hinX z), ?_⟩,
    e.injective.comp Sum.inl_injective⟩
  intro Q u v huv
  let combine : Y.carrier ⊕ {x : X.carrier // x ∉ Set.range f.fn} → Q.carrier :=
    Sum.elim v.fn (fun x => u.fn x.val)
  let k : Map P Q := ⟨combine ∘ e.symm, by
    change combine (e.symm (e base)) = Q.pt
    rw [Equiv.symm_apply_apply]
    exact v.point⟩
  have kX (x : X.carrier) : k.fn (i.fn x) = u.fn x := by
    change combine (e.symm (e (inX x))) = u.fn x
    rw [Equiv.symm_apply_apply]
    by_cases hx : x ∈ Set.range f.fn
    · obtain ⟨z, rfl⟩ := hx
      rw [hinX]
      exact (eval huv z).symm
    · rw [show inX x = Sum.inr ⟨x, hx⟩ from extend_outside f _ _ ⟨x, hx⟩]
      rfl
  have kY (y : Y.carrier) : k.fn (j.fn y) = v.fn y := by
    change combine (e.symm (e (Sum.inl y))) = v.fn y
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨k, Map.ext kX, Map.ext kY, ?_⟩
  intro k' hi hj
  apply Map.ext
  intro p
  obtain ⟨x | x, rfl⟩ := e.surjective p
  · exact (eval hj x).trans (kY x).symm
  · have hx : i.fn x.val = e (Sum.inr x) := congrArg e (extend_outside f _ _ x)
    rw [← hx]
    exact (eval hi x.val).trans (kX x.val).symm

private abbrev W : WaldhausenCat where
  cat := cat
  zero := zero
  toZero A := const A zero
  fromZero A := const zero A
  toZero_unique f := Map.ext fun x => zero_eq (f.fn x)
  fromZero_unique := fromZero_unique
  Cof f := Function.Injective f.fn
  Weq _ := True
  cof_of_iso {A B} {f} hf := by
    obtain ⟨g, hg, _⟩ := hf
    intro x y h
    exact (eval hg x).symm.trans ((congrArg g.fn h).trans (eval hg y))
  cof_comp hf hg := hg.comp hf
  cof_fromZero _ := fun x y _ => (zero_eq x).trans (zero_eq y).symm
  weq_of_iso _ := trivial
  weq_comp _ _ := trivial
  pushout_exists := pushout
  gluing := by intros; trivial

private noncomputable def prod (A B : Pointed) : Pointed := model (A.pt, B.pt)

private noncomputable def pack (A B : Pointed) : A.carrier × B.carrier ≃ (prod A B).carrier :=
  code (A.pt, B.pt)

private noncomputable def mapProd {A B A' B' : Pointed} (f : Map A A') (g : Map B B') :
    Map (prod A B) (prod A' B') :=
  ⟨fun q => pack A' B' (f.fn ((pack A B).symm q).1, g.fn ((pack A B).symm q).2), by
    change pack A' B' (f.fn ((pack A B).symm (pack A B (A.pt, B.pt))).1,
      g.fn ((pack A B).symm (pack A B (A.pt, B.pt))).2) = pack A' B' (A'.pt, B'.pt)
    rw [Equiv.symm_apply_apply]
    change pack A' B' (f.fn A.pt, g.fn B.pt) = pack A' B' (A'.pt, B'.pt)
    rw [f.point, g.point]⟩

private theorem mapProd_pack {A B A' B' : Pointed} (f : Map A A') (g : Map B B')
    (x : A.carrier) (y : B.carrier) :
    (mapProd f g).fn (pack A B (x, y)) = pack A' B' (f.fn x, g.fn y) := by
  simp only [mapProd, Equiv.symm_apply_apply]

private noncomputable def graph {A B : Pointed} (f : Map A B) : Map A (prod A B) :=
  ⟨fun x => pack A B (x, f.fn x), by
    change pack A B (A.pt, f.fn A.pt) = pack A B (A.pt, B.pt)
    rw [f.point]⟩

private noncomputable def axis (A B : Pointed) : Map B (prod A B) :=
  ⟨fun y => pack A B (A.pt, y), rfl⟩

private noncomputable def pr (A B : Pointed) : Map (prod A B) B :=
  ⟨fun q => ((pack A B).symm q).2, by
    change ((pack A B).symm (pack A B (A.pt, B.pt))).2 = B.pt
    rw [Equiv.symm_apply_apply]⟩

private noncomputable abbrev C : CylinderData W where
  T f := prod f.src f.dst
  TMap a := mapProd a.srcMap a.dstMap
  TMap_id f := by
    apply Map.ext
    intro q
    obtain ⟨⟨x, y⟩, rfl⟩ := (pack f.src f.dst).surjective q
    rw [mapProd_pack]
    rfl
  TMap_comp {f g h} a b := by
    apply Map.ext
    intro q
    obtain ⟨⟨x, y⟩, rfl⟩ := (pack f.src f.dst).surjective q
    change (mapProd (cat.comp a.srcMap b.srcMap) (cat.comp a.dstMap b.dstMap)).fn
        (pack f.src f.dst (x, y)) =
      (mapProd b.srcMap b.dstMap).fn ((mapProd a.srcMap a.dstMap).fn (pack f.src f.dst (x, y)))
    simp only [mapProd_pack]
    rfl
  j1 f := graph f.mor
  j2 f := axis f.src f.dst
  p f := pr f.src f.dst
  p_j1 f := Map.ext fun x => by
    change ((pack f.src f.dst).symm (pack f.src f.dst (x, (show Map f.src f.dst from f.mor).fn x))).2 = _
    rw [Equiv.symm_apply_apply]
  p_j2 f := Map.ext fun y => by
    change ((pack f.src f.dst).symm (pack f.src f.dst (f.src.pt, y))).2 = y
    rw [Equiv.symm_apply_apply]
  j1_nat {f f'} a := Map.ext fun x => by
    change (graph f'.mor).fn ((show Map f.src f'.src from a.srcMap).fn x) =
      (mapProd a.srcMap a.dstMap).fn (pack f.src f.dst (x, (show Map f.src f.dst from f.mor).fn x))
    rw [mapProd_pack]
    exact congrArg (fun y => pack f'.src f'.dst ((show Map f.src f'.src from a.srcMap).fn x, y))
      (eval a.comm x).symm
  j2_nat {f f'} a := Map.ext fun y => by
    let s : Map f.src f'.src := a.srcMap
    let t : Map f.dst f'.dst := a.dstMap
    change pack f'.src f'.dst (f'.src.pt, t.fn y) =
      (mapProd s t).fn (pack f.src f.dst (f.src.pt, y))
    rw [mapProd_pack, s.point]
  p_nat {f f'} a := Map.ext fun q => by
    obtain ⟨⟨x, y⟩, rfl⟩ := (pack f.src f.dst).surjective q
    let t : Map f.dst f'.dst := a.dstMap
    change ((pack f'.src f'.dst).symm
      ((mapProd a.srcMap t).fn (pack f.src f.dst (x, y)))).2 =
      t.fn ((pack f.src f.dst).symm (pack f.src f.dst (x, y))).2
    rw [mapProd_pack, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  zero_iso A := Map.ext fun q => by
    obtain ⟨⟨x, y⟩, rfl⟩ := (pack zero A).surjective q
    change pack zero A (zero.pt, ((pack zero A).symm (pack zero A (x, y))).2) =
      pack zero A (x, y)
    rw [Equiv.symm_apply_apply, zero_eq x]

private def two : Pointed := ⟨{n | n ≤ 1}, ⟨0, Nat.zero_le 1⟩⟩

private def one : two.carrier := ⟨1, Nat.le_refl 1⟩

private theorem one_ne : one ≠ two.pt := by
  intro h
  have h' : (1 : ℕ) = 0 := congrArg Subtype.val h
  exact Nat.one_ne_zero h'

private theorem coverage {P : Pointed} (s : P.carrier → Prop) (hp : s P.pt)
    (hu : ∀ m : Map P two, (∀ x, s x → m.fn x = two.pt) → m = const P two) :
    ∀ x, s x := by
  classical
  intro x
  by_contra hx
  have h0 : P.pt ≠ x := fun e => hx (e ▸ hp)
  let m : Map P two := ⟨fun y => if y = x then one else two.pt, if_neg h0⟩
  have hm : m = const P two := hu m fun y hy => by
    change (if y = x then one else two.pt) = two.pt
    have hne : y ≠ x := by
      intro e
      subst y
      exact hx hy
    exact if_neg hne
  have hmx : m.fn x = one := if_pos rfl
  exact one_ne (hmx.symm.trans (eval hm x))

private theorem pushout_cover {Z X Y P : Pointed} {f : Map Z X} {g : Map Z Y}
    {i : Map X P} {j : Map Y P} (h : IsPushout cat f g i j) (p : P.carrier) :
    (∃ x, i.fn x = p) ∨ ∃ y, j.fn y = p := by
  apply coverage _ (Or.inl ⟨X.pt, i.point⟩) _ p
  intro m hm
  obtain ⟨k, _, _, hk⟩ := h.2 (const X two) (const Y two) rfl
  exact (hk m (Map.ext fun x => hm _ (Or.inl ⟨x, rfl⟩))
    (Map.ext fun y => hm _ (Or.inr ⟨y, rfl⟩))).trans (hk (const P two) rfl rfl).symm

private theorem relative_cover {f f' : Arrow cat} {a : ArrowHom cat f f'} {Q : Pointed}
    {i : Map f'.src Q} {j : Map (C.T f) Q} {l : Map f'.dst Q}
    (h : IsRelCylPushout W C a i j l) (q : Q.carrier) :
    (∃ t, j.fn t = q) ∨ (∃ x, i.fn x = q) ∨ ∃ y, l.fn y = q := by
  apply coverage _ (Or.inl ⟨_, j.point⟩) _ q
  intro m hm
  obtain ⟨k, _, _, _, hk⟩ := h.2.2 (const f'.src two) (const (C.T f) two)
    (const f'.dst two) rfl rfl
  exact (hk m (Map.ext fun x => hm _ (Or.inr (Or.inl ⟨x, rfl⟩)))
    (Map.ext fun t => hm _ (Or.inl ⟨t, rfl⟩))
    (Map.ext fun y => hm _ (Or.inr (Or.inr ⟨y, rfl⟩)))).trans
      (hk (const Q two) rfl rfl rfl).symm

private theorem relative_cover_outside {f f' : Arrow cat} (a : ArrowHom cat f f') {Q : Pointed}
    {i : Map f'.src Q} {j : Map (C.T f) Q} {l : Map f'.dst Q}
    (h : IsRelCylPushout W C a i j l) (q : Q.carrier) :
    (∃ t, j.fn t = q) ∨
    (∃ x, x ∉ Set.range (show Map f.src f'.src from a.srcMap).fn ∧ i.fn x = q) ∨
    ∃ y, y ∉ Set.range (show Map f.dst f'.dst from a.dstMap).fn ∧ l.fn y = q := by
  classical
  rcases relative_cover h q with ⟨t, ht⟩ | ⟨x, hx⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨t, ht⟩
  · by_cases hpre : x ∈ Set.range (show Map f.src f'.src from a.srcMap).fn
    · obtain ⟨z, rfl⟩ := hpre
      exact Or.inl ⟨_, (eval h.1 z).symm.trans hx⟩
    · exact Or.inr (Or.inl ⟨x, hpre, hx⟩)
  · by_cases hpre : y ∈ Set.range (show Map f.dst f'.dst from a.dstMap).fn
    · obtain ⟨z, rfl⟩ := hpre
      exact Or.inl ⟨_, (eval h.2.1 z).symm.trans hy⟩
    · exact Or.inr (Or.inr ⟨y, hpre, hy⟩)

private theorem wedge_inj {A B P : Pointed} (f : Map A B) (i : Map A P) (j : Map B P)
    (k : Map P (prod A B)) (h : IsPushout cat (const zero A) (const zero B) i j)
    (hi : cat.comp i k = graph f) (hj : cat.comp j k = axis A B) :
    Function.Injective k.fn := by
  have hA (x : A.carrier) : k.fn (i.fn x) = pack A B (x, f.fn x) := eval hi x
  have hB (y : B.carrier) : k.fn (j.fn y) = pack A B (A.pt, y) := eval hj y
  have mixed (x : A.carrier) (y : B.carrier) (e : k.fn (i.fn x) = k.fn (j.fn y)) :
      i.fn x = j.fn y := by
    rw [hA, hB] at e
    have ep := (pack A B).injective e
    have hx : x = A.pt := congrArg Prod.fst ep
    have hy : f.fn x = y := congrArg Prod.snd ep
    rw [hx, f.point] at hy
    rw [hx, ← hy, i.point, j.point]
  intro p q e
  rcases pushout_cover h p with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases pushout_cover h q with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · rw [hA, hA] at e
    exact congrArg i.fn (congrArg Prod.fst ((pack A B).injective e))
  · exact mixed x y' e
  · exact (mixed x' y e.symm).symm
  · rw [hB, hB] at e
    exact congrArg j.fn (congrArg Prod.snd ((pack A B).injective e))

private theorem mapProd_inj {A B A' B' : Pointed} {s : Map A A'} {t : Map B B'}
    (hs : Function.Injective s.fn) (ht : Function.Injective t.fn) :
    Function.Injective (mapProd s t).fn := by
  intro p q h
  obtain ⟨⟨x, y⟩, rfl⟩ := (pack A B).surjective p
  obtain ⟨⟨x', y'⟩, rfl⟩ := (pack A B).surjective q
  rw [mapProd_pack, mapProd_pack] at h
  have e := (pack A' B').injective h
  rw [hs (congrArg Prod.fst e), ht (congrArg Prod.snd e)]

private theorem relative_inj {f f' : Arrow cat} (a : ArrowHom cat f f') {Q : Pointed}
    (i : Map f'.src Q) (j : Map (C.T f) Q) (l : Map f'.dst Q)
    (k : Map Q (C.T f')) (ha : W.Cof a.srcMap) (hb : W.Cof a.dstMap)
    (h : IsRelCylPushout W C a i j l) (hi : cat.comp i k = C.j1 f')
    (hj : cat.comp j k = C.TMap a) (hl : cat.comp l k = C.j2 f') :
    Function.Injective k.fn := by
  let s : Map f.src f'.src := a.srcMap
  let t : Map f.dst f'.dst := a.dstMap
  let m : Map f'.src f'.dst := f'.mor
  let e := pack f'.src f'.dst
  have hA (x : f'.src.carrier) : k.fn (i.fn x) = e (x, m.fn x) := eval hi x
  have hB (y : f'.dst.carrier) : k.fn (l.fn y) = e (f'.src.pt, y) := eval hl y
  have hT (x : f.src.carrier) (y : f.dst.carrier) :
      k.fn (j.fn (pack f.src f.dst (x, y))) = e (s.fn x, t.fn y) :=
    (eval hj _).trans (mapProd_pack s t x y)
  have noTA (q : (C.T f).carrier) (x : f'.src.carrier)
      (hx : x ∉ Set.range s.fn) : k.fn (j.fn q) ≠ k.fn (i.fn x) := by
    obtain ⟨⟨u, v⟩, rfl⟩ := (pack f.src f.dst).surjective q
    intro he
    rw [hT, hA] at he
    exact hx ⟨u, congrArg Prod.fst (e.injective he)⟩
  have noTB (q : (C.T f).carrier) (y : f'.dst.carrier)
      (hy : y ∉ Set.range t.fn) : k.fn (j.fn q) ≠ k.fn (l.fn y) := by
    obtain ⟨⟨u, v⟩, rfl⟩ := (pack f.src f.dst).surjective q
    intro he
    rw [hT, hB] at he
    exact hy ⟨v, congrArg Prod.snd (e.injective he)⟩
  have noAB (x : f'.src.carrier) (y : f'.dst.carrier)
      (hx : x ∉ Set.range s.fn) : k.fn (i.fn x) ≠ k.fn (l.fn y) := by
    intro he
    rw [hA, hB] at he
    exact hx ⟨f.src.pt, s.point.trans (congrArg Prod.fst (e.injective he)).symm⟩
  intro p q he
  rcases relative_cover_outside a h p with ⟨u, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    rcases relative_cover_outside a h q with ⟨v, rfl⟩ | ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
  · exact congrArg j.fn (mapProd_inj ha hb ((eval hj u).symm.trans (he.trans (eval hj v))))
  · exact (noTA u x' hx' he).elim
  · exact (noTB u y' hy' he).elim
  · exact (noTA v x hx he.symm).elim
  · rw [hA, hA] at he
    exact congrArg i.fn (congrArg Prod.fst (e.injective he))
  · exact (noAB x y' hx he).elim
  · exact (noTB v y hy he.symm).elim
  · exact (noAB x' y hx' he.symm).elim
  · rw [hB, hB] at he
    exact congrArg l.fn (congrArg Prod.snd (e.injective he))

private theorem weibel : IsWeibelCylinder W C := by
  refine ⟨?_, fun _ => trivial, fun _ _ _ => trivial, ?_, ?_⟩
  · intro f P i j k h hi hj
    exact wedge_inj f.mor i j k h hi hj
  · intro f f' a ha hb
    exact mapProd_inj ha hb
  · intro f f' a Q i j l k ha hb h hi hj hl
    exact relative_inj a i j l k ha hb h hi hj hl

private def zeroArrow (A B : Pointed) : Arrow cat := ⟨A, B, const A B⟩

private def zeroSquare {A B D E : Pointed} (s : Map A D) (t : Map B E) :
    ArrowHom cat (zeroArrow A B) (zeroArrow D E) :=
  ⟨s, t, Map.ext fun _ => t.point⟩

private noncomputable def missing : (prod two two).carrier := pack two two (one, one)

private theorem no_first {A B : Pointed} (t : Map B two) (q : (prod A B).carrier) :
    (mapProd (const A two) t).fn q ≠ missing := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (pack A B).surjective q
  rw [mapProd_pack]
  intro h
  exact one_ne (congrArg Prod.fst ((pack two two).injective h)).symm

private theorem no_second {A B : Pointed} (s : Map A two) (q : (prod A B).carrier) :
    (mapProd s (const B two)).fn q ≠ missing := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (pack A B).surjective q
  rw [mapProd_pack]
  intro h
  exact one_ne (congrArg Prod.snd ((pack two two).injective h)).symm

private theorem notGunnar : ¬ IsGunnarCylinder W C := by
  intro h
  let a := zeroSquare (const zero two) (const zero two)
  have hc : W.Cof (const zero two) := W.cof_fromZero two
  obtain ⟨Q, i, j, l, hp, _⟩ := relativeExists W C a hc hc
  obtain ⟨k, hi, hj, hl, _⟩ := hp.2.2 _ _ _ (C.j1_nat a) (C.j2_nat a)
  obtain ⟨q, hq⟩ := isoSurj (h.2.2.2 a i j l k hp hi hj hl) missing
  rcases relative_cover hp q with ⟨v, rfl⟩ | ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact no_first (const zero two) v ((eval hj v).symm.trans hq)
  · have eq : pack two two (x, two.pt) = missing := (eval hi x).symm.trans hq
    exact one_ne (congrArg Prod.snd ((pack two two).injective eq)).symm
  · have eq : pack two two (two.pt, y) = missing := (eval hl y).symm.trans hq
    exact one_ne (congrArg Prod.fst ((pack two two).injective eq)).symm

private theorem left_pushout (A : Pointed) :
    IsPushout cat (const zero A) (cat.id zero) (cat.id A) (const zero A) := by
  refine ⟨rfl, ?_⟩
  intro Q u v _
  refine ⟨u, cat.id_comp u, (fromZero_unique _).trans (fromZero_unique v).symm, ?_⟩
  intro u' h _
  exact (cat.id_comp u').symm.trans h

private theorem right_pushout (A : Pointed) :
    IsPushout cat (cat.id zero) (const zero A) (const zero A) (cat.id A) := by
  refine ⟨rfl, ?_⟩
  intro Q u v _
  refine ⟨v, (fromZero_unique _).trans (fromZero_unique u).symm, cat.id_comp v, ?_⟩
  intro v' _ h
  exact (cat.id_comp v').symm.trans h

private theorem notWaldhausen : ¬ IsWaldhausenCylinder W C := by
  intro h
  let a := zeroSquare (const zero two) (cat.id zero)
  let b := zeroSquare (cat.id zero) (const zero two)
  let c := zeroSquare (cat.id two) (const zero two)
  let d := zeroSquare (const zero two) (cat.id two)
  have hc : W.Cof (const zero two) := W.cof_fromZero two
  have hz : W.Cof (cat.id zero) := fun _ _ e => e
  have hp := h.2.2.2.2.2 a b c d hc hz (left_pushout two) (right_pushout two)
  rcases pushout_cover hp missing with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact no_second (cat.id two) x hx
  · exact no_first (cat.id two) y hy

end OMA.CylinderProof

theorem OMA.solution : type_of% @OMA.S_mo_162809.main := by
  open OMA.CylinderProof in
  exact ⟨gunnarImplies,
    fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    ⟨W, C, weibel, notGunnar, notWaldhausen⟩⟩
