import OMAStatements.S_mo_336912

namespace OMA.P_mo_336912

open OMA.S_mo_336912 CategoryTheory Limits Opposite

variable {C : Type 1} [Category.{0} C]

lemma prod_ext {X : Type 1} [Category.{0} X] {w t x : X} {a : w ⟶ t} {b : w ⟶ x} (h : IsProduct a b) {z : X} {l m : z ⟶ w}
    (h1 : l ≫ a = m ≫ a) (h2 : l ≫ b = m ≫ b) : l = m :=
  (h z (m ≫ a) (m ≫ b)).unique ⟨h1, h2⟩ ⟨rfl, rfl⟩

theorem extends_of_local {cov : MorphismProperty C} (hiso : ∀ (U V : C) (f : U ⟶ V), IsIso f → cov f) {Q : C → Prop}
    (hQ : IsLocal cov Q) : ExtendsToStacks cov Q := by
  intro X _ p _ x y hx hy
  obtain ⟨c, c1, c2, hc, h1⟩ := hx y
  obtain ⟨d, d1, d2, hd, h2⟩ := hy x
  obtain ⟨u, ⟨u1, u2⟩, -⟩ := hd c c2 c1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := hc d d2 d1
  let e : c ≅ d :=
    { hom := u
      inv := v
      hom_inv_id := prod_ext hc (by rw [Category.assoc, v1, u2, Category.id_comp])
        (by rw [Category.assoc, v2, u1, Category.id_comp])
      inv_hom_id := prod_ext hd (by rw [Category.assoc, u1, v2, Category.id_comp])
        (by rw [Category.assoc, u2, v1, Category.id_comp]) }
  have a1 : Q (p.obj c) ↔ Q (p.obj y) := hQ _ _ _ h1
  have a2 : Q (p.obj d) ↔ Q (p.obj x) := hQ _ _ _ h2
  have a3 : Q (p.obj c) ↔ Q (p.obj d) := hQ _ _ (p.map e.hom) (hiso _ _ _ (p.mapIso e).isIso_hom)
  exact a2.symm.trans (a3.symm.trans a1)

lemma over_fibred (T : C) : IsFibredInGroupoids (Over.forget T) where
  lift x U f := ⟨Over.mk (f ≫ x.hom), Over.homMk f rfl, Iso.refl _, (Category.id_comp f).symm⟩
  cartesian x y z g h k hk := by
    let k' : z.left ⟶ y.left := k
    have hk' : k' ≫ g.left = h.left := hk
    have hw : k' ≫ y.hom = z.hom :=
      (congrArg (fun m => k' ≫ m) (Over.w g).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ x.hom) hk').trans (Over.w h)))
    refine ⟨Over.homMk k' hw, ⟨rfl, ?_⟩, ?_⟩
    · exact Over.OverMorphism.ext hk'
    · rintro l ⟨hl, -⟩
      exact Over.OverMorphism.ext hl

lemma over_atlas [HasPullbacks C] {cov : MorphismProperty C} (hbc : cov.IsStableUnderBaseChange) {W T : C} (f : W ⟶ T)
    (hf : cov f) : IsAtlas (Over.forget T) cov (Over.mk f) := by
  intro t
  refine ⟨Over.mk (pullback.fst t.hom f ≫ t.hom), Over.homMk (pullback.fst t.hom f) rfl,
    Over.homMk (pullback.snd t.hom f) pullback.condition.symm, ?_, ?_⟩
  · intro z g h
    have hw : g.left ≫ t.hom = h.left ≫ f := (Over.w g).trans (Over.w h).symm
    have hl : pullback.lift g.left h.left hw ≫ pullback.fst t.hom f ≫ t.hom = z.hom := by
      rw [← Category.assoc, pullback.lift_fst]
      exact Over.w g
    refine ⟨Over.homMk (pullback.lift g.left h.left hw) hl, ⟨?_, ?_⟩, ?_⟩
    · exact Over.OverMorphism.ext (pullback.lift_fst g.left h.left hw)
    · exact Over.OverMorphism.ext (pullback.lift_snd g.left h.left hw)
    · rintro m ⟨h1, h2⟩
      refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
      · exact (congrArg (fun q => q.left) h1).trans (pullback.lift_fst g.left h.left hw).symm
      · exact (congrArg (fun q => q.left) h2).trans (pullback.lift_snd g.left h.left hw).symm
  · have h1 : IsPullback (pullback.fst t.hom f) (pullback.snd t.hom f) t.hom f := IsPullback.of_hasPullback _ _
    have h2 : cov (pullback.fst t.hom f) := hbc.of_isPullback h1.flip hf
    exact h2

theorem local_of_extends [HasPullbacks C] {cov : MorphismProperty C} (hbc : cov.IsStableUnderBaseChange)
    (hiso : ∀ (U V : C) (f : U ⟶ V), IsIso f → cov f) {Q : C → Prop} (hQ : ExtendsToStacks cov Q) : IsLocal cov Q := by
  intro W T f hf
  exact hQ (Over T) (Over.forget T) (over_fibred T) (Over.mk f) (Over.mk (𝟙 T)) (over_atlas hbc f hf)
    (over_atlas hbc (𝟙 T) (hiso _ _ _ inferInstance))

section sheaf

variable {cov : MorphismProperty C} {A : Cᵒᵖ ⥤ Type} {X : Type 1} [Category.{0} X] {p : X ⥤ C}

lemma map_comp_apply' {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (a : A.obj (op W)) :
    A.map (f ≫ g).op a = A.map f.op (A.map g.op a) := by
  rw [op_comp, A.map_comp]; rfl

lemma map_map {t u v : X} (f : t ⟶ u) (g : u ⟶ v) (a : A.obj (op (p.obj v))) :
    A.map (p.map f).op (A.map (p.map g).op a) = A.map (p.map (f ≫ g)).op a := by
  rw [p.map_comp, map_comp_apply']

theorem descend (hA : SheafForCovers cov A) (hp : IsFibredInGroupoids p) {x : X} (hx : IsAtlas p cov x)
    (a : A.obj (op (p.obj x))) (ha : ∀ (z : X) (f g : z ⟶ x), A.map (p.map f).op a = A.map (p.map g).op a) :
    ∃! s, IsSection p A s ∧ s x = a := by
  choose c c1 c2 hc hcov using hx
  have hex : ∀ t, ∃! b : A.obj (op (p.obj t)), A.map (p.map (c1 t)).op b = A.map (p.map (c2 t)).op a := by
    intro t
    refine hA _ _ _ (hcov t) _ ?_
    intro Z g h hgh
    obtain ⟨z, φ, e, he⟩ := hp.lift (c t) Z g
    obtain ⟨χ, ⟨h1, h2⟩, -⟩ := hp.cartesian _ _ _ (c1 t) (φ ≫ c1 t) (e.hom ≫ h) (by
      rw [p.map_comp, he, Category.assoc, Category.assoc, hgh])
    have h3 := ha z (φ ≫ c2 t) (χ ≫ c2 t)
    rw [← map_map, ← map_map, he, h1, map_comp_apply', map_comp_apply'] at h3
    have h4 := congrArg (A.map e.inv.op) h3
    have h5 : ∀ y : A.obj (op Z), A.map e.inv.op (A.map e.hom.op y) = y := fun y => by
      rw [← map_comp_apply', e.inv_hom_id, op_id, A.map_id]; rfl
    exact (h5 _).symm.trans (h4.trans (h5 _))
  choose s hs huniq using hex
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro t t' f
    refine huniq t _ ?_
    show A.map (p.map (c1 t)).op (A.map (p.map f).op (s t')) = _
    obtain ⟨l, ⟨l1, l2⟩, -⟩ := hc t' (c t) (c1 t ≫ f) (c2 t)
    have h1 : A.map (p.map (c1 t')).op (s t') = A.map (p.map (c2 t')).op a := hs t'
    have h2 := congrArg (A.map (p.map l).op) h1
    rw [map_map, map_map, l1, l2] at h2
    rw [map_map]
    exact h2
  · exact (huniq x a (ha _ _ _)).symm
  · rintro s' ⟨h1, h2⟩
    funext t
    refine huniq t _ ?_
    show A.map (p.map (c1 t)).op (s' t) = _
    rw [h1 _ _ (c1 t), ← h2, h1 _ _ (c2 t)]

end sheaf

/-- Morphisms between the stacks of two objects are morphisms of the objects. -/
theorem embedding (T T' : C) (F : Over T ⥤ Over T') (α : F ⋙ Over.forget T' ≅ Over.forget T) :
    ∃! f : T ⟶ T', ∃ β : F ≅ Over.map f, ∀ t, (β.hom.app t).left = α.hom.app t := by
  let i : Over T := Over.mk (𝟙 T)
  let a : ∀ t : Over T, (F.obj t).left ≅ t.left := fun t => α.app t
  have hnat : ∀ {t t' : Over T} (h : t ⟶ t'), (F.map h).left ≫ (a t').hom = (a t).hom ≫ h.left := fun h =>
    α.hom.naturality h
  have hw : ∀ t : Over T, (a t).hom ≫ t.hom ≫ (a i).inv ≫ (F.obj i).hom = (F.obj t).hom := by
    intro t
    let h : t ⟶ i := Over.homMk t.hom (Category.comp_id _)
    have h1 : (F.map h).left ≫ (a i).hom = (a t).hom ≫ t.hom := hnat h
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id_assoc]
    exact Over.w (F.map h)
  refine ⟨(a i).inv ≫ (F.obj i).hom, ⟨NatIso.ofComponents (fun t => Over.isoMk (a t) (hw t)) ?_, fun t => rfl⟩, ?_⟩
  · intro t t' h
    exact Over.OverMorphism.ext (hnat h)
  · rintro f ⟨β, hβ⟩
    have h1 : (β.hom.app i).left ≫ 𝟙 T ≫ f = (F.obj i).hom := Over.w (β.hom.app i)
    have h2 : (β.hom.app i).left = (a i).hom := hβ i
    rw [h2] at h1
    have h3 : 𝟙 T ≫ f = f := Category.id_comp f
    have h4 : (a i).hom ≫ f = (F.obj i).hom := (congrArg (fun g : T ⟶ T' => (a i).hom ≫ g) h3).symm.trans h1
    exact (Iso.inv_hom_id_assoc (a i) f).symm.trans (congrArg (fun g => (a i).inv ≫ g) h4)

end OMA.P_mo_336912

open OMA.S_mo_336912 OMA.P_mo_336912 CategoryTheory Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_336912.main := by
  intro C _ _ cov hbc hiso
  refine ⟨embedding, fun Q => ⟨local_of_extends hbc hiso, extends_of_local hiso⟩, ?_⟩
  intro A hA X _ p hp x hx w q₁ q₂ hw a
  refine ⟨fun h => descend hA hp hx a fun z f g => ?_, ?_⟩
  · obtain ⟨l, ⟨l1, l2⟩, -⟩ := hw z f g
    have h1 := congrArg (A.map (p.map l).op) h
    rw [map_map, map_map, l1, l2] at h1
    exact h1
  · rintro ⟨s, h1, h2⟩
    rw [← h2, h1 _ _ q₁, h1 _ _ q₂]
