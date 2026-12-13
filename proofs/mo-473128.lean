import OMAStatements.S_mo_473128
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_473128

namespace OMA.Mo473128Aux

private abbrev A := AugmentedSimplexCategoryᵒᵖ
private abbrev D := Fin 2 × A
private abbrev J := subDiag.FullSubcategory
private abbrev t : A := Opposite.op WithInitial.star

private def aug (x : A) : x ⟶ t :=
  (WithInitial.starInitial.to x.unop).op

private theorem to_t {x : A} (f : x ⟶ t) : f = aug x :=
  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)

private def hor (x : A) : ((0 : Fin 2), x) ⟶ ((1 : Fin 2), x) :=
  (arrow01, 𝟙 x)

private def vert (i : Fin 2) {x y : A} (f : x ⟶ y) :
    (i, x) ⟶ (i, y) := (𝟙 i, f)

private theorem vert_comp (i : Fin 2) {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    vert i f ≫ vert i g = vert i (f ≫ g) := by
  apply Prod.ext (Subsingleton.elim _ _) rfl

private theorem square {x y : A} (f : x ⟶ y) :
    hor x ≫ vert 1 f = vert 0 f ≫ hor y := by
  apply Prod.ext (Subsingleton.elim _ _)
  change 𝟙 x ≫ f = f ≫ 𝟙 y
  simp

private abbrev j0 : J := ⟨(0, t), Or.inl ⟨rfl, rfl⟩⟩
private abbrev j1 (x : A) : J := ⟨(1, x), Or.inr rfl⟩

private theorem j_cases (P : J → Prop) (h0 : P j0) (h1 : ∀ x, P (j1 x)) (j : J) :
    P j := by
  rcases j with ⟨⟨i, x⟩, h⟩
  change (i = 0 ∧ x = t) ∨ i = 1 at h
  rcases h with ⟨rfl, rfl⟩ | rfl
  · exact h0
  · exact h1 x

variable {C : Type*} [Category* C] (F : D ⥤ C)

private abbrev E := Functor.RightExtension.mk F (𝟙 (subDiag.ι ⋙ F))

private theorem cone_leg (p : D) (j : StructuredArrow p subDiag.ι) :
    ((E F).coneAt p).π.app j = F.map j.hom := by
  change F.map j.hom ≫ 𝟙 _ = _
  simp

private abbrev s0 (x : A) : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
  StructuredArrow.mk (Y := j0) (vert 0 (aug x))

private abbrev s1 (x : A) : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
  StructuredArrow.mk (Y := j1 x) (hor x)

private abbrev diag (p : D) := StructuredArrow.proj p subDiag.ι ⋙ subDiag.ι ⋙ F

private theorem cone_naturality {p : D} (c : Cone (diag F p))
    {j k : StructuredArrow p subDiag.ι} (m : j ⟶ k) :
    c.π.app j ≫ F.map (subDiag.ι.map m.right) = c.π.app k :=
  c.w m

private theorem sa_cases {p : D} (P : StructuredArrow p subDiag.ι → Prop)
    (h0 : ∀ f : p ⟶ subDiag.ι.obj j0, P (StructuredArrow.mk f))
    (h1 : ∀ (y : A) (f : p ⟶ subDiag.ι.obj (j1 y)), P (StructuredArrow.mk f))
    (j : StructuredArrow p subDiag.ι) : P j := by
  have h := j_cases (fun r => ∀ f : p ⟶ subDiag.ι.obj r, P (StructuredArrow.mk f))
    h0 h1 j.right j.hom
  have hj : StructuredArrow.mk j.hom = j := by
    cases j
    rename_i l r f
    cases l
    rfl
  rwa [hj] at h

private theorem prod_eq {p q : D} {f g : p ⟶ q} (h : f.2 = g.2) : f = g :=
  Prod.ext (Subsingleton.elim _ _) h

private theorem s0_hom {x : A} (f : ((0 : Fin 2), x) ⟶ subDiag.ι.obj j0) :
    f = vert 0 (aug x) :=
  prod_eq (to_t f.2)

private theorem hor_vert {x y : A} (f : ((0 : Fin 2), x) ⟶ subDiag.ι.obj (j1 y)) :
    hor x ≫ vert 1 f.2 = f := by
  apply prod_eq
  change 𝟙 x ≫ f.2 = f.2
  simp

private def from_s1 {x y : A} (f : ((0 : Fin 2), x) ⟶ subDiag.ι.obj (j1 y)) :
    s1 x ⟶ StructuredArrow.mk f :=
  StructuredArrow.homMk (ObjectProperty.homMk (vert 1 f.2)) (hor_vert f)

private def from_s0 {x : A} :
    s0 x ⟶ StructuredArrow.mk (Y := j1 t) (hor x ≫ vert 1 (aug x)) :=
  StructuredArrow.homMk (ObjectProperty.homMk (hor t)) (square (aug x)).symm

private theorem cone_compat {x : A} (c : Cone (diag F ((0 : Fin 2), x))) :
    c.π.app (s1 x) ≫ F.map (vert 1 (aug x)) =
      c.π.app (s0 x) ≫ F.map (hor t) := by
  let k : StructuredArrow ((0 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := j1 t) (hor x ≫ vert 1 (aug x))
  have h := cone_naturality F c (from_s1 (hor x ≫ vert 1 (aug x)))
  change c.π.app (s1 x) ≫ F.map (vert 1 (𝟙 x ≫ aug x)) = c.π.app k at h
  rw [Category.id_comp] at h
  exact h.trans (cone_naturality F c (from_s0 (x := x))).symm

private theorem factors {x : A} (c : Cone (diag F ((0 : Fin 2), x)))
    (m : c.pt ⟶ F.obj (0, x))
    (h1 : m ≫ F.map (hor x) = c.π.app (s1 x))
    (h0 : m ≫ F.map (vert 0 (aug x)) = c.π.app (s0 x))
    (j : StructuredArrow ((0 : Fin 2), x) subDiag.ι) :
    m ≫ ((E F).coneAt ((0 : Fin 2), x)).π.app j = c.π.app j := by
  rw [cone_leg]
  refine sa_cases (fun k => m ≫ F.map k.hom = c.π.app k) ?_ ?_ j
  · intro f
    have e := s0_hom f
    subst f
    exact h0
  · intro y f
    change m ≫ F.map f = c.π.app (StructuredArrow.mk f)
    have h : m ≫ F.map f = c.π.app (s1 x) ≫ F.map (vert 1 f.2) := by
      calc
        m ≫ F.map f = (m ≫ F.map (hor x)) ≫ F.map (vert 1 f.2) := by
          rw [Category.assoc, ← F.map_comp, hor_vert]
        _ = _ := congrArg (fun k : c.pt ⟶ F.obj (1, x) => k ≫ F.map (vert 1 f.2)) h1
    exact h.trans (cone_naturality F c (from_s1 f))

private def testLeg {x : A} (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t)))
    (j : J) (f : ((0 : Fin 2), x) ⟶ subDiag.ι.obj j) : s.pt ⟶ F.obj j.obj :=
  if e : j.obj.1 = 1 then
    (s.fst ≫ F.map (vert 1 f.2)) ≫ eqToHom (congrArg F.obj (Prod.ext e.symm rfl))
  else
    have h : (j.obj.1 = 0 ∧ j.obj.2 = t) ∨ j.obj.1 = 1 := j.property
    have h0 := h.resolve_right e
    s.snd ≫ eqToHom (congrArg F.obj (Prod.ext h0.1.symm h0.2.symm))

private theorem testLeg_zero {x : A}
    (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t)))
    (f : ((0 : Fin 2), x) ⟶ subDiag.ι.obj j0) :
    testLeg F s j0 f = s.snd := by
  simp [testLeg, j0]

private theorem testLeg_one {x y : A}
    (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t)))
    (f : ((0 : Fin 2), x) ⟶ subDiag.ι.obj (j1 y)) :
    testLeg F s (j1 y) f = s.fst ≫ F.map (vert 1 f.2) := by
  simp [testLeg, j1]

private theorem test_natural {x : A}
    (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t)))
    (j k : StructuredArrow ((0 : Fin 2), x) subDiag.ι) (m : j ⟶ k) :
    testLeg F s j.right j.hom ≫ F.map (subDiag.ι.map m.right) = testLeg F s k.right k.hom := by
  let P (j k : StructuredArrow ((0 : Fin 2), x) subDiag.ι) :=
    ∀ m : j ⟶ k, testLeg F s j.right j.hom ≫ F.map (subDiag.ι.map m.right) =
      testLeg F s k.right k.hom
  refine sa_cases (fun j => ∀ k, P j k) ?_ ?_ j k m
  · intro f k
    refine sa_cases (P (StructuredArrow.mk f)) ?_ ?_ k
    · intro g m
      change testLeg F s j0 f ≫ F.map (subDiag.ι.map m.right) = testLeg F s j0 g
      rw [testLeg_zero, testLeg_zero]
      have h : subDiag.ι.map m.right = 𝟙 ((0 : Fin 2), t) := by
        apply prod_eq
        exact (to_t _).trans (to_t _).symm
      rw [h, F.map_id, Category.comp_id]
    · intro y g m
      change testLeg F s j0 f ≫ F.map (subDiag.ι.map m.right) = testLeg F s (j1 y) g
      rw [testLeg_zero, testLeg_one]
      let d : ((0 : Fin 2), t) ⟶ ((1 : Fin 2), y) := subDiag.ι.map m.right
      have hd : hor t ≫ vert 1 d.2 = d := hor_vert (y := y) d
      have hg : aug x ≫ d.2 = g.2 := by
        have w := congrArg Prod.snd (StructuredArrow.w m)
        change f.2 ≫ d.2 = g.2 at w
        rwa [to_t f.2] at w
      change s.snd ≫ F.map d = _
      rw [← hd, F.map_comp, ← Category.assoc, ← s.condition,
        Category.assoc, ← F.map_comp, vert_comp, hg]
  · intro y f k
    refine sa_cases (P (StructuredArrow.mk f)) ?_ ?_ k
    · intro g m
      have h : (1 : Fin 2) ≤ 0 := leOfHom (subDiag.ι.map m.right).1
      exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h).elim
    · intro z g m
      change testLeg F s (j1 y) f ≫ F.map (subDiag.ι.map m.right) = testLeg F s (j1 z) g
      rw [testLeg_one, testLeg_one]
      let d : ((1 : Fin 2), y) ⟶ ((1 : Fin 2), z) := subDiag.ι.map m.right
      change (s.fst ≫ F.map (vert 1 f.2)) ≫ F.map d = _
      rw [Category.assoc, ← F.map_comp]
      apply congrArg (fun h => s.fst ≫ F.map h)
      apply prod_eq
      have w := congrArg Prod.snd (StructuredArrow.w m)
      exact w

private def testCone {x : A}
    (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t))) :
    Cone (diag F ((0 : Fin 2), x)) where
  pt := s.pt
  π :=
    { app := fun j => testLeg F s j.right j.hom
      naturality := fun j k m => by
        change 𝟙 s.pt ≫ testLeg F s k.right k.hom =
          testLeg F s j.right j.hom ≫ F.map (subDiag.ι.map m.right)
        rw [Category.id_comp]
        exact (test_natural F s j k m).symm }

private theorem mapped_square {x y : A} (f : x ⟶ y) :
    F.map (hor x) ≫ F.map (vert 1 f) = F.map (vert 0 f) ≫ F.map (hor y) := by
  rw [← F.map_comp, ← F.map_comp, square]

private theorem testCone_one {x : A}
    (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t))) :
    (testCone F s).π.app (s1 x) = s.fst := by
  change testLeg F s (j1 x) (hor x) = _
  rw [testLeg_one]
  change s.fst ≫ F.map (𝟙 ((1 : Fin 2), x)) = _
  rw [F.map_id, Category.comp_id]

private theorem testCone_zero {x : A}
    (s : PullbackCone (F.map (vert 1 (aug x))) (F.map (hor t))) :
    (testCone F s).π.app (s0 x) = s.snd :=
  testLeg_zero F s (vert 0 (aug x))

private theorem pullback_aug {x : A} (h : (E F).IsPointwiseRightKanExtensionAt (0, x)) :
    IsPullback (F.map (hor x)) (F.map (vert 0 (aug x))) (F.map (vert 1 (aug x))) (F.map (hor t)) := by
  let w := mapped_square F (aug x)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => h.lift (testCone F s)) ?_ ?_ ?_⟩⟩
  · intro s
    have e := h.fac (testCone F s) (s1 x)
    rw [cone_leg, testCone_one] at e
    exact e
  · intro s
    have e := h.fac (testCone F s) (s0 x)
    rw [cone_leg, testCone_zero] at e
    exact e
  · intro s m h1 h0
    exact h.uniq (testCone F s) m (factors F (testCone F s) m
      (h1.trans (testCone_one F s).symm) (h0.trans (testCone_zero F s).symm))

private noncomputable def limit_zero {x : A}
    (h : IsPullback (F.map (hor x)) (F.map (vert 0 (aug x))) (F.map (vert 1 (aug x))) (F.map (hor t))) :
    (E F).IsPointwiseRightKanExtensionAt (0, x) where
  lift c := h.lift (c.π.app (s1 x)) (c.π.app (s0 x)) (cone_compat F c)
  fac c := factors F c _ (h.lift_fst _ _ _) (h.lift_snd _ _ _)
  uniq c m hm := by
    have h1 := hm (s1 x)
    have h0 := hm (s0 x)
    rw [cone_leg] at h1 h0
    exact h.hom_ext (h1.trans (h.lift_fst _ _ _).symm) (h0.trans (h.lift_snd _ _ _).symm)

private def limit_one (x : A) : (E F).IsPointwiseRightKanExtensionAt (1, x) := by
  let j : StructuredArrow ((1 : Fin 2), x) subDiag.ι :=
    StructuredArrow.mk (Y := j1 x) (𝟙 ((1 : Fin 2), x))
  refine { lift := fun c => c.π.app j, fac := ?_, uniq := ?_ }
  · intro c k
    let m : j ⟶ k := StructuredArrow.homMk (ObjectProperty.homMk k.hom) (Category.id_comp _)
    rw [cone_leg]
    exact c.w m
  · intro c m hm
    have h := hm j
    rw [cone_leg] at h
    change c.pt ⟶ F.obj ((1 : Fin 2), x) at m
    change m ≫ F.map (𝟙 ((1 : Fin 2), x)) = _ at h
    rwa [F.map_id, Category.comp_id] at h

private theorem paste_aug {x y : A} (f : x ⟶ y)
    (hx : IsPullback (F.map (hor x)) (F.map (vert 0 (aug x))) (F.map (vert 1 (aug x))) (F.map (hor t)))
    (hy : IsPullback (F.map (hor y)) (F.map (vert 0 (aug y))) (F.map (vert 1 (aug y))) (F.map (hor t))) :
    IsPullback (F.map (hor x)) (F.map (vert 0 f)) (F.map (vert 1 f)) (F.map (hor y)) := by
  apply (IsPullback.paste_vert_iff hy (mapped_square F f)).mp
  rwa [← F.map_comp, ← F.map_comp, vert_comp, vert_comp, to_t (f ≫ aug y)]

end OMA.Mo473128Aux

open OMA.Mo473128Aux in
theorem OMA.solution : type_of% @OMA.S_mo_473128.main := by
  intro C _ F
  constructor
  · rintro ⟨h⟩ x y f
    exact paste_aug F f (pullback_aug F (h (0, x))) (pullback_aug F (h (0, y)))
  · intro h
    refine ⟨?_⟩
    rintro ⟨i, x⟩
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    by_cases h0 : i = 0
    · subst i
      exact limit_zero F (h (aug x))
    · have h1 := hi.resolve_left h0
      subst i
      exact limit_one F x
