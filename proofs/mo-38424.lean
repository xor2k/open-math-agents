import OMAStatements.S_mo_38424
open OMA.S_mo_38424
open CategoryTheory CategoryTheory.Limits

namespace Mo38424

lemma membershipComparison (A : Type) :
    Function.Bijective (fun s : Set A => {x : A | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x}) := by
  have h (s : Set A) : {x : A | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x} = s := by
    ext x
    change (∃ r : mems A, r.val.1 = s ∧ r.val.2 = x) ↔ x ∈ s
    constructor
    · rintro ⟨⟨⟨t, y⟩, hy⟩, rfl, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨(s, x), hx⟩, rfl, rfl⟩
  constructor
  · intro s t e
    simpa only [h] using e
  · intro s
    exact ⟨s, h s⟩

lemma sumComparison (A B : Type) :
    Function.Bijective (Sum.elim (@Sum.inl A B) (@Sum.inr A B)) := by
  have h (x : A ⊕ B) : Sum.elim Sum.inl Sum.inr x = x := by
    cases x <;> rfl
  constructor
  · intro x y e
    simpa only [h] using e
  · intro x
    exact ⟨x, h x⟩

def first : E ⥤ Type := CategoryTheory.Prod.fst Type Type
def second : E ⥤ Type := CategoryTheory.Prod.snd Type Type

def firstCone {J : Type} [Category J] (K : J ⥤ E) (s : Cone (K ⋙ first)) : Cone K where
  pt := (s.pt, Empty)
  π :=
    { app := fun j => (s.π.app j, TypeCat.ofHom Empty.elim)
      naturality := by
        intro i j f
        apply Prod.ext
        · change 𝟙 s.pt ≫ s.π.app j = s.π.app i ≫ (K ⋙ first).map f
          rw [Category.id_comp, s.w f]
        · ext x
          exact x.elim }

def secondCone {J : Type} [Category J] (K : J ⥤ E) (s : Cone (K ⋙ second)) : Cone K where
  pt := (Empty, s.pt)
  π :=
    { app := fun j => (TypeCat.ofHom Empty.elim, s.π.app j)
      naturality := by
        intro i j f
        apply Prod.ext
        · ext x
          exact x.elim
        · change 𝟙 s.pt ≫ s.π.app j = s.π.app i ≫ (K ⋙ second).map f
          rw [Category.id_comp, s.w f] }

def firstLimit {J : Type} [Category J] {K : J ⥤ E} {c : Cone K} (hc : IsLimit c) :
    IsLimit (first.mapCone c) where
  lift s := (hc.lift (firstCone K s)).1
  fac s j := congrArg Prod.fst (hc.fac (firstCone K s) j)
  uniq s m hm := by
    let m' : (firstCone K s).pt ⟶ c.pt := (m, TypeCat.ofHom Empty.elim)
    have h := hc.uniq (firstCone K s) m' (by
      intro j
      apply Prod.ext
      · exact hm j
      · ext x
        exact x.elim)
    exact congrArg Prod.fst h

def secondLimit {J : Type} [Category J] {K : J ⥤ E} {c : Cone K} (hc : IsLimit c) :
    IsLimit (second.mapCone c) where
  lift s := (hc.lift (secondCone K s)).2
  fac s j := congrArg Prod.snd (hc.fac (secondCone K s) j)
  uniq s m hm := by
    let m' : (secondCone K s).pt ⟶ c.pt := (TypeCat.ofHom Empty.elim, m)
    have h := hc.uniq (secondCone K s) m' (by
      intro j
      apply Prod.ext
      · ext x
        exact x.elim
      · exact hm j)
    exact congrArg Prod.snd h

lemma firstLogical : Logical first := by
  refine ⟨?_, ?_, ?_, ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩
  · constructor
    intro J _ _
    constructor
    intro K
    constructor
    intro c hc
    exact ⟨firstLimit hc⟩
  · intro X
    exact membershipComparison X.1
  · intro X Y
    exact sumComparison X.1 Y.1

lemma secondLogical : Logical second := by
  refine ⟨?_, ?_, ?_, ⟨()⟩, inferInstanceAs (Subsingleton Unit)⟩
  · constructor
    intro J _ _
    constructor
    intro K
    constructor
    intro c hc
    exact ⟨secondLimit hc⟩
  · intro X
    exact membershipComparison X.2
  · intro X Y
    exact sumComparison X.2 Y.2

def firstModel : Models := ⟨first, firstLogical⟩
def secondModel : Models := ⟨second, secondLogical⟩

abbrev X₀ : E := (Unit, Empty)
abbrev Y₀ : E := (Empty, Unit)

def toUnit : plus X₀ Y₀ ⟶ ((Unit, Unit) : E) :=
  (TypeCat.ofHom (fun _ => ()), TypeCat.ofHom (fun _ => ()))

def fromUnit : ((Unit, Unit) : E) ⟶ plus X₀ Y₀ :=
  (TypeCat.ofHom Sum.inl, TypeCat.ofHom Sum.inr)

lemma splitId : toUnit ≫ fromUnit = 𝟙 (plus X₀ Y₀) := by
  apply Prod.ext
  · change toUnit.1 ≫ fromUnit.1 = 𝟙 _
    ext x
    rcases x with (u | e)
    · cases u
      rfl
    · exact e.elim
  · change toUnit.2 ≫ fromUnit.2 = 𝟙 _
    ext x
    rcases x with (e | u)
    · exact e.elim
    · cases u
      rfl

lemma eitherInhabited (F : E ⥤ Type) (h : Logical F) :
    Nonempty (F.obj X₀) ∨ Nonempty (F.obj Y₀) := by
  obtain ⟨u⟩ := h.2.2.2.1
  obtain ⟨v, _⟩ := (h.2.2.1 X₀ Y₀).2 (F.map fromUnit u)
  cases v with
  | inl x => exact Or.inl ⟨x⟩
  | inr y => exact Or.inr ⟨y⟩

lemma notBoth (F : E ⥤ Type) (h : Logical F) (x : F.obj X₀) (y : F.obj Y₀) :
    False := by
  have : Subsingleton (F.obj ((Unit, Unit) : E)) := h.2.2.2.2
  have hinj : Function.Injective (F.map toUnit) := by
    intro a b hab
    have hh := congrArg (fun z => F.map fromUnit z) hab
    change (F.map toUnit ≫ F.map fromUnit) a = (F.map toUnit ≫ F.map fromUnit) b at hh
    rw [← F.map_comp, splitId, F.map_id] at hh
    exact hh
  have heq : F.map (inl X₀ Y₀) x = F.map (inr X₀ Y₀) y :=
    hinj (Subsingleton.elim _ _)
  have he := (h.2.2.1 X₀ Y₀).1 (a₁ := Sum.inl x) (a₂ := Sum.inr y) heq
  cases he

end Mo38424

open Mo38424

theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  constructor
  · intro h
    let _ : HasBinaryProducts Models := h
    let P := Limits.prod firstModel secondModel
    let f : P ⟶ firstModel := Limits.prod.fst
    let g : P ⟶ secondModel := Limits.prod.snd
    rcases eitherInhabited P.obj P.property with hx | hy
    · obtain ⟨x⟩ := hx
      exact (show Empty from g.hom.app X₀ x).elim
    · obtain ⟨y⟩ := hy
      exact (show Empty from f.hom.app Y₀ y).elim
  · intro h
    let _ : HasBinaryCoproducts Models := h
    let P := Limits.coprod firstModel secondModel
    let f : firstModel ⟶ P := Limits.coprod.inl
    let g : secondModel ⟶ P := Limits.coprod.inr
    exact notBoth P.obj P.property (f.hom.app X₀ ()) (g.hom.app Y₀ ())
