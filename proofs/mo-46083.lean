import OMAStatements.S_mo_46083
open OMA.S_mo_46083
open CategoryTheory

universe u v

namespace MO46083

inductive Extension {C : Type u} (c : C) : Type u
  | added
  | old (x : C)

variable {C : Type u} [Category.{v} C] {c : C}

def extensionHom : Extension c → Extension c → Type v
  | .added, .added => PUnit
  | .added, .old y => c ⟶ y
  | .old _, .added => PEmpty
  | .old x, .old y => x ⟶ y

def extensionId (x : Extension c) : extensionHom x x :=
  match x with
  | .added => PUnit.unit
  | .old x => 𝟙 x

def extensionComp {x y z : Extension c}
    (f : extensionHom x y) (g : extensionHom y z) : extensionHom x z :=
  match x, y, z with
  | .added, .added, .added => PUnit.unit
  | .added, .added, .old _ => g
  | .added, .old _, .added => PEmpty.elim g
  | .added, .old _, .old _ => f ≫ g
  | .old _, .added, _ => PEmpty.elim f
  | .old _, .old _, .added => PEmpty.elim g
  | .old _, .old _, .old _ => f ≫ g

instance : Category.{v} (Extension c) where
  Hom := extensionHom
  id := extensionId
  comp := extensionComp
  id_comp := by
    intro x y f
    cases x <;> cases y
    all_goals first | rfl | exact Category.id_comp f | exact PEmpty.elim f
  comp_id := by
    intro x y f
    cases x <;> cases y
    all_goals first | rfl | exact Category.comp_id f | exact PEmpty.elim f
  assoc := by
    intro w x y z f g h
    cases w <;> cases x <;> cases y <;> cases z
    all_goals
      first
      | rfl
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | exact Category.assoc f g h

def inclusion (c : C) : C ⥤ Extension c where
  obj := Extension.old
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def reflectionObj : Extension c → C
  | .added => c
  | .old x => x

def reflectionMap {x y : Extension c} (f : x ⟶ y) :
    reflectionObj x ⟶ reflectionObj y :=
  match x, y with
  | .added, .added => 𝟙 c
  | .added, .old _ => f
  | .old _, .added => PEmpty.elim f
  | .old _, .old _ => f

def reflection (c : C) : Extension c ⥤ C where
  obj := reflectionObj
  map := reflectionMap
  map_id := by
    intro x
    cases x <;> rfl
  map_comp := by
    intro x y z f g
    cases x <;> cases y <;> cases z
    all_goals
      first
      | rfl
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact (Category.id_comp _).symm

def inclusionFullyFaithful (c : C) : (inclusion c).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

def reflectionEquiv (x : Extension c) (y : C) :
    ((reflection c).obj x ⟶ y) ≃ (x ⟶ (inclusion c).obj y) := by
  cases x <;> exact Equiv.refl _

def extensionAdjunction (c : C) : reflection c ⊣ inclusion c :=
  Adjunction.mkOfHomEquiv
    { homEquiv := reflectionEquiv
      homEquiv_naturality_left_symm := by
        intro x x' y f g
        cases x <;> cases x'
        all_goals first | rfl | exact PEmpty.elim f | exact (Category.id_comp _).symm
      homEquiv_naturality_right := by
        intro x y y' f g
        cases x <;> rfl }

lemma reflective_iff_top {α : Type*} [LinearOrder α] [Fintype α] [OrderTop α]
    (s : Set α) : Reflective s ↔ ⊤ ∈ s := by
  classical
  constructor
  · rintro ⟨r, hr⟩
    have h : (⊤ : α) ≤ (r ⊤).val := (hr ⊤ (r ⊤)).1 le_rfl
    have he : (r ⊤).val = (⊤ : α) := le_antisymm le_top h
    exact he ▸ (r ⊤).property
  · intro ht
    let candidates (x : α) := Finset.univ.filter (fun y => y ∈ s ∧ x ≤ y)
    have hmem (x : α) : (⊤ : α) ∈ candidates x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, le_top⟩
    let minimum (x : α) := (candidates x).min' ⟨⊤, hmem x⟩
    have hminimum (x : α) : minimum x ∈ s ∧ x ≤ minimum x :=
      (Finset.mem_filter.mp (Finset.min'_mem (candidates x) _)).2
    refine ⟨fun x => ⟨minimum x, (hminimum x).1⟩, ?_⟩
    intro x y
    change minimum x ≤ y.val ↔ x ≤ y.val
    constructor
    · exact le_trans (hminimum x).2
    · intro h
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property, h⟩)

def reflectiveOrderIso (α : Type*) [LinearOrder α] [Fintype α] [OrderTop α] :
    {s : Set α // Reflective s} ≃o Set {x : α // x ≠ ⊤} where
  toFun s := {x | x.val ∈ s.val}
  invFun t :=
    ⟨{x | x = ⊤ ∨ ∃ h : x ≠ ⊤, (⟨x, h⟩ : {x : α // x ≠ ⊤}) ∈ t},
      (reflective_iff_top _).2 (Or.inl rfl)⟩
  left_inv := by
    intro s
    apply Subtype.ext
    ext x
    change (x = ⊤ ∨ ∃ _ : x ≠ ⊤, x ∈ s.val) ↔ x ∈ s.val
    constructor
    · rintro (rfl | ⟨_, hx⟩)
      · exact (reflective_iff_top _).1 s.property
      · exact hx
    · intro hx
      by_cases h : x = ⊤
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
  right_inv := by
    intro t
    ext x
    change (x.val = ⊤ ∨ ∃ h : x.val ≠ ⊤, (⟨x.val, h⟩ : {x : α // x ≠ ⊤}) ∈ t) ↔ x ∈ t
    constructor
    · rintro (he | ⟨_, hx⟩)
      · exact (x.property he).elim
      · exact hx
    · intro hx
      exact Or.inr ⟨x.property, hx⟩
  map_rel_iff' := by
    intro s t
    change (∀ ⦃x : {x : α // x ≠ ⊤}⦄, x.val ∈ s.val → x.val ∈ t.val) ↔ s.val ⊆ t.val
    constructor
    · intro h x hx
      by_cases he : x = ⊤
      · exact he.symm ▸ (reflective_iff_top _).1 t.property
      · exact h (x := ⟨x, he⟩) hx
    · intro h x hx
      exact h hx

end MO46083

theorem OMA.solution : type_of% @OMA.S_mo_46083.main := by
  constructor
  · intro C inst
    constructor
    · rintro ⟨c⟩
      refine ⟨MO46083.Extension c, inferInstance, MO46083.inclusion c,
        MO46083.reflection c, MO46083.Extension.added, ⟨MO46083.inclusionFullyFaithful c⟩,
        ⟨MO46083.extensionAdjunction c⟩, ?_, ?_⟩
      · intro x
        exact ⟨fun e => PEmpty.elim e.hom⟩
      · intro y h
        cases y with
        | added => exact (h.false (Iso.refl _)).elim
        | old x => exact ⟨x, rfl⟩
    · rintro ⟨D, _, i, r, p, _⟩
      exact ⟨r.obj p⟩
  · intro α _ _ _
    exact ⟨MO46083.reflective_iff_top, ⟨MO46083.reflectiveOrderIso α⟩⟩
