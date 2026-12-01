import OMAStatements.S_mo_450893

open CategoryTheory Bicategory Opposite

namespace OMA.S_mo_450893

private def homEquiv {n : ℕ} {i j : Oriental n} :
    {s : Finset (Fin (n + 1)) // i.val ∈ s ∧ j.val ∈ s ∧
      (∀ x ∈ s, i.val ≤ x ∧ x ≤ j.val)} ≃ OrientalHom i j where
  toFun s := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  invFun s := ⟨s.val, s.mem_left, s.mem_right, s.mem_range⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {n : ℕ} {i j : Oriental n} : Fintype (OrientalHom i j) :=
  Fintype.ofEquiv _ homEquiv

private def vertexEquiv (n : ℕ) : Fin (n + 1) ≃ Oriental n where
  toFun := Oriental.mk
  invFun := Oriental.val
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n : ℕ) : Fintype (Oriental n) :=
  Fintype.ofEquiv _ (vertexEquiv n)

private instance {n : ℕ} {i j : Oriental n} : DecidableEq (OrientalHom i j) :=
  fun s t => decidable_of_iff (s.val = t.val) (by cases s; cases t; simp)

private abbrev v (i : Fin 4) : Oriental 3 := ⟨i⟩

/-- The images of the edges and triangular faces of the tetrahedron. Its two pastings
in the hom category from vertex 0 to vertex 3 must agree. -/
private structure Tetra (C : Cat₂) where
  a : C.α
  b : C.α
  c : C.α
  d : C.α
  f01 : @Quiver.Hom C.α inferInstance a b
  f02 : @Quiver.Hom C.α inferInstance a c
  f03 : @Quiver.Hom C.α inferInstance a d
  f12 : @Quiver.Hom C.α inferInstance b c
  f13 : @Quiver.Hom C.α inferInstance b d
  f23 : @Quiver.Hom C.α inferInstance c d
  t012 : f01 ≫ f12 ⟶ f02
  t013 : f01 ≫ f13 ⟶ f03
  t023 : f02 ≫ f23 ⟶ f03
  t123 : f12 ≫ f23 ⟶ f13
  coherence : (f01 ◁ t123) ≫ t013 =
    (eqToHom (Bicategory.Strict.assoc f01 f12 f23).symm ≫ (t012 ▷ f23)) ≫ t023

private instance (n : ℕ) : DecidableEq (Oriental n) :=
  fun i j => decidable_of_iff (i.val = j.val) (by cases i; cases j; simp)

private abbrev Arrow := Σ i : Oriental 3, Σ j : Oriental 3, OrientalHom i j

private abbrev Cell :=
  Σ f : Arrow, Σ g : OrientalHom f.1 f.2.1, f.2.2 ⟶ g

private instance {i j : Oriental 3} (f g : OrientalHom i j) : DecidableEq (f ⟶ g) :=
  fun _ _ => isTrue (Subsingleton.elim _ _)

private def vertices : List (Oriental 3) := [v 0, v 1, v 2, v 3]

/-- All paths with the given endpoints, in the order of the sublists of the vertices. -/
private def paths (i j : Oriental 3) : List (OrientalHom i j) :=
  ([0, 1, 2, 3] : List (Fin 4)).sublists.filterMap fun xs =>
    let s := xs.toFinset
    if h : i.val ∈ s ∧ j.val ∈ s ∧ (∀ x ∈ s, i.val ≤ x ∧ x ≤ j.val) then
      some ⟨s, h.1, h.2.1, h.2.2⟩
    else none

private def arrows : List Arrow :=
  vertices.flatMap fun i => vertices.flatMap fun j =>
    (paths i j).map fun f => ⟨i, j, f⟩

private def cells : List Cell :=
  arrows.flatMap fun f => (paths f.1 f.2.1).filterMap fun g =>
    if h : g.val ⊆ f.2.2.val then some ⟨f, g, ⟨h⟩⟩ else none

set_option maxHeartbeats 1500000 in
private theorem paths_complete {i j : Oriental 3} (f : OrientalHom i j) : f ∈ paths i j := by
  fin_cases i <;> fin_cases j <;> fin_cases f <;> decide

private theorem vertices_complete (i : Oriental 3) : i ∈ vertices := by
  fin_cases i <;> decide

private theorem arrows_complete (f : Arrow) : f ∈ arrows := by
  obtain ⟨i, j, f⟩ := f
  apply List.mem_flatMap.mpr
  refine ⟨i, vertices_complete i, List.mem_flatMap.mpr ?_⟩
  exact ⟨j, vertices_complete j, List.mem_map.mpr ⟨f, paths_complete f, rfl⟩⟩

private theorem cells_complete (s : Cell) : s ∈ cells := by
  obtain ⟨f, g, ⟨η⟩⟩ := s
  apply List.mem_flatMap.mpr
  refine ⟨f, arrows_complete f, List.mem_filterMap.mpr ⟨g, paths_complete g, ?_⟩⟩
  rw [dif_pos η]

private inductive Table {α : Type} (P : α → Type) : List α → Type
  | nil : Table P []
  | cons {x xs} : P x → Table P xs → Table P (x :: xs)

private def Table.get {α : Type} [DecidableEq α] {P : α → Type} {xs : List α}
    (t : Table P xs) (a : α) (ha : a ∈ xs) : P a :=
  match t with
  | .nil => False.elim (List.not_mem_nil ha)
  | .cons b t =>
    if h : _ = a then h ▸ b else t.get a ((List.mem_cons.mp ha).resolve_left (Ne.symm h))

namespace Tetra

variable {C : Cat₂} (T : Tetra C)

private def obj (i : Oriental 3) : C.α := ![T.a, T.b, T.c, T.d] i.val

set_option maxHeartbeats 1000000 in
private def mapTable : Table (fun f : Arrow => T.obj f.1 ⟶ T.obj f.2.1) arrows := by
  repeat' refine Table.cons ?_ ?_
  all_goals first | exact Table.nil | dsimp [obj]
  -- Paths starting at vertex 0.
  · exact 𝟙 _
  · exact T.f01
  · exact T.f02
  · exact T.f01 ≫ T.f12
  · exact T.f03
  · exact T.f01 ≫ T.f13
  · exact T.f02 ≫ T.f23
  · exact T.f01 ≫ T.f12 ≫ T.f23
  -- Paths starting at vertices 1, 2, and 3.
  · exact 𝟙 _
  · exact T.f12
  · exact T.f13
  · exact T.f12 ≫ T.f23
  · exact 𝟙 _
  · exact T.f23
  · exact 𝟙 _

private def map {i j : Oriental 3} (f : OrientalHom i j) : T.obj i ⟶ T.obj j :=
  T.mapTable.get ⟨i, j, f⟩ (arrows_complete ⟨i, j, f⟩)

set_option maxHeartbeats 2000000 in
private def cellTable : Table (fun s : Cell => T.map s.1.2.2 ⟶ T.map s.2.1) cells := by
  repeat' refine Table.cons ?_ ?_
  all_goals first | exact Table.nil | skip
  all_goals first | exact 𝟙 _ | exact T.t012 | exact T.t013 | exact T.t023 | exact T.t123 |
    exact T.f01 ◁ T.t123 |
    exact eqToHom (Bicategory.Strict.assoc T.f01 T.f12 T.f23).symm ≫ (T.t012 ▷ T.f23) |
    exact (T.f01 ◁ T.t123) ≫ T.t013

private def map₂ {i j : Oriental 3} {f g : OrientalHom i j} (η : f ⟶ g) :
    T.map f ⟶ T.map g :=
  T.cellTable.get ⟨⟨i, j, f⟩, g, η⟩ (cells_complete ⟨⟨i, j, f⟩, g, η⟩)

set_option maxHeartbeats 2000000 in
private theorem map_id (i : Oriental 3) : T.map (𝟙 i) = 𝟙 (T.obj i) := by
  fin_cases i <;> rfl

set_option maxHeartbeats 3000000 in
private theorem map_comp {i j k : Oriental 3} (f : OrientalHom i j) (g : OrientalHom j k) :
    T.map (orientalComp f g) = T.map f ≫ T.map g := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases f <;> fin_cases g
  all_goals first | rfl | exact (Bicategory.Strict.id_comp _).symm |
    exact (Bicategory.Strict.comp_id _).symm | exact (Bicategory.Strict.assoc _ _ _).symm

set_option maxHeartbeats 3000000 in
private theorem map₂_id {i j : Oriental 3} (f : OrientalHom i j) :
    T.map₂ (𝟙 f) = 𝟙 (T.map f) := by
  fin_cases i <;> fin_cases j <;> fin_cases f <;> rfl

private theorem false_cell {i j : Oriental 3} {f g : OrientalHom i j}
    (η : f ⟶ g) (h : ¬ (g.val ⊆ f.val)) : False := h η.down

set_option maxHeartbeats 3000000 in
private theorem map₂_comp {i j : Oriental 3} {f g h : OrientalHom i j}
    (η : f ⟶ g) (θ : g ⟶ h) : T.map₂ (η ≫ θ) = T.map₂ η ≫ T.map₂ θ := by
  fin_cases i <;> fin_cases j <;> fin_cases f <;> fin_cases g <;> fin_cases h
  all_goals first | exact (false_cell η (by decide)).elim |
    exact (false_cell θ (by decide)).elim | rfl | exact (Category.id_comp _).symm |
    exact (Category.comp_id _).symm | exact T.coherence

private theorem id_whisker_heq {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (𝟙 a ◁ η) η := by
  rw [id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

private theorem whisker_id_heq {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (η ▷ 𝟙 b) η := by
  rw [whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

set_option maxHeartbeats 6000000 in
private theorem map₂_left {i j k : Oriental 3} (f : OrientalHom i j)
    {g h : OrientalHom j k} (η : g ⟶ h) :
    T.map₂ (@Bicategory.whiskerLeft (Oriental 3) _ i j k f g h η) =
      eqToHom (T.map_comp f g) ≫ T.map f ◁ T.map₂ η ≫ eqToHom (T.map_comp f h).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  by_cases e : g = h
  · subst h
    have eη : η = 𝟙 g := Subsingleton.elim _ _
    subst η
    rw [whiskerLeft_id, T.map₂_id, T.map₂_id, whiskerLeft_id]
    exact (eqToHom_heq_id_dom _ _ (T.map_comp f g)).symm.trans
      (eqToHom_heq_id_cod _ _ (T.map_comp f g))
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases f <;> fin_cases g <;> fin_cases h
  all_goals first | exact (false_cell η (by decide)).elim | exact (e rfl).elim | rfl |
    exact (id_whisker_heq (T.map₂ η)).symm

set_option maxHeartbeats 6000000 in
private theorem map₂_right {i j k : Oriental 3} {f g : OrientalHom i j} (η : f ⟶ g)
    (h : OrientalHom j k) :
    T.map₂ (@Bicategory.whiskerRight (Oriental 3) _ i j k f g η h) =
      eqToHom (T.map_comp f h) ≫ T.map₂ η ▷ T.map h ≫ eqToHom (T.map_comp g h).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  by_cases e : f = g
  · subst g
    have eη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    rw [id_whiskerRight, T.map₂_id, T.map₂_id, id_whiskerRight]
    exact (eqToHom_heq_id_dom _ _ (T.map_comp f h)).symm.trans
      (eqToHom_heq_id_cod _ _ (T.map_comp f h))
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases f <;> fin_cases g <;> fin_cases h
  all_goals first | exact (false_cell η (by decide)).elim | exact (e rfl).elim | rfl |
    exact (whisker_id_heq (T.map₂ η)).symm | exact eqToHom_comp_heq _ _

private def make : StrictPseudofunctor (oriental 3) C :=
  StrictPseudofunctor.mk'' {
    obj := T.obj
    map := T.map
    map₂ := T.map₂
    map_id := T.map_id
    map_comp := T.map_comp
    map₂_id := T.map₂_id
    map₂_comp := T.map₂_comp
    map₂_whisker_left := T.map₂_left
    map₂_whisker_right := T.map₂_right
  }

end Tetra
private def side (i j : Fin 4) (h : i ≤ j := by decide) : OrientalHom (v i) (v j) where
  val := [i, j].toFinset
  mem_left := by simp
  mem_right := by simp
  mem_range x hx := by
    simp at hx
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, h⟩
    · exact ⟨h, le_rfl⟩

private def facePath (i j k : Fin 4) (hij : i ≤ j := by decide) (hjk : j ≤ k := by decide) :
    OrientalHom (v i) (v k) where
  val := [i, j, k].toFinset
  mem_left := by simp
  mem_right := by simp
  mem_range x hx := by
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl, hij.trans hjk⟩
    · exact ⟨hij, hjk⟩
    · exact ⟨hij.trans hjk, le_rfl⟩

private def face (i j k : Fin 4) (hij : i ≤ j := by decide) (hjk : j ≤ k := by decide) :
    facePath i j k hij hjk ⟶ side i k (hij.trans hjk) :=
  ⟨by
    intro x hx
    simp only [side, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [facePath]⟩

private theorem eq_facePath (i j k : Fin 4) (hij : i ≤ j) (hjk : j ≤ k) :
    facePath i j k hij hjk = orientalComp (side i j hij) (side j k hjk) := by
  apply (homEquiv.symm.injective)
  apply Subtype.ext
  ext x
  change x ∈ (facePath i j k hij hjk).val ↔
    x ∈ (orientalComp (side i j hij) (side j k hjk)).val
  simp only [facePath, side, orientalComp, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_union]
  tauto

private theorem raw_ext {B C : Cat₂} {P Q : PrelaxFunctorStruct B C}
    (ho : P.obj = Q.obj)
    (hf : ∀ {a b} (f : a ⟶ b), HEq (P.map f) (Q.map f))
    (hη : ∀ {a b} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) :
    P = Q := by
  cases P with | mk P P₂ =>
  cases Q with | mk Q Q₂ =>
  cases P with | mk Po P₁ =>
  cases Q with | mk Qo Q₁ =>
  dsimp at ho hf hη
  subst Qo
  have h : @P₁ = @Q₁ := by
    funext a b f
    exact eq_of_heq (hf f)
  subst Q₁
  have h : @P₂ = @Q₂ := by
    funext a b f g η
    exact eq_of_heq (hη η)
  subst Q₂
  rfl

private theorem strict_ext_raw {B C : Cat₂} {P Q : StrictPseudofunctor B C}
    (h : P.toPrelaxFunctorStruct = Q.toPrelaxFunctorStruct) : P = Q := by
  cases P with | mk P _ hmP =>
  cases Q with | mk Q _ hmQ =>
  cases P with | mk P _ hiP =>
  cases Q with | mk Q _ hiQ =>
  cases P with | mk P Pid Pcomp _ _ _ _ _ =>
  cases Q with | mk Q Qid Qcomp _ _ _ _ _ =>
  cases P with | mk P _ _ =>
  cases Q with | mk Q _ _ =>
  dsimp at h
  subst Q
  have h : Pid = Qid := funext fun a => (hiP a).trans (hiQ a).symm
  subst Qid
  have h : @Pcomp = @Qcomp := by
    funext a b c f g
    exact (hmP f g).trans (hmQ f g).symm
  subst Qcomp
  rfl

private theorem strict_ext {B C : Cat₂} {P Q : StrictPseudofunctor B C}
    (ho : P.obj = Q.obj)
    (hf : ∀ {a b} (f : a ⟶ b), HEq (P.map f) (Q.map f))
    (hη : ∀ {a b} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) :
    P = Q :=
  strict_ext_raw (raw_ext (P := P.toPrelaxFunctorStruct) (Q := Q.toPrelaxFunctorStruct) ho hf hη)

section Congruence

variable {C : Cat₂}

private theorem id_heq {a b : C.α} (h : a = b) : HEq (𝟙 a) (𝟙 b) := by
  subst b
  rfl

private theorem id₂_heq {a b a' b' : C.α} {f : a ⟶ b} {g : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq f g) : HEq (𝟙 f) (𝟙 g) := by
  subst a' b'
  cases eq_of_heq h
  rfl

private theorem vcomp_heq {a b a' b' : C.α}
    {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'} {θ' : g' ⟶ h'}
    (hη : HEq η η') (hθ : HEq θ θ') : HEq (η ≫ θ) (η' ≫ θ') := by
  subst a' b'
  exact heq_comp (eq_of_heq hf) (eq_of_heq hg) (eq_of_heq hh) hη hθ

private theorem left_heq {a b c a' b' c' : C.α}
    {f : a ⟶ b} {f' : a' ⟶ b'} {g h : b ⟶ c} {g' h' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {η : g ⟶ h} {η' : g' ⟶ h'} (hη : HEq η η') : HEq (f ◁ η) (f' ◁ η') := by
  subst a' b' c'
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hη
  rfl

private theorem right_heq {a b c a' b' c' : C.α}
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} {h : b ⟶ c} {h' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    {η : f ⟶ g} {η' : f' ⟶ g'} (hη : HEq η η') : HEq (η ▷ h) (η' ▷ h') := by
  subst a' b' c'
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hη
  rfl

variable {B : Cat₂} (F : StrictPseudofunctor B C)

private theorem map_left_heq {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    HEq (F.map₂ (f ◁ η)) (F.map f ◁ F.map₂ η) := by
  rw [Pseudofunctor.map₂_whisker_left]
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

private theorem map_right_heq {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    HEq (F.map₂ (η ▷ h)) (F.map₂ η ▷ F.map h) := by
  rw [Pseudofunctor.map₂_whisker_right]
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

end Congruence

private def spine : OrientalHom (v 0) (v 3) where
  val := ([0, 1, 2, 3] : List (Fin 4)).toFinset
  mem_left := by decide
  mem_right := by decide
  mem_range := by decide

private def spineTo13 : spine ⟶ facePath 0 1 3 := ⟨by decide⟩
private def spineTo23 : spine ⟶ facePath 0 2 3 := ⟨by decide⟩

private theorem cell_change {C : Cat₂} (F : StrictPseudofunctor (oriental 3) C)
    {i j : Oriental 3} {f g f' g' : OrientalHom i j} (hf : f = f') (hg : g = g')
    (η : f ⟶ g) (η' : f' ⟶ g') : HEq (F.map₂ η) (F.map₂ η') := by
  subst f' g'
  rw [Subsingleton.elim η η']

set_option maxHeartbeats 5000000 in
private theorem tetra_ext {C : Cat₂} {F G : StrictPseudofunctor (oriental 3) C}
    (ho : ∀ i, F.obj i = G.obj i)
    (h01 : HEq (F.map (side 0 1)) (G.map (side 0 1)))
    (h02 : HEq (F.map (side 0 2)) (G.map (side 0 2)))
    (h03 : HEq (F.map (side 0 3)) (G.map (side 0 3)))
    (h12 : HEq (F.map (side 1 2)) (G.map (side 1 2)))
    (h13 : HEq (F.map (side 1 3)) (G.map (side 1 3)))
    (h23 : HEq (F.map (side 2 3)) (G.map (side 2 3)))
    (h012 : HEq (F.map₂ (face 0 1 2)) (G.map₂ (face 0 1 2)))
    (h013 : HEq (F.map₂ (face 0 1 3)) (G.map₂ (face 0 1 3)))
    (h023 : HEq (F.map₂ (face 0 2 3)) (G.map₂ (face 0 2 3)))
    (h123 : HEq (F.map₂ (face 1 2 3)) (G.map₂ (face 1 2 3))) : F = G := by
  have hc {i j k : Oriental 3} {f : OrientalHom i j} {g : OrientalHom j k}
      (hf : HEq (F.map f) (G.map f)) (hg : HEq (F.map g) (G.map g)) :
      HEq (F.map (orientalComp f g)) (G.map (orientalComp f g)) := by
    change HEq (F.map (f ≫ g)) (G.map (f ≫ g))
    rw [F.map_comp, G.map_comp]
    exact heq_comp (ho i) (ho j) (ho k) hf hg
  have hcomp (i j k : Fin 4) (hij : i ≤ j) (hjk : j ≤ k)
      (hf : HEq (F.map (side i j hij)) (G.map (side i j hij)))
      (hg : HEq (F.map (side j k hjk)) (G.map (side j k hjk))) :
      HEq (F.map (facePath i j k hij hjk)) (G.map (facePath i j k hij hjk)) := by
    rw [eq_facePath]
    exact hc hf hg
  have hA := hcomp 0 1 2 (by decide) (by decide) h01 h12
  have hB := hcomp 0 1 3 (by decide) (by decide) h01 h13
  have hC := hcomp 0 2 3 (by decide) (by decide) h02 h23
  have hD := hcomp 1 2 3 (by decide) (by decide) h12 h23
  have hFull : HEq (F.map spine) (G.map spine) := by
    rw [show spine = orientalComp (side 0 1) (facePath 1 2 3) by decide]
    exact hc h01 hD
  have hm {i j : Oriental 3} (f : OrientalHom i j) : HEq (F.map f) (G.map f) := by
    fin_cases i <;> fin_cases j <;> fin_cases f
    all_goals first
      | assumption
      | change HEq (F.map (𝟙 _)) (G.map (𝟙 _))
        rw [F.map_id, G.map_id]
        exact id_heq (ho _)
  have he {i j : Oriental 3} (f : OrientalHom i j) :
      HEq (F.map₂ (𝟙 f)) (G.map₂ (𝟙 f)) := by
    rw [F.map₂_id, G.map₂_id]
    exact id₂_heq (ho i) (ho j) (hm f)
  have hl : HEq (F.map₂ spineTo13) (G.map₂ spineTo13) := by
    let l := @Bicategory.whiskerLeft (Oriental 3) _ (v 0) (v 1) (v 3)
      (side 0 1) (facePath 1 2 3) (side 1 3) (face 1 2 3)
    refine (cell_change F (by decide) (by decide) spineTo13 l).trans ?_
    refine (map_left_heq F _ _).trans ?_
    refine (left_heq (ho (v 0)) (ho (v 1)) (ho (v 3)) h01 hD h13 h123).trans ?_
    exact (map_left_heq G _ _).symm.trans (cell_change G (by decide) (by decide) l spineTo13)
  have hr : HEq (F.map₂ spineTo23) (G.map₂ spineTo23) := by
    let r := @Bicategory.whiskerRight (Oriental 3) _ (v 0) (v 2) (v 3)
      (facePath 0 1 2) (side 0 2) (face 0 1 2) (side 2 3)
    refine (cell_change F (by decide) (by decide) spineTo23 r).trans ?_
    refine (map_right_heq F _ _).trans ?_
    refine (right_heq (ho (v 0)) (ho (v 2)) (ho (v 3)) hA h02 h23 h012).trans ?_
    exact (map_right_heq G _ _).symm.trans (cell_change G (by decide) (by decide) r spineTo23)
  have hd : HEq (F.map₂ (spineTo13 ≫ face 0 1 3)) (G.map₂ (spineTo13 ≫ face 0 1 3)) := by
    rw [F.map₂_comp, G.map₂_comp]
    exact vcomp_heq (ho (v 0)) (ho (v 3)) hFull hB h03 hl h013
  apply strict_ext (funext ho) hm
  intro i j f g η
  change Oriental 3 at i j
  change OrientalHom i j at f g
  fin_cases i <;> fin_cases j <;> fin_cases f <;> fin_cases g
  all_goals first
    | exact (Tetra.false_cell η (by decide)).elim
    | exact h012 | exact h013 | exact h023 | exact h123 | exact hl | exact hr | exact hd
    | exact he _

private def unitCell {C : Cat₂} {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    𝟙 a ≫ f ⟶ g :=
  eqToHom (Bicategory.Strict.id_comp f) ≫ η

private theorem unitCell_heq {C : Cat₂} {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (unitCell η) η := eqToHom_comp_heq _ _

private theorem map_unitCell_heq {C D : Cat₂} (F : StrictPseudofunctor C D)
    {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (F.map₂ (unitCell η)) (F.map₂ η) := by
  rw [unitCell, F.map₂_comp, PrelaxFunctor.map₂_eqToHom]
  exact eqToHom_comp_heq _ _

/-- Repeating the source vertex lets the three parallel arrows occupy a chain
of paths from vertex 0 to vertex 3. -/
private def chain {C : Cat₂} {a b : C.α} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) : StrictPseudofunctor (oriental 3) C :=
  Tetra.make {
    a := a
    b := a
    c := a
    d := b
    f01 := 𝟙 a
    f02 := 𝟙 a
    f03 := h
    f12 := 𝟙 a
    f13 := g
    f23 := f
    t012 := unitCell (𝟙 (𝟙 a))
    t013 := unitCell θ
    t023 := unitCell (η ≫ θ)
    t123 := unitCell η
    coherence := by
      simp only [unitCell, Category.comp_id, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom,
        Bicategory.eqToHom_whiskerRight, id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso,
        eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
  }

private theorem chain_natural {C D : Cat₂} (F : StrictPseudofunctor C D)
    {a b : C.α} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    StrictPseudofunctor.comp (chain η θ) F = chain (F.map₂ η) (F.map₂ θ) := by
  apply tetra_ext
  · intro i
    change Oriental 3 at i
    fin_cases i <;> rfl
  · exact heq_of_eq (F.map_id a)
  · exact heq_of_eq (F.map_id a)
  · rfl
  · exact heq_of_eq (F.map_id a)
  · rfl
  · rfl
  · change HEq (F.map₂ (unitCell (𝟙 (𝟙 a)))) (unitCell (𝟙 (𝟙 (F.obj a))))
    refine (map_unitCell_heq F _).trans ?_
    rw [F.map₂_id, F.map_id]
    exact (unitCell_heq _).symm
  · exact (map_unitCell_heq F θ).trans (unitCell_heq (F.map₂ θ)).symm
  · change HEq (F.map₂ (unitCell (η ≫ θ))) (unitCell (F.map₂ η ≫ F.map₂ θ))
    exact (map_unitCell_heq F _).trans
      ((heq_of_eq (F.map₂_comp η θ)).trans (unitCell_heq _).symm)
  · exact (map_unitCell_heq F η).trans (unitCell_heq (F.map₂ η)).symm

private def pointProbe {C : Cat₂} (a : C.α) : StrictPseudofunctor (oriental 3) C :=
  chain (𝟙 (𝟙 a)) (𝟙 (𝟙 a))

private def arrowProbe {C : Cat₂} {a b : C.α} (f : a ⟶ b) :
    StrictPseudofunctor (oriental 3) C :=
  chain (𝟙 f) (𝟙 f)

private def cellProbe {C : Cat₂} {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    StrictPseudofunctor (oriental 3) C :=
  chain (𝟙 f) η

private theorem pointProbe_natural {C D : Cat₂} (F : StrictPseudofunctor C D) (a : C.α) :
    StrictPseudofunctor.comp (pointProbe a) F = pointProbe (F.obj a) := by
  rw [pointProbe, chain_natural F (𝟙 (𝟙 a)) (𝟙 (𝟙 a))]
  simp only [F.map₂_id]
  exact congrArg (fun f : F.obj a ⟶ F.obj a => chain (𝟙 f) (𝟙 f)) (F.map_id a)

private theorem arrowProbe_natural {C D : Cat₂} (F : StrictPseudofunctor C D)
    {a b : C.α} (f : a ⟶ b) :
    StrictPseudofunctor.comp (arrowProbe f) F = arrowProbe (F.map f) := by
  rw [arrowProbe, chain_natural F (𝟙 f) (𝟙 f)]
  simp only [F.map₂_id, arrowProbe]

private theorem cellProbe_natural {C D : Cat₂} (F : StrictPseudofunctor C D)
    {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    StrictPseudofunctor.comp (cellProbe η) F = cellProbe (F.map₂ η) := by
  rw [cellProbe, chain_natural F (𝟙 f) η]
  simp only [F.map₂_id, cellProbe]

private def leftProbe {C : Cat₂} {a b c : C.α} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : StrictPseudofunctor (oriental 3) C :=
  Tetra.make {
    a := a
    b := b
    c := b
    d := c
    f01 := f
    f02 := f
    f03 := f ≫ h
    f12 := 𝟙 b
    f13 := h
    f23 := g
    t012 := eqToHom (Bicategory.Strict.comp_id f)
    t013 := 𝟙 _
    t023 := f ◁ η
    t123 := unitCell η
    coherence := by
      simp only [unitCell, Category.comp_id, whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom,
        Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc]
  }

private def rightProbe {C : Cat₂} {a b c : C.α} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) : StrictPseudofunctor (oriental 3) C :=
  Tetra.make {
    a := a
    b := a
    c := b
    d := c
    f01 := 𝟙 a
    f02 := g
    f03 := g ≫ h
    f12 := f
    f13 := f ≫ h
    f23 := h
    t012 := unitCell η
    t013 := unitCell (η ▷ h)
    t023 := 𝟙 _
    t123 := 𝟙 _
    coherence := by
      simp only [unitCell, whiskerLeft_id, comp_whiskerRight, Bicategory.eqToHom_whiskerRight,
        eqToHom_trans_assoc, Category.id_comp, Category.comp_id]
  }

private abbrev tetraObj : OrientalSubcat := ⟨oriental 3, 3, rfl⟩

private abbrev Transformation (C D : Cat₂) :=
  refinedDuskinNerve.obj C ⟶ refinedDuskinNerve.obj D

private def act {C D : Cat₂} (τ : Transformation C D) (X : OrientalSubcat)
    (A : X.obj ⟶ C) : X.obj ⟶ D :=
  τ.app (op X) A

private theorem act_natural {C D : Cat₂} (τ : Transformation C D)
    {X Y : OrientalSubcat} (K : X.obj ⟶ Y.obj) (A : Y.obj ⟶ C) :
    act τ X (StrictPseudofunctor.comp K A) =
      StrictPseudofunctor.comp K (act τ Y A) := by
  have hn := τ.naturality (ObjectProperty.homMk (P := isOriental) K).op
  exact congrArg (fun m => m A) hn

private def liftObj {C D : Cat₂} (τ : Transformation C D) (a : C.α) : D.α :=
  (act τ tetraObj (pointProbe a)).obj (v 0)

private theorem liftObj_eval {C D : Cat₂} (τ : Transformation C D)
    (X : OrientalSubcat) (A : X.obj ⟶ C) (a : X.obj) :
    liftObj τ (A.obj a) = (act τ X A).obj a := by
  have hn := act_natural τ (X := tetraObj) (Y := X) (pointProbe a) A
  rw [pointProbe_natural A a] at hn
  exact congrArg (fun F : oriental 3 ⟶ D => F.obj (v 0)) hn

private def transportArrow {D : Cat₂} {a b a' b' : D.α} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) : a' ⟶ b' := by
  subst a' b'
  exact f

private theorem transportArrow_heq {D : Cat₂} {a b a' b' : D.α} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) : HEq (transportArrow ha hb f) f := by
  subst a' b'
  rfl

private def liftMap {C D : Cat₂} (τ : Transformation C D) {a b : C.α}
    (f : a ⟶ b) : liftObj τ a ⟶ liftObj τ b :=
  transportArrow (liftObj_eval τ tetraObj (arrowProbe f) (v 0)).symm
    (liftObj_eval τ tetraObj (arrowProbe f) (v 3)).symm
    ((act τ tetraObj (arrowProbe f)).map (side 0 3))

private theorem liftMap_read {C D : Cat₂} (τ : Transformation C D) {a b : C.α}
    (f : a ⟶ b) : HEq (liftMap τ f) ((act τ tetraObj (arrowProbe f)).map (side 0 3)) := by
  exact transportArrow_heq _ _ _

private theorem liftMap_eval {C D : Cat₂} (τ : Transformation C D)
    (X : OrientalSubcat) (A : X.obj ⟶ C) {a b : X.obj} (f : a ⟶ b) :
    HEq (liftMap τ (A.map f)) ((act τ X A).map f) := by
  have hn := act_natural τ (X := tetraObj) (Y := X) (arrowProbe f) A
  rw [arrowProbe_natural A f] at hn
  refine (liftMap_read τ (A.map f)).trans ?_
  rw [hn]
  rfl

private def transportCell {D : Cat₂} {a b a' b' : D.α} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g')
    (η : f ⟶ g) : f' ⟶ g' := by
  subst a' b'
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact η

private theorem transportCell_heq {D : Cat₂} {a b a' b' : D.α} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g')
    (η : f ⟶ g) : HEq (transportCell ha hb hf hg η) η := by
  subst a' b'
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

set_option maxHeartbeats 1000000 in
private theorem liftCellSource {C D : Cat₂} (τ : Transformation C D) {a b : C.α}
    {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (liftMap τ f) ((act τ tetraObj (cellProbe η)).map (facePath 0 2 3)) := by
  let L := act τ tetraObj (cellProbe η)
  have H := liftMap_eval τ tetraObj (cellProbe η) (facePath 0 2 3)
  change HEq (liftMap τ (𝟙 a ≫ f)) (L.map (facePath 0 2 3)) at H
  exact (heq_of_eq (congrArg (fun z => liftMap τ z) (Bicategory.Strict.id_comp f))).symm.trans H

set_option maxHeartbeats 1000000 in
private theorem liftCellTarget {C D : Cat₂} (τ : Transformation C D) {a b : C.α}
    {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (liftMap τ g) ((act τ tetraObj (cellProbe η)).map (side 0 3)) := by
  have he := liftMap_eval τ tetraObj (cellProbe η) (side 0 3)
  change HEq (liftMap τ g) ((act τ tetraObj (cellProbe η)).map (side 0 3)) at he
  exact he

set_option maxHeartbeats 1000000 in
private def liftCell {C D : Cat₂} (τ : Transformation C D) {a b : C.α}
    {f g : a ⟶ b} (η : f ⟶ g) :
    @Quiver.Hom (liftObj τ a ⟶ liftObj τ b) inferInstance (liftMap τ f) (liftMap τ g) := by
  let L := act τ tetraObj (cellProbe η)
  have ha : liftObj τ a = L.obj (v 0) := liftObj_eval τ tetraObj (cellProbe η) (v 0)
  have hb : liftObj τ b = L.obj (v 3) := liftObj_eval τ tetraObj (cellProbe η) (v 3)
  exact @transportCell D (L.obj (v 0)) (L.obj (v 3)) (liftObj τ a) (liftObj τ b)
    ha.symm hb.symm (L.map (facePath 0 2 3)) (L.map (side 0 3)) (liftMap τ f) (liftMap τ g)
    (liftCellSource τ η).symm (liftCellTarget τ η).symm (L.map₂ (face 0 2 3))

private theorem liftCell_read {C D : Cat₂} (τ : Transformation C D) {a b : C.α}
    {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (liftCell τ η) ((act τ tetraObj (cellProbe η)).map₂ (face 0 2 3)) := by
  unfold liftCell
  apply transportCell_heq

private theorem probe_cell_map {C D : Cat₂} (F : StrictPseudofunctor C D)
    {a b : C.α} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (F.map₂ ((cellProbe η).map₂ (face 0 2 3))) (F.map₂ η) := by
  exact (map_unitCell_heq F _).trans (heq_of_eq (congrArg (fun z => F.map₂ z)
    (Category.id_comp η)))

set_option maxHeartbeats 1000000 in
private theorem liftCell_eval {C D : Cat₂} (τ : Transformation C D)
    (X : OrientalSubcat) (A : X.obj ⟶ C) {a b : X.obj} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (liftCell τ (A.map₂ η)) ((act τ X A).map₂ η) := by
  have hn := act_natural τ (X := tetraObj) (Y := X) (cellProbe η) A
  rw [cellProbe_natural A η] at hn
  refine (liftCell_read τ (A.map₂ η)).trans ?_
  rw [hn]
  exact probe_cell_map (act τ X A) η

/-- The maps on objects, arrows, and cells recovered from a natural transformation. -/
private abbrev liftedRaw {C D : Cat₂} (τ : Transformation C D) : PrelaxFunctorStruct C D where
  obj := liftObj τ
  map := liftMap τ
  map₂ := liftCell τ

private theorem raw_comp_ext {B C D : Cat₂} (A : StrictPseudofunctor B C)
    (P : PrelaxFunctorStruct C D) (G : StrictPseudofunctor B D)
    (ho : ∀ a, P.obj (A.obj a) = G.obj a)
    (hf : ∀ {a b : B} (f : a ⟶ b), HEq (P.map (A.map f)) (G.map f))
    (hη : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ (A.map₂ η)) (G.map₂ η)) :
    A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct := by
  apply raw_ext (B := B) (C := D)
  · exact funext ho
  · intro a b f
    exact hf f
  · intro a b f g η
    exact hη η

set_option maxHeartbeats 1000000 in
private theorem eval_raw {C D : Cat₂} (τ : Transformation C D)
    (X : OrientalSubcat) (A : X.obj ⟶ C) :
    A.toPrelaxFunctorStruct.comp (liftedRaw τ) = (act τ X A).toPrelaxFunctorStruct := by
  refine raw_comp_ext (B := X.obj) A (liftedRaw τ) (act τ X A) ?_ ?_ ?_
  · exact liftObj_eval τ X A
  · intro a b f
    dsimp only [liftedRaw]
    exact liftMap_eval τ X A f
  · intro a b f g η
    dsimp only [liftedRaw]
    exact liftCell_eval τ X A η

private theorem raw_cell_congr {C D : Cat₂} (P : PrelaxFunctorStruct C D)
    {a b : C.α} {f g f' g' : a ⟶ b} {η : f ⟶ g} {η' : f' ⟶ g'}
    (hf : f = f') (hg : g = g') (he : HEq η η') : HEq (P.map₂ η) (P.map₂ η') := by
  subst f' g'
  cases eq_of_heq he
  rfl

section Laws

-- Each strict functor law can be checked on the image of a suitable tetrahedron.

variable {C D : Cat₂}

private theorem test_map_id (P : PrelaxFunctorStruct C D)
    (A : oriental 3 ⟶ C) (G : oriental 3 ⟶ D)
    (hcomp : A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct) (a : Oriental 3) :
    P.map (𝟙 (A.obj a)) = 𝟙 (P.obj (A.obj a)) := by
  let law (P : PrelaxFunctorStruct (oriental 3) D) := P.map (𝟙 a) = 𝟙 (P.obj a)
  have he : P.map (A.map (𝟙 a)) = 𝟙 (P.obj (A.obj a)) :=
    (congrArg law hcomp).mpr (G.map_id a)
  exact (congrArg (fun z => P.map z) (A.map_id a)).symm.trans he

private theorem test_map_comp (P : PrelaxFunctorStruct C D)
    (A : oriental 3 ⟶ C) (G : oriental 3 ⟶ D)
    (hcomp : A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct) {a b c : Oriental 3}
    (f : a ⟶ b) (g : b ⟶ c) :
    P.map (A.map f ≫ A.map g) = P.map (A.map f) ≫ P.map (A.map g) := by
  let law (P : PrelaxFunctorStruct (oriental 3) D) := P.map (f ≫ g) = P.map f ≫ P.map g
  have he : P.map (A.map (f ≫ g)) = P.map (A.map f) ≫ P.map (A.map g) :=
    (congrArg law hcomp).mpr (G.map_comp f g)
  exact (congrArg (fun z => P.map z) (A.map_comp f g)).symm.trans he

private theorem test_cell_id (P : PrelaxFunctorStruct C D)
    (A : oriental 3 ⟶ C) (G : oriental 3 ⟶ D)
    (hcomp : A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct) {a b : Oriental 3} (f : a ⟶ b) :
    P.map₂ (𝟙 (A.map f)) = 𝟙 (P.map (A.map f)) := by
  let law (P : PrelaxFunctorStruct (oriental 3) D) := P.map₂ (𝟙 f) = 𝟙 (P.map f)
  have he : P.map₂ (A.map₂ (𝟙 f)) = 𝟙 (P.map (A.map f)) :=
    (congrArg law hcomp).mpr (G.map₂_id f)
  exact (congrArg (fun z => P.map₂ z) (A.map₂_id f)).symm.trans he

private theorem test_cell_comp (P : PrelaxFunctorStruct C D)
    (A : oriental 3 ⟶ C) (G : oriental 3 ⟶ D)
    (hcomp : A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct) {a b : Oriental 3}
    {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    P.map₂ (A.map₂ η ≫ A.map₂ θ) = P.map₂ (A.map₂ η) ≫ P.map₂ (A.map₂ θ) := by
  let law (P : PrelaxFunctorStruct (oriental 3) D) := P.map₂ (η ≫ θ) = P.map₂ η ≫ P.map₂ θ
  have he : P.map₂ (A.map₂ (η ≫ θ)) = P.map₂ (A.map₂ η) ≫ P.map₂ (A.map₂ θ) :=
    (congrArg law hcomp).mpr (G.map₂_comp η θ)
  exact (congrArg (fun z => P.map₂ z) (A.map₂_comp η θ)).symm.trans he

private theorem test_cell_left (P : PrelaxFunctorStruct C D)
    (A : oriental 3 ⟶ C) (G : oriental 3 ⟶ D)
    (hcomp : A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct) {a b c : Oriental 3}
    (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    HEq (P.map₂ (A.map f ◁ A.map₂ η)) (P.map (A.map f) ◁ P.map₂ (A.map₂ η)) := by
  let law (P : PrelaxFunctorStruct (oriental 3) D) := HEq (P.map₂ (f ◁ η)) (P.map f ◁ P.map₂ η)
  have he := (congrArg law hcomp).mpr (map_left_heq G f η)
  exact (raw_cell_congr P (A.map_comp f g) (A.map_comp f h)
    (map_left_heq A f η)).symm.trans he

private theorem test_cell_right (P : PrelaxFunctorStruct C D)
    (A : oriental 3 ⟶ C) (G : oriental 3 ⟶ D)
    (hcomp : A.toPrelaxFunctorStruct.comp P = G.toPrelaxFunctorStruct) {a b c : Oriental 3}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    HEq (P.map₂ (A.map₂ η ▷ A.map h)) (P.map₂ (A.map₂ η) ▷ P.map (A.map h)) := by
  let law (P : PrelaxFunctorStruct (oriental 3) D) := HEq (P.map₂ (η ▷ h)) (P.map₂ η ▷ P.map h)
  have he := (congrArg law hcomp).mpr (map_right_heq G η h)
  exact (raw_cell_congr P (A.map_comp f h) (A.map_comp g h)
    (map_right_heq A η h)).symm.trans he

variable (τ : Transformation C D)

set_option maxHeartbeats 1000000 in
private theorem lift_id (a : C.α) : liftMap τ (𝟙 a) = 𝟙 (liftObj τ a) := by
  let A := pointProbe a
  have H := test_map_id (C := C) (D := D) (liftedRaw τ) A (act τ tetraObj A)
    (eval_raw (C := C) (D := D) τ tetraObj A) (v 0)
  dsimp only [liftedRaw] at H
  change liftMap τ (𝟙 a) = 𝟙 (liftObj τ a) at H
  exact H

set_option maxHeartbeats 1000000 in
private theorem lift_comp {a b c : C.α} (f : a ⟶ b) (g : b ⟶ c) :
    liftMap τ (f ≫ g) = liftMap τ f ≫ liftMap τ g := by
  let A := leftProbe f (𝟙 g)
  have H := test_map_comp (C := C) (D := D) (liftedRaw τ) A (act τ tetraObj A)
    (eval_raw (C := C) (D := D) τ tetraObj A)
    (side 0 1) (side 1 3)
  dsimp only [liftedRaw] at H
  change liftMap τ (f ≫ g) = liftMap τ f ≫ liftMap τ g at H
  exact H

set_option maxHeartbeats 1000000 in
private theorem lift_cell_id {a b : C.α} (f : a ⟶ b) :
    liftCell τ (𝟙 f) = 𝟙 (liftMap τ f) := by
  let A := arrowProbe f
  have H := test_cell_id (C := C) (D := D) (liftedRaw τ) A (act τ tetraObj A)
    (eval_raw (C := C) (D := D) τ tetraObj A) (side 0 3)
  dsimp only [liftedRaw] at H
  change liftCell τ (𝟙 f) = 𝟙 (liftMap τ f) at H
  exact H

set_option maxHeartbeats 1000000 in
private theorem lift_cell_comp {a b : C.α} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    liftCell τ (η ≫ θ) = liftCell τ η ≫ liftCell τ θ := by
  have transfer {s t : a ⟶ b} {η' : s ⟶ t} {θ' : t ⟶ h}
      (hs : s = f) (ht : t = g) (hη : HEq η' η) (hθ : HEq θ' θ)
      (H : liftCell τ (η' ≫ θ') = liftCell τ η' ≫ liftCell τ θ') :
      liftCell τ (η ≫ θ) = liftCell τ η ≫ liftCell τ θ := by
    subst s t
    cases eq_of_heq hη
    cases eq_of_heq hθ
    exact H
  let A := chain η θ
  have H := test_cell_comp (C := C) (D := D) (liftedRaw τ) A (act τ tetraObj A)
    (eval_raw (C := C) (D := D) τ tetraObj A)
    spineTo13 (face 0 1 3)
  dsimp only [liftedRaw] at H
  change liftCell τ ((𝟙 a ◁ unitCell η) ≫ unitCell θ) =
    liftCell τ (𝟙 a ◁ unitCell η) ≫ liftCell τ (unitCell θ) at H
  exact transfer (by simp only [Bicategory.Strict.id_comp]) (Bicategory.Strict.id_comp g)
    ((Tetra.id_whisker_heq (unitCell η)).trans (unitCell_heq η)) (unitCell_heq θ) H

set_option maxHeartbeats 1000000 in
private theorem lift_cell_left {a b c : C.α} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    HEq (liftCell τ (f ◁ η)) (liftMap τ f ◁ liftCell τ η) := by
  have transfer {s : b ⟶ c} {η' : s ⟶ h} (hs : s = g) (he : HEq η' η)
      (H : HEq (liftCell τ (f ◁ η')) (liftMap τ f ◁ liftCell τ η')) :
      HEq (liftCell τ (f ◁ η)) (liftMap τ f ◁ liftCell τ η) := by
    subst s
    cases eq_of_heq he
    exact H
  let A := leftProbe f η
  have H := test_cell_left (C := C) (D := D) (liftedRaw τ) A (act τ tetraObj A)
    (eval_raw (C := C) (D := D) τ tetraObj A)
    (side 0 1) (face 1 2 3)
  dsimp only [liftedRaw] at H
  change HEq (liftCell τ (f ◁ unitCell η)) (liftMap τ f ◁ liftCell τ (unitCell η)) at H
  exact transfer (Bicategory.Strict.id_comp g) (unitCell_heq η) H

set_option maxHeartbeats 1000000 in
private theorem lift_cell_right {a b c : C.α} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    HEq (liftCell τ (η ▷ h)) (liftCell τ η ▷ liftMap τ h) := by
  have transfer {s : a ⟶ b} {η' : s ⟶ g} (hs : s = f) (he : HEq η' η)
      (H : HEq (liftCell τ (η' ▷ h)) (liftCell τ η' ▷ liftMap τ h)) :
      HEq (liftCell τ (η ▷ h)) (liftCell τ η ▷ liftMap τ h) := by
    subst s
    cases eq_of_heq he
    exact H
  let A := rightProbe η h
  have H := test_cell_right (C := C) (D := D) (liftedRaw τ) A (act τ tetraObj A)
    (eval_raw (C := C) (D := D) τ tetraObj A)
    (face 0 1 2) (side 2 3)
  dsimp only [liftedRaw] at H
  change HEq (liftCell τ (unitCell η ▷ h)) (liftCell τ (unitCell η) ▷ liftMap τ h) at H
  exact transfer (Bicategory.Strict.id_comp f) (unitCell_heq η) H

set_option maxHeartbeats 1000000 in
private def lift : C ⟶ D :=
  StrictPseudofunctor.mk'' (B := C.α) (C := D.α) {
    toPrelaxFunctor := {
      toPrelaxFunctorStruct := liftedRaw τ
      map₂_id := by
        intro a b f
        exact lift_cell_id τ f
      map₂_comp := by
        intro a b f g h η θ
        exact lift_cell_comp τ η θ
    }
    map_id := by
      intro a
      exact lift_id τ a
    map_comp := by
      intro a b c f g
      exact lift_comp τ f g
    map₂_whisker_left := by
      intro a b c f g h η
      apply eq_of_heq
      simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      exact lift_cell_left τ f η
    map₂_whisker_right := by
      intro a b c f g η h
      apply eq_of_heq
      simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      exact lift_cell_right τ η h
  }

end Laws

set_option maxHeartbeats 1000000 in
private theorem nerve_full : refinedDuskinNerve.Full := by
  constructor
  intro C D τ
  refine ⟨lift τ, ?_⟩
  ext X S
  change StrictPseudofunctor.comp S (lift τ) = act τ X.unop S
  apply strict_ext_raw (B := X.unop.obj) (C := D)
  change S.toPrelaxFunctorStruct.comp (liftedRaw τ) = (act τ X.unop S).toPrelaxFunctorStruct
  exact eval_raw τ X.unop S

set_option maxHeartbeats 1000000 in
private theorem nerve_faithful : refinedDuskinNerve.Faithful := by
  constructor
  intro C D F G e
  have cmp (S : oriental 3 ⟶ C) :
      StrictPseudofunctor.comp S F = StrictPseudofunctor.comp S G :=
    congrArg (fun τ : Transformation C D => act τ tetraObj S) e
  apply strict_ext (B := C) (C := D)
  · funext a
    exact congrArg (fun T : oriental 3 ⟶ D => T.obj (v 0)) (cmp (pointProbe a))
  · intro a b f
    change HEq ((StrictPseudofunctor.comp (arrowProbe f) F).map (side 0 3))
      ((StrictPseudofunctor.comp (arrowProbe f) G).map (side 0 3))
    rw [cmp (arrowProbe f)]
  · intro a b f g η
    refine (probe_cell_map F η).symm.trans ?_
    refine HEq.trans ?_ (probe_cell_map G η)
    change HEq ((StrictPseudofunctor.comp (cellProbe η) F).map₂ (face 0 2 3))
      ((StrictPseudofunctor.comp (cellProbe η) G).map₂ (face 0 2 3))
    rw [cmp (cellProbe η)]

end OMA.S_mo_450893

open OMA.S_mo_450893 in
theorem OMA.solution : type_of% @OMA.S_mo_450893.main :=
  ⟨nerve_full, nerve_faithful⟩
