import OMAStatements.S_mo_449731

open OMA.S_mo_449731
open CategoryTheory

namespace OMA.Mo449731

inductive Point where
  | star

inductive Two where
  | first
  | second

instance : Category Point where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp := by intros; apply Subsingleton.elim
  comp_id := by intros; apply Subsingleton.elim
  assoc := by intros; rfl

instance : Category Two where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp := by intros; apply Subsingleton.elim
  comp_id := by intros; apply Subsingleton.elim
  assoc := by intros; rfl

abbrev base : Cat.{0, 0} := Cat.of Point

abbrev total : BasedCategory.{0, 0} base where
  obj := Two
  p :=
    { obj := fun _ => Point.star
      map := fun _ => PUnit.unit
      map_id := by intros; rfl
      map_comp := by intros; rfl }

lemma homLift {a a' : total.obj} {b b' : base}
    (f : b ⟶ b') (g : a ⟶ a') : total.p.IsHomLift f g := by
  cases b
  cases b'
  have hf : f = total.p.map g := Subsingleton.elim (α := PUnit) _ _
  rw [hf]
  exact Functor.IsHomLift.map g

lemma stronglyCartesian {a a' : total.obj} {b b' : base}
    (f : b ⟶ b') (g : a ⟶ a') : total.p.IsStronglyCartesian f g := by
  let : total.p.IsHomLift f g := homLift f g
  refine ⟨?_⟩
  intro c h k _
  refine ⟨PUnit.unit, ⟨homLift _ _, Subsingleton.elim (α := PUnit) _ _⟩, ?_⟩
  intro l _
  exact Subsingleton.elim (α := PUnit) _ _

def chooseLift (source : total.obj) : Cleavage total :=
  fun _ _ f =>
    { source := source
      hom := PUnit.unit
      isCartesian := stronglyCartesian f _ }

lemma fibered : total.p.IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a b f
  exact ⟨Two.first, PUnit.unit, stronglyCartesian f _⟩

end OMA.Mo449731

open OMA.Mo449731

theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  refine ⟨base, total, total, chooseLift Two.first, chooseLift Two.second,
    BasedFunctor.id total, fibered, fibered, ?_, ?_⟩
  · intro a a' b b' f g hg
    exact hg
  · refine ⟨Two.first, Point.star, 𝟙 Point.star, ?_⟩
    intro h
    have e : Two.first = Two.second := congrArg Arrow.left h
    cases e
