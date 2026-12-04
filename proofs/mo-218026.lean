import OMAStatements.S_mo_218026

open OMA.S_mo_218026
open CategoryTheory

universe u

namespace MO218026Counterexample

structure Chaotic (A : Type u) where
  val : A

instance (A : Type u) : SmallCategory (Chaotic A) where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp := by
    intro X Y f
    cases f <;> rfl
  comp_id := by
    intro X Y f
    cases f <;> rfl
  assoc := by
    intros
    rfl

instance {A : Type u} [Subsingleton A] : Subsingleton (Chaotic A) where
  allEq := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (fun x : A => (⟨x⟩ : Chaotic A)) (Subsingleton.elim a b)

def between {X A : Type u} [SmallCategory X] (F G : X ⥤ Chaotic A) : F ⟶ G where
  app _ := PUnit.unit
  naturality := by
    intros
    rfl

lemma natTrans_eq {X A : Type u} [SmallCategory X] {F G : X ⥤ Chaotic A}
    (α β : F ⟶ G) : α = β := by
  apply CategoryTheory.NatTrans.ext
  funext x
  exact @Subsingleton.elim PUnit.{u + 1} inferInstance _ _

lemma gcf_to_subsingleton {A B : Type u} [Subsingleton B]
    (p : Chaotic A ⥤ Chaotic B) : GCF p := by
  unfold GCF
  intro X instX e b α
  have h : e ⋙ p = b :=
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (by
      intro x y f
      exact @Subsingleton.elim PUnit.{u + 1} inferInstance _ _)
  refine ⟨e, h, 𝟙 e, natTrans_eq _ _, ?_⟩
  intro t k ψ hψ
  let i : e ≅ t :=
    { hom := between e t
      inv := between t e
      hom_inv_id := natTrans_eq _ _
      inv_hom_id := natTrans_eq _ _ }
  exact ⟨i, natTrans_eq _ _, natTrans_eq _ _⟩

abbrev PointCat := Chaotic PUnit.{u + 1}

abbrev PairCat := Chaotic (ULift.{u} Bool)

def selectFalse : PointCat.{u} ⥤ PairCat.{u} :=
  (CategoryTheory.Functor.const PointCat.{u}).obj ⟨⟨false⟩⟩

def toPoint : PairCat.{u} ⥤ PointCat.{u} :=
  (CategoryTheory.Functor.const PairCat.{u}).obj ⟨PUnit.unit⟩

lemma selectFalse_not_gcf : ¬ GCF selectFalse.{u} := by
  intro h
  unfold GCF at h
  let e : PointCat.{u} ⥤ PointCat.{u} := 𝟭 _
  let b : PointCat.{u} ⥤ PairCat.{u} :=
    (CategoryTheory.Functor.const PointCat.{u}).obj ⟨⟨true⟩⟩
  rcases h PointCat.{u} e b (between b (e ⋙ selectFalse)) with ⟨s, hs, _⟩
  have bad := congrArg
    (fun F : PointCat.{u} ⥤ PairCat.{u} => (F.obj ⟨PUnit.unit⟩).val.down) hs
  change false = true at bad
  cases bad

end MO218026Counterexample

open MO218026Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) := by
  intro h
  exact selectFalse_not_gcf
    (h _ _ _ selectFalse toPoint (gcf_to_subsingleton toPoint)
      (gcf_to_subsingleton (selectFalse ⋙ toPoint)))
