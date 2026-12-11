import OMAStatements.S_mo_207014

open CategoryTheory
open OMA.S_mo_207014

namespace OMA.Mo207014

private structure Obj where
  level : ℤ
  bit : Bool

private instance : SmallCategory Obj where
  Hom a b := PLift (a.level = b.level)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

private instance (a b : Obj) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (a.level = b.level)))

private def thinFunctor (f : Obj → Obj)
    (hf : ∀ a b, a.level = b.level → (f a).level = (f b).level) :
    Obj ⥤ Obj where
  obj := f
  map g := ⟨hf _ _ g.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def up : Obj ⥤ Obj :=
  thinFunctor (fun a => ⟨a.level + 1, if a.level + 1 < 0 then a.bit else false⟩)
    (fun _ _ h => congrArg (· + 1) h)

private def down : Obj ⥤ Obj :=
  thinFunctor (fun a => ⟨a.level - 1, false⟩)
    (fun _ _ h => congrArg (· - 1) h)

private def flip : Obj ⥤ Obj :=
  thinFunctor (fun a => ⟨a.level, if a.level < 0 then !a.bit else a.bit⟩)
    (fun _ _ h => h)

private def thinAdjunction (F G : Obj ⥤ Obj)
    (h₁ : ∀ a, a.level = (G.obj (F.obj a)).level)
    (h₂ : ∀ a, (F.obj (G.obj a)).level = a.level) : F ⊣ G where
  unit := { app := fun a => ⟨h₁ a⟩, naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit := { app := fun a => ⟨h₂ a⟩, naturality := fun _ _ _ => Subsingleton.elim _ _ }
  left_triangle_components _ := Subsingleton.elim _ _
  right_triangle_components _ := Subsingleton.elim _ _

private abbrev X : E where
  C := Discrete ℕ
  S := Discrete.functor (fun n => ⟨n + 1⟩)

private abbrev Y : E where
  C := Obj
  S := up

private theorem goodY (b : Bool) : Good b Y := by
  refine ⟨down, down, ⟨thinAdjunction down up ?_ ?_⟩,
    ⟨thinAdjunction up down ?_ ?_⟩, fun _ => rfl⟩ <;>
    intro a <;> dsimp [up, down, thinFunctor] <;> omega

private theorem flipComm : up ⋙ flip = flip ⋙ up := by
  refine CategoryTheory.Functor.ext (fun a => ?_) ?_
  · change (⟨a.level + 1, if a.level + 1 < 0 then
      !(if a.level + 1 < 0 then a.bit else false) else
      (if a.level + 1 < 0 then a.bit else false)⟩ : Obj) =
      ⟨a.level + 1, if a.level + 1 < 0 then
        (if a.level < 0 then !a.bit else a.bit) else false⟩
    by_cases h : a.level + 1 < 0
    · have ha : a.level < 0 := by omega
      simp [h, ha]
    · simp [h]
  · intros
    apply Subsingleton.elim

private def hMap : Map X Y where
  f := Discrete.functor (fun n : ℕ => (⟨(n : ℤ), false⟩ : Obj))
  comm := by
    refine CategoryTheory.Functor.ext (fun a => ?_) ?_
    · change (⟨((a.as + 1 : ℕ) : ℤ), false⟩ : Obj) =
        ⟨(a.as : ℤ) + 1, if (a.as : ℤ) + 1 < 0 then false else false⟩
      simp
    · intros
      apply Subsingleton.elim

private theorem fixed (a : Obj) (h : flip.obj a = a) : 0 ≤ a.level := by
  by_contra! hn
  have hh := congrArg Obj.bit h
  change (if a.level < 0 then !a.bit else a.bit) = a.bit at hh
  rw [if_pos hn] at hh
  cases hb : a.bit <;> simp [hb] at hh

private theorem noReflection (b : Bool) : ¬ Reflects b := by
  intro hr
  obtain ⟨R, ⟨F, G, ⟨adj⟩, _, _⟩, i, univ⟩ := hr X
  obtain ⟨g, hg, unique⟩ := univ Y (goodY b) hMap
  let k : Map R Y := ⟨g.f ⋙ flip, by
    change R.S ⋙ (g.f ⋙ flip) = (g.f ⋙ flip) ⋙ up
    rw [← Functor.assoc, g.comm, Functor.assoc, flipComm, ← Functor.assoc]⟩
  have kEq : k = g := unique k (by
    change i.f ⋙ (g.f ⋙ flip) = hMap.f
    rw [← Functor.assoc, hg]
    refine CategoryTheory.Functor.ext (fun a => ?_) ?_
    · change (⟨(a.as : ℤ), if (a.as : ℤ) < 0 then !false else false⟩ : Obj) =
        ⟨(a.as : ℤ), false⟩
      simp
    · intros
      apply Subsingleton.elim)
  have nonneg (a : R.C) : 0 ≤ (g.f.obj a).level :=
    fixed _ (congrArg (fun m : Map R Y => m.f.obj a) kEq)
  let a := i.f.obj (⟨0⟩ : Discrete ℕ)
  have ha : (g.f.obj a).level = 0 :=
    congrArg (fun f : X.C ⥤ Y.C => (f.obj (⟨0⟩ : Discrete ℕ)).level) hg
  have hs : (g.f.obj (R.S.obj (F.obj a))).level = (g.f.obj (F.obj a)).level + 1 :=
    congrArg (fun f : R.C ⥤ Y.C => (f.obj (F.obj a)).level) g.comm
  have he : (g.f.obj a).level = (g.f.obj (R.S.obj (F.obj a))).level :=
    (g.f.map (adj.unit.app a)).down
  have hn := nonneg (F.obj a)
  omega

end OMA.Mo207014

theorem OMA.solution : type_of% @OMA.S_mo_207014.main :=
  ⟨OMA.Mo207014.noReflection true, OMA.Mo207014.noReflection false⟩
