import OMAStatements.S_mo_376110
open CategoryTheory HomotopicalAlgebra

namespace FiberedCounterexample

universe u

private inductive Total (restricted : Bool) : Type u
  | lower
  | upper

private def level {r : Bool} : Total.{u} r → ULift.{u} Bool
  | .lower => ⟨false⟩
  | .upper => ⟨true⟩

private def clip {r : Bool} (a b : Total.{u} r) (label : Bool) : Bool :=
  match a, b with
  | .lower, .upper => if r then false else label
  | _, _ => label

private def Edge {r : Bool} (a b : Total.{u} r) :=
  { f : (level a ⟶ level b) × Bool // clip a b f.2 = f.2 }

private lemma clip_comp {r : Bool} {a b c : Total.{u} r}
    (f : level a ⟶ level b) (g : level b ⟶ level c) (x y : Bool) :
    clip a c (x && y) = (clip a b x && clip b c y) := by
  have hf := leOfHom f
  have hg := leOfHom g
  cases a <;> cases b <;> cases c <;> cases r <;>
    simp_all [clip, level, Bool.le_iff_imp]

private def edgeComp {r : Bool} {a b c : Total.{u} r}
    (f : Edge a b) (g : Edge b c) : Edge a c :=
  ⟨(f.1.1 ≫ g.1.1, f.1.2 && g.1.2), by
    rw [clip_comp f.1.1 g.1.1, f.2, g.2]⟩

private lemma edge_ext {r : Bool} {a b : Total.{u} r} {f g : Edge a b}
    (h : f.1.2 = g.1.2) : f = g :=
  Subtype.ext (Prod.ext (Subsingleton.elim _ _) h)

private instance (r : Bool) : Category.{u} (Total.{u} r) where
  Hom := Edge
  id a := ⟨(𝟙 (level a), true), by cases a <;> rfl⟩
  comp := edgeComp
  id_comp f := edge_ext rfl
  comp_id f := edge_ext (Bool.and_true _)
  assoc f g h := edge_ext (Bool.and_assoc _ _ _)

private def projection (r : Bool) : Total.{u} r ⥤ ULift.{u} Bool where
  obj := level
  map f := f.1.1

private def switch {r : Bool} (s : Bool) : Total.{u} r → Total.{u} s
  | .lower => .lower
  | .upper => .upper

private lemma level_switch {r : Bool} (s : Bool) (a : Total.{u} r) :
    level (switch s a) = level a := by cases a <;> rfl

private lemma clip_clip {r : Bool} (a b : Total.{u} r) (x : Bool) :
    clip a b (clip a b x) = clip a b x := by
  cases a <;> cases b <;> cases r <;> rfl

private def relabel (r s : Bool) : Total.{u} r ⥤ Total.{u} s where
  obj := switch s
  map {a b} f := ⟨(by rw [level_switch, level_switch]; exact f.1.1,
      clip (switch s a) (switch s b) f.1.2), clip_clip _ _ _⟩
  map_id a := edge_ext (by cases a <;> rfl)
  map_comp {a b c} f g := edge_ext (by
    change clip (switch s a) (switch s c) (f.1.2 && g.1.2) =
      (clip (switch s a) (switch s b) f.1.2 &&
        clip (switch s b) (switch s c) g.1.2)
    apply clip_comp
    · rw [level_switch, level_switch]
      exact f.1.1
    · rw [level_switch, level_switch]
      exact g.1.1)

private lemma relabel_projection (r s : Bool) :
    relabel.{u} r s ⋙ projection s = projection r :=
  CategoryTheory.Functor.ext (level_switch s) (fun _ _ _ => Subsingleton.elim _ _)

private lemma relabel_retract :
    relabel.{u} true false ⋙ relabel false true = 𝟭 (Total.{u} true) := by
  refine CategoryTheory.Functor.ext (fun a => ?_) ?_
  · cases a <;> rfl
  · intro a b f
    cases a <;> cases b <;>
      change (relabel false true).map ((relabel true false).map f) = (𝟙 _) ≫ f ≫ 𝟙 _ <;>
      rw [Category.id_comp, Category.comp_id] <;> apply edge_ext
    all_goals first | rfl | exact f.2

private lemma lift_of_thin {r : Bool} {a b : Total.{u} r}
    (f : level a ⟶ level b) (φ : a ⟶ b) : (projection r).IsHomLift f φ := by
  have h : (projection r).map φ = f := Subsingleton.elim _ _
  rw [← h]
  exact IsHomLift.map (projection r) φ

private def freeEdge {a b : Total.{u} false} (f : level a ⟶ level b) (x : Bool) :
    a ⟶ b :=
  ⟨(f, x), by cases a <;> cases b <;> rfl⟩

private lemma strongLift (a b : Total.{u} false) (f : level a ⟶ level b) :
    (projection false).IsStronglyCartesian f (freeEdge f true) := by
  let := lift_of_thin f (freeEdge f true)
  constructor
  intro c g φ _
  refine ⟨freeEdge g φ.1.2, ⟨lift_of_thin g _, edge_ext (Bool.and_true _)⟩, ?_⟩
  intro χ hχ
  apply edge_ext
  have h := congrArg (fun t : c ⟶ b => t.1.2) hχ.2
  change (χ.1.2 && true) = φ.1.2 at h
  change χ.1.2 = φ.1.2
  simpa only [Bool.and_true] using h

private lemma bigFibered : (projection.{u} false).IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro b R f
  rcases R with ⟨_|_⟩
  · exact ⟨.lower, freeEdge f true, strongLift .lower b f⟩
  · exact ⟨.upper, freeEdge f true, strongLift .upper b f⟩

private lemma smallNotFibered : ¬ (projection.{u} true).IsFibered := by
  intro h
  let a : Total.{u} true := .lower
  let b : Total.{u} true := .upper
  let f : level a ⟶ level b := homOfLE (by decide)
  obtain ⟨c, φ, hφ⟩ := Functor.IsPreFibered.exists_isCartesian' (p := projection true)
    (a := b) f
  have hc : level c = level a :=
    @IsHomLift.domain_eq _ _ _ _ (projection true) _ _ _ _ f φ hφ.toIsHomLift
  have e : c = a := by
    cases c with
    | lower => rfl
    | upper => exact Bool.noConfusion (congrArg ULift.down hc)
  subst c
  let z : a ⟶ a := ⟨(𝟙 (level a), false), rfl⟩
  let _ := lift_of_thin f φ
  obtain ⟨χ, _, uniq⟩ := Functor.IsCartesian.universal_property
    (p := projection true) f (φ := φ) (self := hφ) φ
  have hid : (𝟙 a) = χ := uniq _ ⟨lift_of_thin _ _, Category.id_comp _⟩
  have hz : z = χ := uniq _ ⟨lift_of_thin _ _, edge_ext (by
    change (false && φ.1.2) = φ.1.2
    exact φ.2)⟩
  exact Bool.noConfusion (congrArg (fun t : a ⟶ a => t.1.2) (hid.trans hz.symm))

private def base : Cat.{u, u} := Cat.of (ULift.{u} Bool)

private def sliceObject (r : Bool) : Over (base.{u}) :=
  Over.mk (Cat.Hom.ofFunctor (C := Cat.of (Total.{u} r)) (D := base.{u})
    (projection.{u} r))

private def inclusion : sliceObject.{u} true ⟶ sliceObject false :=
  Over.homMk (U := sliceObject true) (V := sliceObject false)
    (show Cat.of (Total.{u} true) ⟶ Cat.of (Total.{u} false) from Cat.Hom.ofFunctor (relabel true false))
    (by apply Cat.Hom.ext; exact relabel_projection _ _)

private def collapse : sliceObject.{u} false ⟶ sliceObject true :=
  Over.homMk (U := sliceObject false) (V := sliceObject true)
    (show Cat.of (Total.{u} false) ⟶ Cat.of (Total.{u} true) from Cat.Hom.ofFunctor (relabel false true))
    (by apply Cat.Hom.ext; exact relabel_projection _ _)

private lemma retract_eq : inclusion.{u} ≫ collapse = 𝟙 (sliceObject true) := by
  apply Over.OverMorphism.ext
  apply Cat.Hom.ext
  exact relabel_retract

private lemma fibrantRetract {C : Type*} [Category C] [ModelCategory C]
    {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X)
    (hy : IsFibrant Y) : IsFibrant X := by
  open Limits in
  change Fibration (terminal.from X)
  apply (fibration_iff _).2
  have hr : RetractArrow (Limits.terminal.from X) (Limits.terminal.from Y) := {
    i := Arrow.homMk i (𝟙 _) (Limits.terminalIsTerminal.hom_ext _ _)
    r := Arrow.homMk r (𝟙 _) (Limits.terminalIsTerminal.hom_ext _ _)
    retract := Arrow.hom_ext _ _ h (by simp) }
  exact (fibrations C).of_retract hr ((fibration_iff _).1 hy)

end FiberedCounterexample

open FiberedCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376110.main) := by
  intro h
  obtain ⟨M, hM⟩ := h base
  let _ := M
  exact smallNotFibered ((hM (sliceObject true)).2
    (fibrantRetract inclusion collapse retract_eq
      ((hM (sliceObject false)).1 (show (projection false).IsFibered from bigFibered))))
