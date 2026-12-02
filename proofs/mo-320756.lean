import OMAStatements.S_mo_320756

open CategoryTheory CategoryTheory.Limits

namespace OMA.Mo320756

private def countFunctor : Type ⥤ Type where
  obj X := X × ℕ
  map f := TypeCat.ofHom fun p => (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

private def countMonad : Monad Type where
  toFunctor := countFunctor
  η :=
    { app := fun _ => TypeCat.ofHom fun x => (x, 0)
      naturality := fun _ _ _ => rfl }
  μ :=
    { app := fun _ => TypeCat.ofHom fun p => (p.1.1, p.2 + p.1.2)
      naturality := fun _ _ _ => rfl }
  assoc X := by
    apply (TypeCat.homEquiv (X := ((X × ℕ) × ℕ) × ℕ)).injective
    funext p
    change (p.1.1.1, p.2 + (p.1.2 + p.1.1.2)) =
      (p.1.1.1, (p.2 + p.1.2) + p.1.1.2)
    rw [Nat.add_assoc]
  left_unit X := by
    apply (TypeCat.homEquiv (X := X × ℕ)).injective
    funext p
    change (p.1, 0 + p.2) = p
    rw [Nat.zero_add]
  right_unit X := rfl

private abbrev K := Kleisli countMonad

private def eval {X Y : K} (f : X ⟶ Y) (x : X.of) : Y.of × ℕ :=
  (f.of : X.of ⟶ Y.of × ℕ) x

private def arrow {X Y : K} (f : X.of → Y.of × ℕ) : X ⟶ Y :=
  ⟨TypeCat.ofHom f⟩

private theorem eval_comp {W X Y : K} (f : W ⟶ X) (g : X ⟶ Y) (w : W.of) :
    eval (f ≫ g) w = ((eval g (eval f w).1).1, (eval f w).2 + (eval g (eval f w).1).2) :=
  rfl

private theorem ext_arrow {X Y : K} {f g : X ⟶ Y}
    (h : ∀ x, eval f x = eval g x) : f = g := by
  apply Kleisli.hom_ext
  exact TypeCat.homEquiv.injective (funext h)

private theorem hasEqualizers : HasEqualizers K := by
  let {X Y : K} {f g : X ⟶ Y} : HasLimit (parallelPair f g) := by
    let E : K := Kleisli.mk countMonad { x : X.of // eval f x = eval g x }
    let ι : E ⟶ X := arrow fun x => (x.val, 0)
    let t : Fork f g := Fork.ofι ι (by
      apply ext_arrow
      intro x
      rw [eval_comp, eval_comp]
      change ((eval f x.val).1, 0 + (eval f x.val).2) =
        ((eval g x.val).1, 0 + (eval g x.val).2)
      rw [x.property])
    refine HasLimit.mk ⟨t, Fork.IsLimit.mk' t (fun s => ?_)⟩
    -- Cancellation of the incoming count forces agreement at the image point.
    have hs (w : s.pt.of) : eval f (eval s.ι w).1 = eval g (eval s.ι w).1 := by
      have h := congrArg (fun k : s.pt ⟶ Y => eval k w) s.condition
      rw [eval_comp, eval_comp] at h
      have hPoint := congrArg (fun p : Y.of × ℕ => p.1) h
      have hCount := congrArg (fun p : Y.of × ℕ => p.2) h
      exact Prod.ext hPoint (Nat.add_left_cancel hCount)
    let l : s.pt ⟶ E := arrow fun w => (⟨(eval s.ι w).1, hs w⟩, (eval s.ι w).2)
    refine ⟨l, ?_, ?_⟩
    · apply ext_arrow
      intro w
      rw [eval_comp]
      rfl
    · intro m hm
      apply ext_arrow
      intro w
      have h := congrArg (fun k : s.pt ⟶ X => eval k w) hm
      change eval (m ≫ ι) w = eval s.ι w at h
      rw [eval_comp] at h
      change (((eval m w).1).val, (eval m w).2) = eval s.ι w at h
      exact Prod.ext (Subtype.ext (congrArg (fun p : X.of × ℕ => p.1) h))
        (congrArg (fun p : X.of × ℕ => p.2) h)
  exact hasEqualizers_of_hasLimit_parallelPair K

private theorem noTerminal {X : K} (t : IsTerminal X) : False := by
  let U : K := Kleisli.mk countMonad PUnit
  let x := (eval (t.from U) PUnit.unit).1
  let f : U ⟶ X := arrow fun _ => (x, 0)
  let g : U ⟶ X := arrow fun _ => (x, 1)
  have h := congrArg (fun k : U ⟶ X => (eval k PUnit.unit).2) (t.hom_ext f g)
  exact Nat.zero_ne_one h

end OMA.Mo320756

theorem OMA.solution : type_of% @OMA.S_mo_320756.main := by
  open OMA.Mo320756 in
  refine ⟨Type, CategoryTheory.types, countMonad, hasEqualizers, ⟨fun e => ?_⟩⟩
  let : HasTerminal countMonad.Algebra := ⟨fun F => Monad.hasLimit_of_comp_forget_hasLimit F⟩
  let : HasTerminal (Kleisli countMonad) := hasTerminal_of_equivalence e.functor
  exact noTerminal terminalIsTerminal
