import OMAStatements.S_mo_36576

open OMA.S_mo_36576
open CategoryTheory Simplicial Opposite

theorem OMA.solution : type_of% @OMA.S_mo_36576.main := by
  intro X Y p
  constructor
  · intro h b y i
    exact h (SimplexCategory.const ⦋0⦌ b i) y
  · intro h a b f y
    let g : ⦋0⦌ ⟶ a := SimplexCategory.const ⦋0⦌ a 0
    have hg : Function.Bijective (restrict p g (y := Y.map f.op y)) :=
      h a (Y.map f.op y) 0
    have hgf : Function.Bijective (restrict p (g ≫ f) (y := y)) := by
      have heq : g ≫ f = SimplexCategory.const ⦋0⦌ b (f.toOrderHom 0) :=
        SimplexCategory.const_comp ⦋0⦌ f 0
      rw [heq]
      exact h b y (f.toOrderHom 0)
    have hy : Y.map (g ≫ f).op y = Y.map g.op (Y.map f.op y) := by
      simp only [op_comp, Functor.map_comp] <;> rfl
    let e : Fiber p (Y.map (g ≫ f).op y) ≃ Fiber p (Y.map g.op (Y.map f.op y)) :=
      Equiv.subtypeEquivRight (fun _ => by rw [hy])
    have hcomp :
        restrict p g (y := Y.map f.op y) ∘ restrict p f (y := y) =
          e ∘ restrict p (g ≫ f) (y := y) := by
      funext x
      apply Subtype.ext
      change X.map g.op (X.map f.op x.val) = X.map (g ≫ f).op x.val
      simp only [op_comp, Functor.map_comp] <;> rfl
    have hb : Function.Bijective
        (restrict p g (y := Y.map f.op y) ∘ restrict p f (y := y)) := by
      rw [hcomp]
      exact e.bijective.comp hgf
    exact Function.Bijective.of_comp_left hb hg.injective
