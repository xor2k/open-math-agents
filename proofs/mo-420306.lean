import OMAStatements.S_mo_420306

open OMA.S_mo_420306
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e he
  let g : X → X := fun x => e.symm ((e x).1, origin)
  have hg : ∀ x, f (g x) = origin := by
    intro x
    rw [← he (g x)]
    change (e (e.symm ((e x).1, origin))).2 = origin
    rw [e.apply_symm_apply]
  have hgc : Continuous g := by
    change Continuous (fun x : X => e.symm ((e x).1, origin))
    fun_prop
  let r : C(X, {x : X // f x = origin}) :=
    ⟨fun x => ⟨g x, hg x⟩, hgc.subtype_mk hg⟩
  have hr : ∀ x : {x : X // f x = origin}, r x.val = x := by
    intro x
    apply Subtype.ext
    change e.symm ((e x.val).1, origin) = x.val
    have hx : (e x.val).2 = origin := (he x.val).trans x.property
    exact (congrArg (fun t => e.symm ((e x.val).1, t)) hx.symm).trans
      (e.symm_apply_apply x.val)
  refine ⟨r, hr, ?_⟩
  intro H
  let i : C({x : X // f x = origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact hr x
  have hmap : H.map (TopCat.ofHom r).op ≫ H.map (TopCat.ofHom i).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, hcomp]
    simp
  have hleft : Function.LeftInverse (H.map (TopCat.ofHom i).op) (specialisation r H) := by
    intro x
    exact congrArg (fun k => k x) hmap
  exact hleft.injective
