import OMAStatements.S_mo_473540

open OMA.S_mo_473540
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_473540.main := by
  let : Subsingleton Classes :=
    ⟨fun a b => Quot.inductionOn a (fun X => Quot.inductionOn b (fun Y =>
      Quot.sound ⟨eqToIso (Subsingleton.elim X Y)⟩))⟩
  constructor
  · let M : Base := Discrete.mk ()
    refine ⟨M, ⟨NatIso.ofComponents (fun X => ?_) (fun {X Y} f => ?_)⟩⟩
    · change Classes ≅ (X.unop ⟶ M)
      refine
        { hom := TypeCat.ofHom (fun _ => eqToHom (Subsingleton.elim X.unop M))
          inv := TypeCat.ofHom (fun _ => (Quot.mk _ (SingleObj.star _) : Classes))
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      · ext x
        exact Subsingleton.elim _ _
      · ext x
        exact Subsingleton.elim _ _
    · ext x
      change @Eq (Y.unop ⟶ M) _ _
      exact Subsingleton.elim _ _
  · rintro ⟨E, ⟨e⟩⟩
    let i := e.app (Opposite.op E)
    change Unit ≅ (E ⟶ E) at i
    have h (x y : E ⟶ E) : x = y := by
      have hx := congrArg (fun f => f x) i.inv_hom_id
      have hy := congrArg (fun f => f y) i.inv_hom_id
      exact hx.symm.trans ((congrArg i.hom (Subsingleton.elim (i.inv x) (i.inv y))).trans hy)
    have h01 : (Multiplicative.ofAdd (0 : ZMod 2)) = Multiplicative.ofAdd 1 :=
      h (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
    exact zero_ne_one (congrArg Multiplicative.toAdd h01)
