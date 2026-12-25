import OMAStatements.S_mo_459645

/- Finite function Hopf algebras on the cyclic four-group and Klein group. A four-point relabeling identifies underlying complex algebras, but no bijection intertwines group coproducts. This obstructs Hopf identification, without deciding arbitrary comodule equivalence. -/
open OMA.S_mo_459645

theorem OMA.solution : type_of% @OMA.S_mo_459645.main := by
  let a := Fintype.equivOfCardEq (α := ZMod 2 × ZMod 2) (β := ZMod 4) (by decide)
  constructor
  · exact ⟨{
      toFun := fun f => f ∘ a
      invFun := fun f => f ∘ a.symm
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp
      map_mul' := by intros; rfl
      map_add' := by intros; rfl }⟩
  · rintro ⟨e,h⟩
    have add (x y) : e (x+y) = e x + e y := by
      by_contra ne
      have g := h (fun t => if t = e (x+y) then 1 else 0) x y
      simp [Ne.symm ne] at g
    have twice : ∀ x : ZMod 2 × ZMod 2, x+x = 0 := by decide
    obtain ⟨x,hx⟩ := e.surjective 1
    obtain ⟨y,hy⟩ := e.surjective 0
    have b := add x x
    have c := add y y
    rw [twice,hx] at b
    rw [twice,hy] at c
    exact (by decide : (1:ZMod 4)+1 ≠ 0+0) (b.symm.trans c)
