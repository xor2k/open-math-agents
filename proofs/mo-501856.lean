import OMAStatements.S_mo_501856
import Mathlib

namespace OMA_Helpers

theorem conj {N G : Type} [Group N] [Group G] (φ : G →* MulAut N) (g : G) (n m : N)
    (h : φ g n = m) :
    (SemidirectProduct.inr g : SemidirectProduct N G φ) * SemidirectProduct.inl n *
      (SemidirectProduct.inr g : SemidirectProduct N G φ)⁻¹ = SemidirectProduct.inl m := by
  rw [← h, SemidirectProduct.inl_aut, map_inv]

theorem left_mul {N G : Type} [Group N] [Group G] (φ : G →* MulAut N)
    (x y : SemidirectProduct N G φ) (h : φ x.right y.left = y.left) :
    (x * y).left = x.left * y.left := by
  rw [SemidirectProduct.mul_left, h]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_501856.main := by
  intro K I _ _ χ φ
  refine ⟨⟨SemidirectProduct.inl_injective, SemidirectProduct.rightHom_surjective, ?_⟩, ?_⟩
  · intro g t
    exact OMA_Helpers.conj φ g _ _ rfl
  · intro P hP
    refine ⟨⟨{ toFun := fun x => (x.1.left, ⟨x.1.right, x.2⟩)
               invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
               left_inv := fun x => rfl
               right_inv := fun y => rfl }⟩, ?_⟩
    intro x y hx _
    refine ⟨OMA_Helpers.left_mul φ x y ?_, rfl⟩
    have h : χ x.right = 1 := hP hx
    change Multiplicative.ofAdd ((χ x.right).1 * Multiplicative.toAdd y.left) = y.left
    rw [h]
    simp
