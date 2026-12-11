import OMAStatements.S_mo_333751

namespace OMA.Mo333751

open OMA.S_mo_333751

universe u v w

variable {k : Type u} [Field k] {G : Type v} [LieRing G] [LieAlgebra k G]
variable {V : Type w} [AddCommGroup V] [Module k V] [LieRingModule G V]
  [LieModule k G V]

private def toLift (f : V →ₗ⁅k,G⁆ G) : Lift k G V :=
  ⟨f.toLinearMap.comp (LinearMap.snd k G V), by
    constructor
    · intro x
      change f 0 = 0
      exact map_zero f
    · intro x y m n
      change f (⁅x,n⁆ - ⁅y,m⁆) = ⁅x,f n⁆ - ⁅y,f m⁆
      rw [map_sub, f.map_lie, f.map_lie]⟩

private def fromLift (d : Lift k G V) : V →ₗ⁅k,G⁆ G where
  toLinearMap := d.val.comp (LinearMap.inr k G V)
  map_lie' := by
    intro x m
    change d.val (0, ⁅x,m⁆) = ⁅x,d.val (0,m)⁆
    simpa using d.property.2 x 0 0 m

private theorem lift_apply (d : Lift k G V) (x : G) (m : V) :
    d.val (x,m) = d.val (0,m) := by
  have h : (x,m) = (x, (0 : V)) + ((0 : G), m) := by simp
  calc
    d.val (x,m) = d.val ((x, (0 : V)) + ((0 : G), m)) := congrArg d.val h
    _ = d.val (0,m) := by rw [map_add, d.property.1 x, zero_add]

private def liftEquiv : (V →ₗ⁅k,G⁆ G) ≃ Lift k G V where
  toFun := toLift
  invFun := fromLift
  left_inv f := by
    ext m
    rfl
  right_inv d := by
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x, m⟩
    exact (lift_apply d x m).symm

end OMA.Mo333751

theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intro k _ G _ _ V _ _ _ _
  refine ⟨⟨OMA.Mo333751.liftEquiv, ?_⟩, leibniz_lie⟩
  intros
  rfl
