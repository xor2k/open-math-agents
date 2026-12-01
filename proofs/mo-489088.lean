import OMAStatements.S_mo_489088

open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q _ hQ D Dadj hadj a _
  constructor
  · intro x hx
    let u := D ⟨a • (x : E), hx⟩
    let v := a • D x
    have hOn : Set.EqOn (inner A u) (inner A v) (Q : Set E) := by
      intro y hy
      change inner A (D ⟨a • (x : E), hx⟩) y = inner A (a • D x) y
      rw [hadj ⟨a • (x : E), hx⟩ ⟨y, hy⟩, inner_op_smul_left,
        inner_op_smul_left, hadj x ⟨y, hy⟩]
    have hEq := Continuous.ext_on hQ (innerSL (A := A) u).continuous
      (innerSL (A := A) v).continuous hOn
    have hInner : inner A u (u - v) = inner A v (u - v) := congrFun hEq (u - v)
    apply sub_eq_zero.mp
    apply (inner_self (A := A)).mp
    change inner A (u - v) (u - v) = 0
    rw [CStarModule.inner_sub_left, hInner, sub_self]
  · intro L
    let W := P.comap (L a).toLinearMap ⊓ P
    let first : W →ₗ[ℂ] P :=
      ((L a).toLinearMap.comp W.subtype).codRestrict P fun x => x.property.1
    let second : W →ₗ[ℂ] P := Submodule.inclusion inf_le_right
    refine ⟨D.comp first - (L a).toLinearMap.comp (D.comp second), fun x => rfl, ?_⟩
    intro C hC
    exact LinearMap.ext hC
