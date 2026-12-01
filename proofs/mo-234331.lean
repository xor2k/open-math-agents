import OMAStatements.S_mo_234331

namespace OMA.P_mo_234331

open OMA.S_mo_234331

universe u v

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

private def leftAction (B : L →ₗ[R] L →ₗ[R] L) (x : L) : Module.End R (R × L) :=
  (0 : R × L →ₗ[R] R).prod ((B x).comp (LinearMap.snd R R L))

private def rightAction (x : L) : Module.End R (R × L) :=
  (0 : R × L →ₗ[R] R).prod ((LinearMap.fst R R L).smulRight x)

private def freeAction (B : L →ₗ[R] L →ₗ[R] L) : F R L →ₐ[R] Module.End R (R × L) :=
  FreeAlgebra.lift R (Sum.elim (leftAction B) rightAction)

@[simp] private theorem freeAction_l (B : L →ₗ[R] L →ₗ[R] L) (x : L) :
    freeAction B (l R x) = leftAction B x := by
  simp [freeAction, l]

@[simp] private theorem freeAction_r (B : L →ₗ[R] L →ₗ[R] L) (x : L) :
    freeAction B (r R x) = rightAction x := by
  simp [freeAction, r]

@[simp] private theorem leftAction_apply (B : L →ₗ[R] L →ₗ[R] L) (x : L) (z : R × L) :
    leftAction B x z = (0, B x z.2) := rfl

@[simp] private theorem rightAction_apply (x : L) (z : R × L) :
    rightAction x z = (0, z.1 • x) := rfl

private theorem freeAction_respects (B : L →ₗ[R] L →ₗ[R] L)
    (h : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    ⦃a b : F R L⦄ (hab : Rel B a b) : freeAction B a = freeAction B b := by
  cases hab <;> apply LinearMap.ext <;> intro z
  case la => simp [map_add]
  case ra => simp [smul_add]
  case ls => simp
  case rs a x => simp [smul_comm z.1 a]
  case ll x y => simp [Module.End.mul_apply, h x y z.2]
  case lr => simp [Module.End.mul_apply]
  case rr => simp [Module.End.mul_apply]

private def rightInclusion (B : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] U B where
  toFun := rightGen B
  map_add' x y := by
    simpa [rightGen] using RingQuot.mkAlgHom_rel R (Rel.ra (B := B) x y)
  map_smul' a x := by
    simpa [rightGen] using RingQuot.mkAlgHom_rel R (Rel.rs (B := B) a x)

end OMA.P_mo_234331

open OMA.P_mo_234331 OMA.S_mo_234331 in
theorem OMA.solution : type_of% @OMA.S_mo_234331.main := by
  intro R _ L _ _ B h
  let action : U B →ₐ[R] Module.End R (R × L) :=
    RingQuot.liftAlgHom R ⟨freeAction B, freeAction_respects B h⟩
  let project : U B →ₗ[R] L :=
    (LinearMap.snd R R L).comp ((LinearMap.applyₗ (R := R) (1, 0)).comp action.toLinearMap)
  refine ⟨⟨rightInclusion B, project, fun _ ↦ rfl, ?_, ?_⟩, ?_⟩
  · intro x
    change (action (rightGen B x) (1, 0)).2 = x
    simp [action, rightGen]
  · intro x y
    change rightGen B (B x y) = leftGen B x * rightGen B y - rightGen B y * leftGen B x
    simpa [leftGen, rightGen] using RingQuot.mkAlgHom_rel R (Rel.lr (B := B) x y)
  · rintro ⟨x, hx⟩ ⟨j, hj, hbracket⟩
    apply hx (hj ?_)
    rw [hbracket, sub_self, map_zero]
