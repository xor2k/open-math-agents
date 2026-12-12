import OMAStatements.S_mo_278429

open scoped TensorProduct

namespace OMA.Mo278429

private def pairing {R M N P : Type} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] (f : M ⊗[R] N →+ P) : M →+ N →+ P where
  toFun m := f.comp ((TensorProduct.mk R M N m).toAddMonoidHom)
  map_zero' := by
    ext n
    change f (0 ⊗ₜ[R] n) = 0
    rw [TensorProduct.zero_tmul, map_zero]
  map_add' m m' := by
    ext n
    change f ((m + m') ⊗ₜ[R] n) = f (m ⊗ₜ[R] n) + f (m' ⊗ₜ[R] n)
    rw [TensorProduct.add_tmul, map_add]

private def liftNat {M N P : Type} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] (f : M →+ N →+ P) : M ⊗[ℕ] N →+ P :=
  TensorProduct.liftAddHom f (fun r m n => by
    change f (r • m) n = f m (r • n)
    simp only [map_nsmul, AddMonoidHom.nsmul_apply])

private def liftInt {M N P : Type} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (f : M →+ N →+ P) : M ⊗[ℤ] N →+ P :=
  TensorProduct.liftAddHom f (fun r m n => by
    change f (r • m) n = f m (r • n)
    simp only [map_zsmul, AddMonoidHom.zsmul_apply])

private theorem tensorAgree {R M N P : Type} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module R N] (f g : M ⊗[R] N →+ P)
    (h : ∀ m n, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) (x : M ⊗[R] N) :
    f x = g x :=
  x.induction_on (by simp) h (fun x y hx hy => by rw [map_add, map_add, hx, hy])

end OMA.Mo278429

theorem OMA.solution : type_of% @OMA.S_mo_278429.main := by
  constructor
  · intro M N L _ _ _
    refine ⟨{
      toFun := OMA.Mo278429.pairing
      invFun := OMA.Mo278429.liftNat
      left_inv := ?_
      right_inv := ?_ }, fun _ _ _ => rfl⟩
    · intro f
      apply AddMonoidHom.ext
      apply OMA.Mo278429.tensorAgree
      intro m n
      simp only [OMA.Mo278429.liftNat, TensorProduct.liftAddHom_tmul]
      rfl
    · intro f
      apply AddMonoidHom.ext
      intro m
      apply AddMonoidHom.ext
      intro n
      change OMA.Mo278429.liftNat f (m ⊗ₜ[ℕ] n) = f m n
      exact TensorProduct.liftAddHom_tmul _ _ _ _
  · intro M N _ _
    let forward : M ⊗[ℕ] N →+ M ⊗[ℤ] N :=
      OMA.Mo278429.liftNat (OMA.Mo278429.pairing (AddMonoidHom.id (M ⊗[ℤ] N)))
    let back : M ⊗[ℤ] N →+ M ⊗[ℕ] N :=
      OMA.Mo278429.liftInt (OMA.Mo278429.pairing (AddMonoidHom.id (M ⊗[ℕ] N)))
    have hf (m : M) (n : N) : forward (m ⊗ₜ[ℕ] n) = m ⊗ₜ[ℤ] n :=
      TensorProduct.liftAddHom_tmul _ _ _ _
    have hb (m : M) (n : N) : back (m ⊗ₜ[ℤ] n) = m ⊗ₜ[ℕ] n :=
      TensorProduct.liftAddHom_tmul _ _ _ _
    refine ⟨{
      toFun := forward
      invFun := back
      left_inv := OMA.Mo278429.tensorAgree (back.comp forward) (AddMonoidHom.id _) ?_
      right_inv := OMA.Mo278429.tensorAgree (forward.comp back) (AddMonoidHom.id _) ?_
      map_add' := map_add forward }, hf⟩
    · intro m n
      change back (forward (m ⊗ₜ[ℕ] n)) = m ⊗ₜ[ℕ] n
      rw [hf, hb]
    · intro m n
      change forward (back (m ⊗ₜ[ℤ] n)) = m ⊗ₜ[ℤ] n
      rw [hb, hf]
