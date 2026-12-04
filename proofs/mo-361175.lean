import OMAStatements.S_mo_361175
open OMA.S_mo_361175
open scoped TensorProduct

def mo361175Bond (X B Z P : V) (D : Z →ₗ[ℝ] B →ₗ[ℝ] P) :
    X →ₗ[ℝ] B →ₗ[ℝ] Z →ₗ[ℝ] ten X P where
  toFun x :=
    { toFun := fun b => (TensorProduct.mk ℝ X P x).comp (D.flip b)
      map_add' := by
        intro b c
        ext z
        change x ⊗ₜ[ℝ] D z (b + c) = x ⊗ₜ[ℝ] D z b + x ⊗ₜ[ℝ] D z c
        rw [map_add, TensorProduct.tmul_add]
      map_smul' := by
        intro r b
        ext z
        change x ⊗ₜ[ℝ] D z (r • b) = r • (x ⊗ₜ[ℝ] D z b)
        rw [map_smul, TensorProduct.tmul_smul] }
  map_add' := by
    intro x y
    ext b z
    change (x + y) ⊗ₜ[ℝ] D z b = x ⊗ₜ[ℝ] D z b + y ⊗ₜ[ℝ] D z b
    rw [TensorProduct.add_tmul]
  map_smul' := by
    intro r x
    ext b z
    change (r • x) ⊗ₜ[ℝ] D z b = r • (x ⊗ₜ[ℝ] D z b)
    rw [TensorProduct.smul_tmul']

def mo361175Covector (A U Z W : V) (G : U →ₗ[ℝ] Z →ₗ[ℝ] W) :
    (A →ₗ[ℝ] ℝ) →ₗ[ℝ] U →ₗ[ℝ] Z →ₗ[ℝ] A →ₗ[ℝ] W where
  toFun f :=
    { toFun := fun u =>
        { toFun := fun z => f.smulRight (G u z)
          map_add' := by
            intro z z'
            ext a
            change f a • G u (z + z') = f a • G u z + f a • G u z'
            rw [map_add, smul_add]
          map_smul' := by
            intro r z
            ext a
            change f a • G u (r • z) = r • (f a • G u z)
            rw [map_smul, smul_comm (f a) r] }
      map_add' := by
        intro u u'
        ext z a
        change f a • G (u + u') z = f a • G u z + f a • G u' z
        rw [map_add, LinearMap.add_apply, smul_add]
      map_smul' := by
        intro r u
        ext z a
        change f a • G (r • u) z = r • (f a • G u z)
        rw [map_smul, LinearMap.smul_apply, smul_comm (f a) r] }
  map_add' := by
    intro f g
    ext u z a
    change (f a + g a) • G u z = f a • G u z + g a • G u z
    rw [add_smul]
  map_smul' := by
    intro r f
    ext u z a
    change (r * f a) • G u z = r • (f a • G u z)
    rw [mul_smul]

theorem OMA.solution : type_of% @OMA.S_mo_361175.main := by
  intro A t
  induction t generalizing A with
  | nil =>
      exact ⟨LinearMap.id, fun _ _ => rfl⟩
  | cons s t ih =>
      obtain ⟨D, hD⟩ := ih s.2
      let U := ten s.1 s.2
      let Z := chain s.2 t
      let W := physical (s :: t)
      let G : U →ₗ[ℝ] Z →ₗ[ℝ] W :=
        TensorProduct.lift (mo361175Bond s.1 s.2 Z (physical t) D)
      let C : chain A (s :: t) →ₗ[ℝ] A →ₗ[ℝ] W :=
        TensorProduct.lift (TensorProduct.lift (mo361175Covector A U Z W G))
      refine ⟨C, D, hD, ?_⟩
      intro f x b z a
      change C ((f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) ⊗ₜ[ℝ] z) a = _
      have hC : C ((f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) ⊗ₜ[ℝ] z) =
          TensorProduct.lift (mo361175Covector A U Z W G) (f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) z :=
        TensorProduct.lift.tmul (f' := TensorProduct.lift (mo361175Covector A U Z W G))
          (f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) z
      have hCovector :
          TensorProduct.lift (mo361175Covector A U Z W G) (f ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] b)) =
            mo361175Covector A U Z W G f (x ⊗ₜ[ℝ] b) :=
        TensorProduct.lift.tmul (f' := mo361175Covector A U Z W G) f (x ⊗ₜ[ℝ] b)
      rw [hC, hCovector]
      change f a • G (x ⊗ₜ[ℝ] b) z = _
      have hG : G (x ⊗ₜ[ℝ] b) = mo361175Bond s.1 s.2 Z (physical t) D x b :=
        TensorProduct.lift.tmul (f' := mo361175Bond s.1 s.2 Z (physical t) D) x b
      rw [hG]
      rfl
