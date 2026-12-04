import OMAStatements.S_mo_71560
open OMA.S_mo_71560

def mo71560Left (K : Type) [Group K] : K →* Equiv.Perm K where
  toFun g :=
    { toFun := fun p => g * p
      invFun := fun p => g⁻¹ * p
      left_inv := by intro p; simp [← mul_assoc]
      right_inv := by intro p; simp [← mul_assoc] }
  map_one' := by
    ext p
    change 1 * p = p
    exact one_mul p
  map_mul' := by
    intro g h
    ext p
    change (g * h) * p = g * (h * p)
    exact mul_assoc g h p

def mo71560Right (K : Type) [Group K] : Kᵐᵒᵖ →* Equiv.Perm K where
  toFun h :=
    { toFun := fun p => p * MulOpposite.unop h
      invFun := fun p => p * (MulOpposite.unop h)⁻¹
      left_inv := by intro p; simp [mul_assoc]
      right_inv := by intro p; simp [mul_assoc] }
  map_one' := by
    ext p
    change p * 1 = p
    exact mul_one p
  map_mul' := by
    intro g h
    ext p
    change p * (MulOpposite.unop h * MulOpposite.unop g) =
      (p * MulOpposite.unop h) * MulOpposite.unop g
    exact (mul_assoc _ _ _).symm

def mo71560Structure (K : Type) [Group K] : EquivariantPointStructure K K K where
  left := mo71560Left K
  right := mo71560Right K
  torsor := by
    refine ⟨⟨1⟩, ?_⟩
    intro p q
    refine ⟨p⁻¹ * q, ?_, ?_⟩
    · change p * (p⁻¹ * q) = q
      simp [← mul_assoc]
    · intro h hh
      change p * h = q at hh
      calc
        h = p⁻¹ * (p * h) := by simp [← mul_assoc]
        _ = p⁻¹ * q := by rw [hh]
  commutes := by
    intro g h p
    change g * (p * h) = (g * p) * h
    exact (mul_assoc _ _ _).symm
  tangentIso :=
    { toFun := Quot.lift (fun a => a.2) (by
        intro a b hab
        obtain ⟨h, hp, hv⟩ := hab
        exact hv)
      invFun := fun v => Quot.mk _ (1, v)
      left_inv := by
        intro q
        induction q using Quot.inductionOn with
        | _ a =>
          apply Quot.sound
          refine ⟨a.1, ?_, rfl⟩
          change 1 * a.1 = a.1
          exact one_mul _
      right_inv := by intro v; rfl }
  tangentEquivariant := by intros; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro claim
  let K := Equiv.Perm (Fin 3)
  obtain ⟨ρ, hρ⟩ := claim K K K (mo71560Structure K)
  let g : K := Equiv.swap 0 1
  let h : K := Equiv.swap 1 2
  have heq : g = (ρ g : K) := by
    have hg := hρ g 1
    change g * 1 = 1 * (ρ g : K) at hg
    simpa using hg
  have hc : g ∈ Subgroup.center K := heq ▸ (ρ g).property
  have hcomm : h * g = g * h := Subgroup.mem_center_iff.mp hc h
  have hne : (h * g) (0 : Fin 3) ≠ (g * h) (0 : Fin 3) := by decide
  exact hne (congrArg (fun k : K => k (0 : Fin 3)) hcomm)
