import OMAStatements.S_mo_471802

open CategoryTheory MonoidalCategory Limits
open OMA.S_mo_471802 (tensorPow tensorPowMap)

namespace OMA.TensorPowerProof

variable {C : Type} [Category C] [MonoidalCategory C]

private def appendLength (i j : ℕ) : ℕ := Nat.rec j (fun _ n => n + 1) i

private theorem appendLength_eq (i j : ℕ) : appendLength i j = i + j := by
  induction i with
  | zero => simp [appendLength]
  | succ i ih =>
    change appendLength i j + 1 = i.succ + j
    rw [ih, Nat.succ_add]

private def appendIso (X : C) (i j : ℕ) :
    tensorPow X (appendLength i j) ≅ tensorPow X i ⊗ tensorPow X j :=
  match i with
  | 0 => (λ_ (tensorPow X j)).symm
  | i + 1 => tensorIso (Iso.refl X) (appendIso X i j) ≪≫
      (α_ X (tensorPow X i) (tensorPow X j)).symm

private theorem append_natural {A B : C} (f : A ⟶ B) (i j : ℕ) :
    tensorPowMap f (appendLength i j) ≫ (appendIso B i j).hom =
      (appendIso A i j).hom ≫ (tensorPowMap f i ⊗ₘ tensorPowMap f j) := by
  induction i with
  | zero =>
    change tensorPowMap f j ≫ (λ_ (tensorPow B j)).inv =
      (λ_ (tensorPow A j)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ tensorPowMap f j)
    rw [id_tensorHom, leftUnitor_inv_naturality]
  | succ i ih =>
    change (f ⊗ₘ tensorPowMap f (appendLength i j)) ≫
        (𝟙 B ⊗ₘ (appendIso B i j).hom) ≫ (α_ B (tensorPow B i) (tensorPow B j)).inv =
      ((𝟙 A ⊗ₘ (appendIso A i j).hom) ≫ (α_ A (tensorPow A i) (tensorPow A j)).inv) ≫
        ((f ⊗ₘ tensorPowMap f i) ⊗ₘ tensorPowMap f j)
    rw [Category.assoc, ← associator_inv_naturality,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, Category.id_comp, ih]

private def groupedIso (S : C) (k : ℕ) (n : ℕ) :
    tensorPow (tensorPow S k) n ≅ tensorPow S (n * k) :=
  match n with
  | 0 => eqToIso (congrArg (tensorPow S) (Nat.zero_mul k).symm)
  | n + 1 =>
    tensorIso (Iso.refl (tensorPow S k)) (groupedIso S k n) ≪≫
      (appendIso S k (n * k)).symm ≪≫
      eqToIso (congrArg (tensorPow S) (by rw [appendLength_eq, Nat.succ_mul, Nat.add_comm]))

variable [HasZeroMorphisms C]

private theorem tensor_zero_of_iso {A B U V : C} (e : A ≅ B) (h : U ⟶ V)
    (hz : 𝟙 B ⊗ₘ h = 0) : 𝟙 A ⊗ₘ h = 0 := by
  calc
    𝟙 A ⊗ₘ h = (e.hom ⊗ₘ 𝟙 U) ≫ (𝟙 B ⊗ₘ h) ≫ (e.inv ⊗ₘ 𝟙 V) := by
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
      simp
    _ = 0 := by rw [hz, zero_comp, comp_zero]

private theorem tensor_zero_assoc {L R U V : C} (h : U ⟶ V)
    (hz : 𝟙 L ⊗ₘ (𝟙 R ⊗ₘ h) = 0) : 𝟙 (L ⊗ R) ⊗ₘ h = 0 := by
  calc
    𝟙 (L ⊗ R) ⊗ₘ h =
        (α_ L R U).hom ≫ (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ h)) ≫ (α_ L R V).inv := by
      rw [← associator_naturality_assoc]
      simp
    _ = 0 := by rw [hz, zero_comp, comp_zero]

private theorem solve (absorb : ∀ (X Y Z W : C) (g : X ⟶ Y), g ⊗ₘ (0 : Z ⟶ W) = 0)
    (S X : C) (k : ℕ) (hk : 0 < k) (f : tensorPow S k ⟶ X)
    (hs : ∃ m N : ℕ, 𝟙 (tensorPow S N) ⊗ₘ tensorPowMap f m = 0) :
    ∃ r : ℕ, tensorPowMap f r = 0 := by
  obtain ⟨m, N, hN⟩ := hs
  let d := N * k - N
  have hd : appendLength d N = N * k := by
    rw [appendLength_eq]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right N hk)
  let e := (groupedIso S k N) ≪≫
    eqToIso (congrArg (tensorPow S) hd.symm) ≪≫ appendIso S d N
  have hz : 𝟙 (tensorPow (tensorPow S k) N) ⊗ₘ tensorPowMap f m = 0 := by
    apply tensor_zero_of_iso e
    apply tensor_zero_assoc
    rw [hN]
    apply absorb
  have hp : tensorPowMap f N ⊗ₘ tensorPowMap f m = 0 := by
    simpa [hz] using
      (tensorHom_comp_tensorHom (𝟙 (tensorPow (tensorPow S k) N))
        (tensorPowMap f m) (tensorPowMap f N) (𝟙 (tensorPow X m))).symm
  refine ⟨appendLength N m, ?_⟩
  apply (cancel_mono (appendIso X N m).hom).mp
  rw [append_natural, hp, comp_zero, zero_comp]

end OMA.TensorPowerProof

theorem OMA.solution : type_of% @OMA.S_mo_471802.main := by
  intro C _ _ _ absorb S X k hk f hs
  exact OMA.TensorPowerProof.solve absorb S X k hk f hs
