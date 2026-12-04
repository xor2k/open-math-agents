import OMAStatements.S_mo_264852

open OMA.S_mo_264852
open Matrix

private lemma real_quadratic_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa using hM.dotProduct_mulVec_nonneg x

private lemma schur_quadratic {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((B * D * Bᵀ) *ᵥ x) =
      (Bᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (Bᵀ *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [dotProduct_mulVec]
  congr 1
  ext j
  simp [vecMul, mulVec, dotProduct, mul_comm]

private lemma stacked_mulVec_injective {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ x : Fin n → ℝ, A *ᵥ x = 0 → T *ᵥ x = 0 → x = 0) :
    Function.Injective (fun x : Fin n → ℝ => (A *ᵥ x, T *ᵥ x)) := by
  intro x y heq
  have ha := congrArg Prod.fst heq
  have ht := congrArg Prod.snd heq
  change A *ᵥ x = A *ᵥ y at ha
  change T *ᵥ x = T *ᵥ y at ht
  apply sub_eq_zero.mp
  apply h
  · rw [mulVec_sub, ha, sub_self]
  · rw [mulVec_sub, ht, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hCu
  rw [← mulVec_injective_iff_isUnit]
  constructor
  · intro h
    apply stacked_mulVec_injective
    intro x hax hbx
    apply h
    rw [mulVec_zero, add_mulVec, ← mulVec_mulVec, hbx, mulVec_zero, hax, add_zero]
  · intro h x y heq
    have hz : (A + B * C⁻¹ * Bᵀ) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, heq, sub_self]
    have hq : (x - y) ⬝ᵥ (A *ᵥ (x - y)) +
        (Bᵀ *ᵥ (x - y)) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ (x - y))) = 0 := by
      rw [← schur_quadratic, ← dotProduct_add, ← add_mulVec, hz, dotProduct_zero]
    have han := real_quadratic_nonneg hA (x - y)
    have hcn := real_quadratic_nonneg hC.inv (Bᵀ *ᵥ (x - y))
    have ha : A *ᵥ (x - y) = 0 :=
      (hA.dotProduct_mulVec_zero_iff _).mp (by
        simp only [star_trivial]
        linarith only [hq, han, hcn])
    have hc : C⁻¹ *ᵥ (Bᵀ *ᵥ (x - y)) = 0 :=
      (hC.inv.dotProduct_mulVec_zero_iff _).mp (by
        simp only [star_trivial]
        linarith only [hq, han, hcn])
    have hCi : IsUnit C⁻¹ := isUnit_nonsing_inv_iff.mpr hCu
    have hb : Bᵀ *ᵥ (x - y) = 0 := by
      apply mulVec_injective_iff_isUnit.mpr hCi
      rw [hc, mulVec_zero]
    apply sub_eq_zero.mp
    apply h
    simp [ha, hb]
