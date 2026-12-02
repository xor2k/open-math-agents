import OMAStatements.S_mo_253581
import Mathlib

private abbrev G5 := Multiplicative (ZMod 5 × ZMod 5)

private def invAut : MulAut G5 where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by simp [mul_comm]

private def det5 (f : FreeGroup (Fin 2) →* G5) : ZMod 5 :=
  let v₀ := Multiplicative.toAdd (f (FreeGroup.of 0))
  let v₁ := Multiplicative.toAdd (f (FreeGroup.of 1))
  v₀.1 * v₁.2 - v₀.2 * v₁.1

private lemma det5_invAut (f : FreeGroup (Fin 2) →* G5) :
    det5 (invAut.toMonoidHom.comp f) = det5 f := by
  simp only [det5, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change (-(Multiplicative.toAdd (f (FreeGroup.of 0)))).1 *
      (-(Multiplicative.toAdd (f (FreeGroup.of 1)))).2 -
    (-(Multiplicative.toAdd (f (FreeGroup.of 0)))).2 *
      (-(Multiplicative.toAdd (f (FreeGroup.of 1)))).1 = _
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

private def ab : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then (1, 0) else (0, 1)))

private def fromZ5 (v₀ v₁ : ZMod 5 × ZMod 5) : Multiplicative (ℤ × ℤ) →* G5 where
  toFun p := Multiplicative.ofAdd (p.toAdd.1 • v₀ + p.toAdd.2 • v₁)
  map_one' := by simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    simp [add_smul]
    abel

private lemma eq_fromZ5_comp_ab (f : FreeGroup (Fin 2) →* G5) :
    f = (fromZ5 (Multiplicative.toAdd (f (FreeGroup.of 0)))
          (Multiplicative.toAdd (f (FreeGroup.of 1)))).comp ab := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [ab, fromZ5]

private def fromZZ (p₀ p₁ : ℤ × ℤ) : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) where
  toFun p := Multiplicative.ofAdd (p.toAdd.1 • p₀ + p.toAdd.2 • p₁)
  map_one' := by simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    simp [add_smul]
    abel

private lemma ab_comp_eq (τ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    ab.comp τ = (fromZZ (Multiplicative.toAdd (ab (τ (FreeGroup.of 0))))
      (Multiplicative.toAdd (ab (τ (FreeGroup.of 1))))).comp ab := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [ab, fromZZ]

private lemma det5_comp_sq (f : FreeGroup (Fin 2) →* G5) (σ : MulAut (FreeGroup (Fin 2))) :
    (det5 (f.comp σ.toMonoidHom)) ^ 2 = (det5 f) ^ 2 := by
  set p₀ := Multiplicative.toAdd (ab (σ (FreeGroup.of 0)))
  set p₁ := Multiplicative.toAdd (ab (σ (FreeGroup.of 1)))
  set q₀ := Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 0)))
  set q₁ := Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))
  have h0 : ab (σ (σ⁻¹ (FreeGroup.of 0))) = ab (FreeGroup.of 0) := by simp
  have h1 : ab (σ (σ⁻¹ (FreeGroup.of 1))) = ab (FreeGroup.of 1) := by simp
  have hcomp : ab.comp σ.toMonoidHom = (fromZZ p₀ p₁).comp ab := ab_comp_eq σ.toMonoidHom
  have h0' : (fromZZ p₀ p₁) (ab (σ⁻¹ (FreeGroup.of 0))) = ab (FreeGroup.of 0) := by
    have := congr_arg (fun g : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) => g (σ⁻¹ (FreeGroup.of 0))) hcomp
    exact (this.symm.trans h0)
  have h1' : (fromZZ p₀ p₁) (ab (σ⁻¹ (FreeGroup.of 1))) = ab (FreeGroup.of 1) := by
    have := congr_arg (fun g : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) => g (σ⁻¹ (FreeGroup.of 1))) hcomp
    exact (this.symm.trans h1)
  have e0 := congr_arg Multiplicative.toAdd h0'
  have e1 := congr_arg Multiplicative.toAdd h1'
  change q₀.1 • p₀ + q₀.2 • p₁ = (1, 0) at e0
  change q₁.1 • p₀ + q₁.2 • p₁ = (0, 1) at e1
  have e01 : q₀.1 * p₀.1 + q₀.2 * p₁.1 = 1 := by
    simpa [smul_eq_mul] using congr_arg Prod.fst e0
  have e02 : q₀.1 * p₀.2 + q₀.2 * p₁.2 = 0 := by
    simpa [smul_eq_mul] using congr_arg Prod.snd e0
  have e11 : q₁.1 * p₀.1 + q₁.2 * p₁.1 = 0 := by
    simpa [smul_eq_mul] using congr_arg Prod.fst e1
  have e12 : q₁.1 * p₀.2 + q₁.2 * p₁.2 = 1 := by
    simpa [smul_eq_mul] using congr_arg Prod.snd e1
  have hdet_mul : (p₀.1 * p₁.2 - p₀.2 * p₁.1) * (q₀.1 * q₁.2 - q₀.2 * q₁.1) = 1 := by
    calc (p₀.1 * p₁.2 - p₀.2 * p₁.1) * (q₀.1 * q₁.2 - q₀.2 * q₁.1)
        = (q₀.1 * p₀.1 + q₀.2 * p₁.1) * (q₁.1 * p₀.2 + q₁.2 * p₁.2) -
          (q₀.1 * p₀.2 + q₀.2 * p₁.2) * (q₁.1 * p₀.1 + q₁.2 * p₁.1) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [e01, e12, e02, e11]
      _ = 1 := by norm_num
  have hdet_sq : (p₀.1 * p₁.2 - p₀.2 * p₁.1) ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  set v₀ := Multiplicative.toAdd (f (FreeGroup.of 0))
  set v₁ := Multiplicative.toAdd (f (FreeGroup.of 1))
  have hf := eq_fromZ5_comp_ab f
  have hf0 : Multiplicative.toAdd (f (σ (FreeGroup.of 0))) = p₀.1 • v₀ + p₀.2 • v₁ := by
    have := congr_arg (fun g : FreeGroup (Fin 2) →* G5 => Multiplicative.toAdd (g (σ (FreeGroup.of 0)))) hf
    simpa [fromZ5] using this
  have hf1 : Multiplicative.toAdd (f (σ (FreeGroup.of 1))) = p₁.1 • v₀ + p₁.2 • v₁ := by
    have := congr_arg (fun g : FreeGroup (Fin 2) →* G5 => Multiplicative.toAdd (g (σ (FreeGroup.of 1)))) hf
    simpa [fromZ5] using this
  have hdet_eq : det5 (f.comp σ.toMonoidHom) =
      ((p₀.1 * p₁.2 - p₀.2 * p₁.1 : ℤ) : ZMod 5) * det5 f := by
    simp only [det5, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hf0, hf1]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rw [hdet_eq, mul_pow]
  have hcast : (((p₀.1 * p₁.2 - p₀.2 * p₁.1 : ℤ) : ZMod 5)) ^ 2 = 1 := by
    rw [← Int.cast_pow, hdet_sq, Int.cast_one]
  rw [hcast, one_mul]

private def phiFun (f : {f : FreeGroup (Fin 2) →* G5 // Function.Surjective f}) :
    {f : FreeGroup (Fin 2) →* G5 // Function.Surjective f} :=
  if (det5 f.1) ^ 2 = 1 then f
  else ⟨invAut.toMonoidHom.comp f.1, invAut.surjective.comp f.2⟩

private lemma phiFun_involutive : Function.Involutive phiFun := by
  intro f
  by_cases h : (det5 f.1) ^ 2 = 1
  · simp [phiFun, h]
  · dsimp only [phiFun]
    have h' : ¬det5 (invAut.toMonoidHom.comp f.1) ^ 2 = 1 := by
      rwa [det5_invAut]
    rw [if_neg h, if_neg h']
    apply Subtype.ext
    apply MonoidHom.ext
    intro w
    simp [invAut]

theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  refine ⟨G5, inferInstance, inferInstance, phiFun_involutive.toPerm, ?_, ?_⟩
  · intro σ f g hg
    dsimp only [Function.Involutive.coe_toPerm, phiFun]
    have hsq : (det5 g.1) ^ 2 = (det5 f.1) ^ 2 := by
      rw [hg, det5_comp_sq]
    rw [hsq]
    split_ifs
    · exact hg
    · apply MonoidHom.ext
      intro w
      simp [hg]
  · rintro ⟨α, hα⟩
    let f1 : FreeGroup (Fin 2) →* G5 :=
      FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then (1, 0) else (0, 1)))
    have hf1_surj : Function.Surjective f1 := by
      intro x
      rcases hx : Multiplicative.toAdd x with ⟨a, b⟩
      refine ⟨(FreeGroup.of 0) ^ a.val * (FreeGroup.of 1) ^ b.val, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [hx]
      simp [f1, nsmul_eq_mul]
    have hdet1 : (det5 f1) ^ 2 = 1 := by
      simp [det5, f1]
    have hα_id : ∀ x : G5, α x = x := by
      intro x
      rcases hf1_surj x with ⟨w, rfl⟩
      have := congr_arg (fun g : FreeGroup (Fin 2) →* G5 => g w) (hα ⟨f1, hf1_surj⟩)
      dsimp only [Function.Involutive.coe_toPerm, phiFun] at this
      rw [if_pos hdet1] at this
      exact this.symm
    let f2 : FreeGroup (Fin 2) →* G5 :=
      FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then (2, 0) else (0, 1)))
    have hf2_surj : Function.Surjective f2 := by
      intro x
      rcases hx : Multiplicative.toAdd x with ⟨a, b⟩
      refine ⟨(FreeGroup.of 0) ^ (3 * a).val * (FreeGroup.of 1) ^ b.val, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [hx]
      simp [f2, nsmul_eq_mul]
      have h32 : (3 * 2 : ZMod 5) = 1 := by decide
      calc (3 * a) * 2 = a * (3 * 2) := by ring
        _ = a * 1 := by rw [h32]
        _ = a := mul_one a
    have hdet2 : (det5 f2) ^ 2 ≠ 1 := by
      simp [det5, f2]
      decide
    have hcontra := congr_arg (fun g : FreeGroup (Fin 2) →* G5 => g (FreeGroup.of 1)) (hα ⟨f2, hf2_surj⟩)
    dsimp only [Function.Involutive.coe_toPerm, phiFun] at hcontra
    rw [if_neg hdet2] at hcontra
    simp [hα_id, invAut, f2] at hcontra
    have h01 := congr_arg (fun x : G5 => (Multiplicative.toAdd x).2) hcontra
    simp only [toAdd_inv, toAdd_ofAdd, Prod.snd_neg] at h01
    exact absurd h01 (by decide)
