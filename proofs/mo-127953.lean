import OMAStatements.S_mo_127953

namespace OMA.Mo127953Proof

open OMA.S_mo_127953

variable {A : Type*} [Group A] {g : A}

private def twisted (a : Coc g) (n : ℤ) : A := a.val n * g^n

private lemma twisted_add (a : Coc g) (m n : ℤ) :
    twisted a (m + n) = twisted a m * twisted a n := by
  unfold twisted
  rw [a.property m n, zpow_add]
  group

private lemma twisted_pow (a : Coc g) (n : ℤ) :
    twisted a n = twisted a 1 ^ n := by
  let f : ℤ →+ Additive A :=
    { toFun := fun i => Additive.ofMul (twisted a i)
      map_zero' := by
        change twisted a 0 = (1 : A)
        apply mul_left_cancel (a := twisted a 0)
        simpa only [zero_add, mul_one] using (twisted_add a 0 0).symm
      map_add' := twisted_add a }
  let p : ℤ →+ Additive A :=
    { toFun := fun i => Additive.ofMul ((twisted a 1 : A) ^ i)
      map_zero' := zpow_zero (twisted a 1 : A)
      map_add' := zpow_add (twisted a 1 : A) }
  have h : f = p := AddMonoidHom.ext_int (by
    change twisted a 1 = twisted a 1 ^ (1 : ℤ)
    rw [zpow_one])
  exact congrArg (fun F : ℤ →+ Additive A => Additive.toMul (F n)) h

private def ofElem (g x : A) : Coc g :=
  ⟨fun n => x^n * (g^n)⁻¹, fun m n => by
    dsimp only
    rw [zpow_add x, zpow_add g]
    group⟩

private lemma twisted_ofElem (g x : A) (n : ℤ) :
    twisted (ofElem g x) n = x^n := by
  simp [twisted, ofElem]

private lemma ofElem_twisted (a : Coc g) : ofElem g (twisted a 1) = a := by
  apply Subtype.ext
  funext n
  change twisted a 1 ^ n * (g^n)⁻¹ = a.val n
  rw [← twisted_pow, twisted, mul_inv_cancel_right]

private lemma cohom_eq (a b : Coc g) :
    Quotient.mk (cohom g) a = Quotient.mk (cohom g) b ↔
      ∃ k : A, k * twisted a 1 = twisted b 1 * k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact h
    exact ⟨k, hk 1⟩
  · rintro ⟨k, hk⟩
    apply Quotient.sound
    refine ⟨k, fun n => ?_⟩
    change k * twisted a n = twisted b n * k
    rw [twisted_pow a, twisted_pow b]
    exact SemiconjBy.zpow_right hk n

variable {H : Type*} [Group H] (K : Subgroup H) (g₀ : K)

private lemma kernel_iff (a : Coc g₀) :
    comparison K g₀ (Quotient.mk _ a) = neutral (g₀ : H) ↔
      ∃ t : H, t * (↑(twisted (A := K) a 1) : H) = (g₀ : H) * t := by
  let b : Coc (g₀ : H) := ⟨fun _ => 1, by simp⟩
  change Quotient.mk (cohom (g₀ : H)) (extendCoc K g₀ a) = Quotient.mk _ b ↔ _
  exact (cohom_eq (extendCoc K g₀ a) b).trans (by simp [twisted, extendCoc, b])

private lemma class_eq (x y : Integral K g₀) :
    Quotient.mk (integralRel K g₀) x = Quotient.mk _ y ↔
      ∃ k : K, k * x.val = y.val * k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact h
    exact ⟨k, hk 0⟩
  · rintro ⟨k, hk⟩
    exact Quotient.sound ⟨k, fun _ => hk⟩

private def onRep (x : Integral K g₀) : KernelSet K g₀ :=
  ⟨Quotient.mk _ (ofElem g₀ x.val), (kernel_iff K g₀ _).2 (by
    simpa only [twisted_ofElem, zpow_one] using x.property)⟩

private lemma onRep_eq (x y : Integral K g₀) :
    onRep K g₀ x = onRep K g₀ y ↔
      Quotient.mk (integralRel K g₀) x = Quotient.mk _ y := by
  rw [Subtype.ext_iff, class_eq]
  change Quotient.mk (cohom g₀) (ofElem g₀ x.val) =
    Quotient.mk _ (ofElem g₀ y.val) ↔ _
  rw [cohom_eq]
  simp only [twisted_ofElem, zpow_one]

private def toKernel : Classes K g₀ → KernelSet K g₀ :=
  Quotient.lift (onRep K g₀) (fun x y h => (onRep_eq K g₀ x y).2 (Quotient.sound h))

private lemma toKernel_bijective : Function.Bijective (toKernel K g₀) := by
  constructor
  · intro x y
    exact Quotient.inductionOn₂ x y (fun a b => (onRep_eq K g₀ a b).1)
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro a ha
    let x : Integral K g₀ := ⟨twisted a 1, (kernel_iff K g₀ a).1 ha⟩
    refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
    change Quotient.mk (cohom g₀) (ofElem g₀ (twisted a 1)) = Quotient.mk _ a
    rw [ofElem_twisted]

end OMA.Mo127953Proof

open OMA.S_mo_127953 OMA.Mo127953Proof in
theorem OMA.solution : type_of% @OMA.S_mo_127953.main := by
  classical
  intro H _ K g
  constructor
  · refine ⟨Equiv.ofBijective (toKernel K g) (toKernel_bijective K g), ?_⟩
    intro x
    exact ⟨ofElem g x.val, fun _ => rfl, rfl⟩
  · intro x y
    rw [class_eq]
    constructor
    · intro h
      refine ⟨h, fun k l hk hl => ?_⟩
      refine ⟨k⁻¹ * l, ⟨?_, by simp⟩, ?_⟩
      · have hk' : k⁻¹ * y.val = x.val * k⁻¹ := by
          apply inv_mul_eq_iff_eq_mul.mpr
          rw [← mul_assoc, hk, mul_inv_cancel_right]
        rw [mul_assoc, hl, ← mul_assoc, hk', mul_assoc]
      · intro c hc
        exact inv_mul_eq_iff_eq_mul.mpr hc.2.symm |>.symm
    · exact And.left
