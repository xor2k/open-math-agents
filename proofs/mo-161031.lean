import OMAStatements.S_mo_161031

/-!
The product of two Frobenius groups of orders 55 and 155 has a quotient
(C_5 \times C_5) fixed pointwise by every automorphism. The determinants of the
images of generating pairs in this quotient are invariant up to sign under
changes of free generators. Two generating pairs give determinants 1 and 2.
-/

namespace Mo161031

open OMA.S_mo_161031
open Multiplicative

private def rootPowers {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) :
    Multiplicative (ZMod 5) →* (ZMod p)ˣ where
  toFun b := u ^ b.toAdd.val
  map_one' := by change u ^ 0 = 1; simp
  map_mul' b c := by
    change u ^ (b.toAdd + c.toAdd).val = u ^ b.toAdd.val * u ^ c.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    let k := b.toAdd.val + c.toAdd.val
    change u ^ (k % 5) = u ^ k
    conv_rhs => rw [← Nat.mod_add_div k 5, pow_add, pow_mul, hu, one_pow, mul_one]

private def action {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) :
    Multiplicative (ZMod 5) →* MulAut (Multiplicative (ZMod p)) :=
  (MulAutMultiplicative (ZMod p)).symm.toMonoidHom.comp
    ((ZMod.AddAutEquivUnits p).symm.toMultiplicative.toMonoidHom.comp (rootPowers u hu))

private def scalar {p : ℕ} (u : (ZMod p)ˣ) (b : Multiplicative (ZMod 5)) : ZMod p :=
  ↑(u ^ b.toAdd.val : (ZMod p)ˣ)

private lemma action_apply {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1)
    (b : Multiplicative (ZMod 5)) (n : Multiplicative (ZMod p)) :
    (action u hu b n).toAdd = scalar u b * n.toAdd := rfl

private abbrev Factor {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) :=
  Multiplicative (ZMod p) ⋊[action u hu] Multiplicative (ZMod 5)

private def addGen {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) : Factor u hu :=
  SemidirectProduct.inl (ofAdd 1)

private def cycGen {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) : Factor u hu :=
  SemidirectProduct.inr (ofAdd 1)

private lemma addGen_pow {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) (k : ℕ) :
    addGen u hu ^ k = SemidirectProduct.inl (φ := action u hu) (ofAdd (k : ZMod p)) := by
  rw [addGen, ← map_pow]
  congr 1
  change k • (1 : ZMod p) = (k : ZMod p)
  simp [nsmul_eq_mul]

private lemma cycGen_pow {p : ℕ} (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) (k : ℕ) :
    cycGen u hu ^ k = SemidirectProduct.inr (φ := action u hu) (ofAdd (k : ZMod 5)) := by
  rw [cycGen, ← map_pow]
  congr 1
  change k • (1 : ZMod 5) = (k : ZMod 5)
  simp [nsmul_eq_mul]

private lemma factor_decompose {p : ℕ} [NeZero p] {u : (ZMod p)ˣ} {hu : u ^ 5 = 1}
    (g : Factor u hu) :
    addGen u hu ^ g.left.toAdd.val * cycGen u hu ^ g.right.toAdd.val = g := by
  simp [addGen_pow, cycGen_pow]

private def u11 : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
private def u31 : (ZMod 31)ˣ := ⟨2, 16, by decide, by decide⟩
private lemma u11_pow : u11 ^ 5 = 1 := by decide
private lemma u31_pow : u31 ^ 5 = 1 := by decide

private abbrev H11 := Factor u11 u11_pow
private abbrev H31 := Factor u31 u31_pow
private abbrev G := H11 × H31

private instance : Finite H11 := Finite.of_equiv _ SemidirectProduct.equivProd.symm
private instance : Finite H31 := Finite.of_equiv _ SemidirectProduct.equivProd.symm

private def x : G := (cycGen u11 u11_pow, addGen u31 u31_pow)
private def y : G := (addGen u11 u11_pow, cycGen u31 u31_pow)

private lemma x_pow (k : ℕ) :
    x ^ k = (SemidirectProduct.inr (ofAdd (k : ZMod 5)),
      SemidirectProduct.inl (ofAdd (k : ZMod 31))) := by
  exact Prod.ext (cycGen_pow u11 u11_pow k) (addGen_pow u31 u31_pow k)

private lemma y_pow (k : ℕ) :
    y ^ k = (SemidirectProduct.inl (ofAdd (k : ZMod 11)),
      SemidirectProduct.inr (ofAdd (k : ZMod 5))) := by
  exact Prod.ext (addGen_pow u11 u11_pow k) (cycGen_pow u31 u31_pow k)

private lemma generates (f : FreeGroup (Fin 2) →* G) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    Function.Surjective f := by
  have hb₁ : MonoidHom.inl H11 H31 (cycGen u11 u11_pow) ∈ f.range := by
    have h : x ^ 31 = MonoidHom.inl H11 H31 (cycGen u11 u11_pow) := by rw [x_pow]; decide
    exact h ▸ f.range.pow_mem hx 31
  have ha₂ : MonoidHom.inr H11 H31 (addGen u31 u31_pow) ∈ f.range := by
    have h : x ^ 125 = MonoidHom.inr H11 H31 (addGen u31 u31_pow) := by rw [x_pow]; decide
    exact h ▸ f.range.pow_mem hx 125
  have ha₁ : MonoidHom.inl H11 H31 (addGen u11 u11_pow) ∈ f.range := by
    have h : y ^ 45 = MonoidHom.inl H11 H31 (addGen u11 u11_pow) := by rw [y_pow]; decide
    exact h ▸ f.range.pow_mem hy 45
  have hb₂ : MonoidHom.inr H11 H31 (cycGen u31 u31_pow) ∈ f.range := by
    have h : y ^ 11 = MonoidHom.inr H11 H31 (cycGen u31 u31_pow) := by rw [y_pow]; decide
    exact h ▸ f.range.pow_mem hy 11
  intro g
  apply MonoidHom.mem_range.mp
  have h₁ : MonoidHom.inl H11 H31 g.1 ∈ f.range := by
    rw [← factor_decompose g.1, map_mul, map_pow, map_pow]
    exact f.range.mul_mem (f.range.pow_mem ha₁ _) (f.range.pow_mem hb₁ _)
  have h₂ : MonoidHom.inr H11 H31 g.2 ∈ f.range := by
    rw [← factor_decompose g.2, map_mul, map_pow, map_pow]
    exact f.range.mul_mem (f.range.pow_mem ha₂ _) (f.range.pow_mem hb₂ _)
  simpa using f.range.mul_mem h₁ h₂

private def rho : FreeGroup (Fin 2) →* G := FreeGroup.lift ![x, y]
private def sigma : FreeGroup (Fin 2) →* G := FreeGroup.lift ![x ^ 2, y]

private lemma rho_surj : Function.Surjective rho :=
  generates rho ⟨FreeGroup.of 0, by simp [rho]⟩ ⟨FreeGroup.of 1, by simp [rho]⟩

private lemma sigma_surj : Function.Surjective sigma := by
  apply generates
  · have hx : x ^ 2 ∈ sigma.range := ⟨FreeGroup.of 0, by simp [sigma]⟩
    have h : (x ^ 2) ^ 78 = x := by rw [← pow_mul, x_pow]; decide
    exact h ▸ sigma.range.pow_mem hx 78
  · exact ⟨FreeGroup.of 1, by simp [sigma]⟩

private lemma noncommutative : ¬ ∀ g h : G, g * h = h * g := by
  intro h
  exact (by decide : x * y ≠ y * x) (h x y)

private lemma factor_card {p : ℕ} [NeZero p] (u : (ZMod p)ˣ) (hu : u ^ 5 = 1) :
    Nat.card (Factor u hu) = p * 5 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
  change Nat.card (ZMod p) * Nat.card (ZMod 5) = p * 5
  simp

private lemma eq_one_of_pow_coprime {K : Type} [Group K] (k : ℕ)
    (h : Nat.Coprime k (Nat.card K)) {a : K} (ha : a ^ k = 1) : a = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.dvd_one.mp
  rw [← h.gcd_eq_one]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_natCard a)

private lemma conj_inl {N Q : Type} [CommGroup N] [Group Q] {act : Q →* MulAut N}
    (g : N ⋊[act] Q) (n : N) :
    g * SemidirectProduct.inl n * g⁻¹ = SemidirectProduct.inl (act g.right n) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext <;> simp [mul_comm]

/-- An automorphism preserves the first cyclic quotient because its coordinate can be read
from conjugation on the characteristic subgroup of elements killed by the prime `p`. -/
private lemma fixedFirst {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ} {hu : u ^ 5 = 1}
    {K : Type} [Group K] (h5 : Nat.Coprime p 5) (hK : Nat.Coprime p (Nat.card K))
    (hInj : Function.Injective (scalar u)) (α : MulAut (Factor u hu × K))
    (g : Factor u hu × K) : (α g).1.right = g.1.right := by
  let a : Factor u hu × K := (addGen u hu, 1)
  have ha : a ^ p = 1 := by
    change (addGen u hu ^ p, (1 : K) ^ p) = (1, 1)
    simp [addGen_pow]
  have hαpow : (α a) ^ p = 1 := by rw [← map_pow, ha, map_one]
  have hr : (α a).1.right = 1 := by
    let proj : Factor u hu × K →* Multiplicative (ZMod 5) :=
      SemidirectProduct.rightHom.comp (MonoidHom.fst _ _)
    have hproj : proj (α a) ^ p = 1 := by rw [← map_pow, hαpow, map_one]
    exact eq_one_of_pow_coprime p (by simpa using h5) hproj
  have hk : (α a).2 = 1 := by
    apply eq_one_of_pow_coprime p hK
    simpa using congrArg Prod.snd hαpow
  let n := (α a).1.left
  have hn : α a = (SemidirectProduct.inl n, 1) :=
    Prod.ext (SemidirectProduct.ext rfl hr) hk
  have hn0 : n.toAdd ≠ 0 := by
    intro hn'
    have hα : α a = 1 := by rw [hn, show n = 1 from hn', map_one]; rfl
    have h : a = 1 := α.injective (hα.trans (map_one α).symm)
    exact one_ne_zero (congrArg (fun z : Factor u hu × K => z.1.left.toAdd) h)
  let k := (scalar u g.1.right).val
  have hc : g * a * g⁻¹ = a ^ k := by
    apply Prod.ext
    · change g.1 * addGen u hu * g.1⁻¹ = addGen u hu ^ k
      rw [addGen_pow, addGen, conj_inl]
      apply congrArg SemidirectProduct.inl
      change (action u hu g.1.right (ofAdd 1)).toAdd = (k : ZMod p)
      rw [action_apply, show (ofAdd (1 : ZMod p)).toAdd = 1 from rfl, mul_one]
      exact (ZMod.natCast_zmod_val _).symm
    · change g.2 * 1 * g.2⁻¹ = 1 ^ k
      simp
  have hcα := congrArg α hc
  simp only [map_mul, map_inv, map_pow, hn] at hcα
  have hleft := congrArg Prod.fst hcα
  change (α g).1 * SemidirectProduct.inl n * (α g).1⁻¹ =
    (SemidirectProduct.inl n) ^ k at hleft
  rw [conj_inl, ← map_pow] at hleft
  have hvalues := congrArg toAdd (SemidirectProduct.inl_injective hleft)
  change (action u hu (α g).1.right n).toAdd = k • n.toAdd at hvalues
  rw [action_apply, nsmul_eq_mul, show (k : ZMod p) = scalar u g.1.right
    from ZMod.natCast_zmod_val _] at hvalues
  exact hInj (mul_right_cancel₀ hn0 hvalues)

private def q₀ : G →* Multiplicative (ZMod 5) :=
  SemidirectProduct.rightHom.comp (MonoidHom.fst H11 H31)

private def q₁ : G →* Multiplicative (ZMod 5) :=
  SemidirectProduct.rightHom.comp (MonoidHom.snd H11 H31)

private lemma q₀_fixed (α : MulAut G) (g : G) : q₀ (α g) = q₀ g := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply fixedFirst (p := 11) (u := u11) (hu := u11_pow) (K := H31)
  · decide
  · rw [factor_card u31 u31_pow]
    decide
  · change ∀ a b, scalar u11 a = scalar u11 b → a = b
    decide

private lemma q₁_fixed (α : MulAut G) (g : G) : q₁ (α g) = q₁ g := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let swap : G ≃* H31 × H11 := MulEquiv.prodComm
  let β := swap.symm.trans (α.trans swap)
  change (β (swap g)).1.right = (swap g).1.right
  apply fixedFirst (p := 31) (u := u31) (hu := u31_pow) (K := H11)
  · decide
  · rw [factor_card u11 u11_pow]
    decide
  · change ∀ a b, scalar u31 a = scalar u31 b → a = b
    decide

private lemma eval_linear {R : Type} [CommRing R] (f : FreeGroup (Fin 2) →* Multiplicative R)
    (w : FreeGroup (Fin 2)) :
    (f w).toAdd = ((expSum 0 w).toAdd : R) * (f (FreeGroup.of 0)).toAdd +
      ((expSum 1 w).toAdd : R) * (f (FreeGroup.of 1)).toAdd := by
  let c (i : Fin 2) : Multiplicative ℤ →* Multiplicative R :=
    ((AddMonoidHom.mulRight (f (FreeGroup.of i)).toAdd).comp (Int.castAddHom R)).toMultiplicative
  let L := (c 0).comp (expSum 0) * (c 1).comp (expSum 1)
  have L_apply (v : FreeGroup (Fin 2)) :
      (L v).toAdd = ((expSum 0 v).toAdd : R) * (f (FreeGroup.of 0)).toAdd +
        ((expSum 1 v).toAdd : R) * (f (FreeGroup.of 1)).toAdd := rfl
  have hf : f = L := by
    apply FreeGroup.ext_hom
    intro i
    apply toAdd.injective
    rw [L_apply]
    fin_cases i <;> simp [expSum]
  exact (congrArg (fun hom : FreeGroup (Fin 2) →* Multiplicative R => (hom w).toAdd) hf).trans
    (L_apply w)

private def detOf {R : Type} [CommRing R]
    (f₀ f₁ : FreeGroup (Fin 2) →* Multiplicative R) : R :=
  (f₀ (FreeGroup.of 0)).toAdd * (f₁ (FreeGroup.of 1)).toAdd -
    (f₁ (FreeGroup.of 0)).toAdd * (f₀ (FreeGroup.of 1)).toAdd

private lemma det_comp {R : Type} [CommRing R]
    (f₀ f₁ : FreeGroup (Fin 2) →* Multiplicative R) (φ : MulAut (FreeGroup (Fin 2))) :
    detOf (f₀.comp φ.toMonoidHom) (f₁.comp φ.toMonoidHom) = (abDet φ : R) * detOf f₀ f₁ := by
  unfold detOf
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [eval_linear f₀ (φ (FreeGroup.of 0)), eval_linear f₁ (φ (FreeGroup.of 1)),
    eval_linear f₁ (φ (FreeGroup.of 0)), eval_linear f₀ (φ (FreeGroup.of 1))]
  simp only [abDet, Int.cast_sub, Int.cast_mul]
  ring

private lemma abDet_sign (φ : MulAut (FreeGroup (Fin 2))) : abDet φ = 1 ∨ abDet φ = -1 := by
  have he (i : Fin 2) :
      ((expSum i).comp φ.toMonoidHom).comp φ.symm.toMonoidHom = expSum i := by
    apply MonoidHom.ext
    intro w
    simp
  have h := det_comp ((expSum 0).comp φ.toMonoidHom) ((expSum 1).comp φ.toMonoidHom) φ.symm
  rw [he 0, he 1, det_comp] at h
  have h1 : detOf (expSum 0) (expSum 1) = 1 := by simp [detOf, expSum]
  have hprod : abDet φ * abDet φ.symm = 1 := by simpa [h1, mul_comm] using h.symm
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with hpos | hneg
  · exact Or.inl hpos.1
  · exact Or.inr hneg.1

private lemma rho_det : detOf (q₀.comp rho) (q₁.comp rho) = 1 := by
  simp [detOf, rho]
  decide

private lemma sigma_det : detOf (q₀.comp sigma) (q₁.comp sigma) = 2 := by
  simp [detOf, sigma]
  decide

private lemma sigma_not_equiv (α : MulAut G) (φ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ w, sigma w = α (rho (φ w))) : False := by
  have h₀ : q₀.comp sigma = (q₀.comp rho).comp φ.toMonoidHom := by
    apply MonoidHom.ext
    intro w
    exact (congrArg q₀ (h w)).trans (q₀_fixed α _)
  have h₁ : q₁.comp sigma = (q₁.comp rho).comp φ.toMonoidHom := by
    apply MonoidHom.ext
    intro w
    exact (congrArg q₁ (h w)).trans (q₁_fixed α _)
  have hd : (2 : ZMod 5) = (abDet φ : ZMod 5) := calc
    _ = detOf (q₀.comp sigma) (q₁.comp sigma) := sigma_det.symm
    _ = _ := by rw [h₀, h₁, det_comp, rho_det, mul_one]
  rcases abDet_sign φ with hpos | hneg
  · rw [hpos, Int.cast_one] at hd
    exact (by decide : (2 : ZMod 5) ≠ 1) hd
  · rw [hneg, Int.cast_neg, Int.cast_one] at hd
    exact (by decide : (2 : ZMod 5) ≠ -1) hd

private lemma not_almostNice : ¬ AlmostNice G := by
  rintro ⟨τ, _, ht⟩
  obtain ⟨α, φ, hr⟩ := ht rho rho_surj
  obtain ⟨β, ψ, hs⟩ := ht sigma sigma_surj
  apply sigma_not_equiv (α.symm.trans β) (ψ.trans φ.symm)
  intro w
  simp only [MulEquiv.trans_apply, hr, hs, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

end Mo161031

open Mo161031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161031.main) := by
  intro h
  apply not_almostNice
  rcases h G noncommutative ⟨rho, rho_surj⟩ with hn | ha
  · obtain ⟨τ, ht, hτ⟩ := hn
    refine ⟨τ, ht, fun σ hs => ?_⟩
    obtain ⟨α, φ, _, hσ⟩ := hτ σ hs
    exact ⟨α, φ, hσ⟩
  · exact ha
