import OMAStatements.S_mo_248241
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_248241

noncomputable def phi {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K) :
    Polynomial K →+* RatFunc K :=
  Polynomial.eval₂RingHom ((rfC K).comp conj) x

lemma phi_inj {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K)
    (hx : Transcendental K x) : Function.Injective (phi conj x) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  apply hx
  refine ⟨f.map conj, (Polynomial.map_ne_zero_iff conj.injective).2 hne, ?_⟩
  simp only [phi, Polynomial.coe_eval₂RingHom] at hf
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hf

lemma trans_X (K : Type) [Field K] : Transcendental K (rfX K) :=
  (transcendental_algebraMap_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).2
    (Polynomial.transcendental_X K)

lemma trans_negInv (K : Type) [Field K] : Transcendental K (-(rfX K)⁻¹) := by
  intro h
  apply trans_X K
  have := h.neg
  rw [neg_neg] at this
  exact IsAlgebraic.inv_iff.1 this

noncomputable def sig {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K)
    (hx : Transcendental K x) : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (phi conj x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (phi_inj conj x hx))

lemma rfC_eq_C (K : Type) [Field K] (c : K) :
    algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) = rfC K c :=
  (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c).symm

lemma sig_poly {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K)
    (hx : Transcendental K x) (p : Polynomial K) :
    sig conj x hx (algebraMap (Polynomial K) (RatFunc K) p) = phi conj x p := by
  have := RatFunc.liftRingHom_apply_div (phi conj x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (phi_inj conj x hx)) p 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

lemma sig_C {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K)
    (hx : Transcendental K x) (c : K) : sig conj x hx (rfC K c) = rfC K (conj c) := by
  rw [← rfC_eq_C, sig_poly]; simp [phi]

lemma sig_X {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K)
    (hx : Transcendental K x) : sig conj x hx (rfX K) = x := by
  rw [sig_poly]; simp [phi]

lemma sig_div {K : Type} [Field K] (conj : K →+* K) (x : RatFunc K)
    (hx : Transcendental K x) (f g : Polynomial K) :
    sig conj x hx (algebraMap (Polynomial K) (RatFunc K) f /
      algebraMap (Polynomial K) (RatFunc K) g) =
      Polynomial.eval₂ ((rfC K).comp conj) x f / Polynomial.eval₂ ((rfC K).comp conj) x g := by
  rw [map_div₀, sig_poly, sig_poly]; rfl

lemma ext' {K : Type} [Field K] {τ₁ τ₂ : RatFunc K →+* RatFunc K}
    (hc : ∀ c : K, τ₁ (rfC K c) = τ₂ (rfC K c))
    (hx : τ₁ (rfX K) = τ₂ (rfX K)) : τ₁ = τ₂ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext
  · intro c; simpa [rfC_eq_C] using hc c
  · simpa using hx

end OMA_Helpers

open OMA_Helpers OMA.S_mo_248241 in
theorem OMA.solution : type_of% @OMA.S_mo_248241.main := by
  intro K _ conj I hcc hI hcI hsq
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply hsq 1 0 (map_one conj) (map_zero conj)
    have : (1 : K) = -1 := by
      have : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, h]
      linear_combination this
    rw [← this]; ring
  have hX0 : rfX K ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hC2 : rfC K 2 = 2 := map_ofNat _ 2
  have h2' : (2 : RatFunc K) ≠ 0 := by rw [← hC2]; simpa using h2
  have hI0 : I ≠ 0 := by rintro rfl; apply h2; linear_combination 2 * hI
  have hI' : rfC K I ≠ 0 := by simpa using hI0
  set σ := sig conj _ (trans_negInv K) with hσdef
  have hσC : ∀ c, σ (rfC K c) = rfC K (conj c) := sig_C conj _ (trans_negInv K)
  have hσX : σ (rfX K) = -(rfX K)⁻¹ := sig_X conj _ (trans_negInv K)
  have hσσ : ∀ r, σ (σ r) = r := by
    intro r
    have : σ.comp σ = RingHom.id _ := by
      apply ext'
      · intro c; rw [RingHom.comp_apply, hσC, hσC, hcc]; rfl
      · simp only [RingHom.comp_apply, hσX, map_neg, map_inv₀, RingHom.id_apply]
        field_simp
    exact congrArg (fun φ => φ r) this
  have hσI : σ (rfC K I) = - rfC K I := by rw [hσC, hcI, map_neg]
  have hσ2 : σ 2 = 2 := map_ofNat _ 2
  refine ⟨⟨σ, hσC, hσX, ?_, hσσ, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hσX]; field_simp
  · intro f g _; exact sig_div conj _ (trans_negInv K) f g
  · intro τ hτc hτx; apply ext'
    · intro c; rw [hτc, hσC]
    · rw [hτx, hσX]
  · intro r
    refine ⟨(r + σ r) / 2, (r - σ r) / (2 * rfC K I), ?_, ?_, ?_, ?_⟩
    · rw [map_div₀, map_add, hσσ, hσ2, add_comm]
    · rw [map_div₀, map_sub, hσσ, map_mul, hσ2, hσI]
      field_simp; ring
    · field_simp; ring
    · intro s₁ s₂ h1 h2s hr
      have hsr : σ r = s₁ - rfC K I * s₂ := by
        rw [hr, map_add, map_mul, h1, h2s, hσI]; ring
      rw [hsr, hr]
      constructor
      · field_simp; ring
      · field_simp; ring
  · intro X Y
    have hII : rfC K I * rfC K I = -1 := by rw [← map_mul, hI, map_neg, map_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [X, hC2, map_div₀, map_sub, map_inv₀, hσX, hσ2]
      field_simp; ring
    · simp only [Y, hC2, map_div₀, map_mul, map_add, map_inv₀, hσX, hσ2, hσI]
      field_simp; ring
    · simp only [X, Y, hC2]
      field_simp
      linear_combination (rfX K ^ 2 + 1) ^ 2 * hII
    · simp only [X, Y, hC2]
      field_simp
      linear_combination -(rfX K ^ 2 + 1) * hII
    · simp only [X, Y, hC2, hσX]
      field_simp
      linear_combination (rfX K ^ 2 + 1) * hII
  · refine ⟨sig conj _ (trans_X K), sig_C conj _ (trans_X K), sig_X conj _ (trans_X K), ?_, ?_⟩
    · intro r
      have : (sig conj _ (trans_X K)).comp (sig conj _ (trans_X K)) = RingHom.id _ := by
        apply ext'
        · intro c; rw [RingHom.comp_apply, sig_C, sig_C, hcc]; rfl
        · rw [RingHom.comp_apply, sig_X, sig_X]; rfl
      exact congrArg (fun φ => φ r) this
    · rw [sig_X]
      intro h
      apply trans_X K
      refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
        linear_combination h
  · intro M
    refine ⟨?_, ?_⟩
    · simp [M, matMul2, matConj2]
    · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, lam, hdet, hlam, hA⟩
      simp only [M, matMul2, matScale2, matConj2, Prod.mk.injEq, mul_zero, mul_one, zero_add,
        add_zero, mul_neg] at hA hdet
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hA
      have hb := congrArg conj e1
      have hd := congrArg conj e3
      rw [map_mul, hcc] at hb hd
      have key : 1 + lam * conj lam = 0 := by
        by_contra hN
        apply hdet
        have ha : a = 0 := by
          have : a * (1 + lam * conj lam) = 0 := by
            rw [hb] at e2; linear_combination -e2
          simpa [hN] using this
        have hc : c = 0 := by
          have : c * (1 + lam * conj lam) = 0 := by
            rw [hd] at e4; linear_combination -e4
          simpa [hN] using this
        rw [ha, hc]; ring
      apply hsq ((lam + conj lam) / 2) ((lam - conj lam) / (2 * I))
      · rw [map_div₀, map_add, hcc, map_ofNat, add_comm]
      · rw [map_div₀, map_sub, hcc, map_mul, map_ofNat, hcI]
        field_simp; ring
      · field_simp
        linear_combination (2*lam*conj lam + lam^2 + conj lam^2 + 4) * hI - 4 * key
