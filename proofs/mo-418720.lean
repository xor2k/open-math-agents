import OMAStatements.S_mo_418720
open OMA.S_mo_418720
open MvPolynomial

lemma mo418720_subst_comp {k : Type*} [Field k] {d : ℕ}
    (w : Fin d → ℕ) {a b : F k} (h : a * b = 1) :
    (subst w a).comp (subst w b) = AlgHom.id (F k) (P k d) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hi : b ^ w i * a ^ w i = 1 := by
    rw [← mul_pow, mul_comm b a, h, one_pow]
  simp only [AlgHom.comp_apply, subst, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
  change C (b ^ w i) * (C (a ^ w i) * X i) = X i
  rw [← mul_assoc, ← C_mul, hi, map_one, one_mul]

noncomputable def mo418720_equiv {k : Type*} [Field k] {d : ℕ} (w : Fin d → ℕ) :
    P k d ≃ₐ[F k] P k d :=
  AlgEquiv.ofAlgHom (subst w RatFunc.X⁻¹) (subst w RatFunc.X)
    (mo418720_subst_comp w (inv_mul_cancel₀ RatFunc.X_ne_zero))
    (mo418720_subst_comp w (mul_inv_cancel₀ RatFunc.X_ne_zero))

theorem OMA.solution : type_of% @OMA.S_mo_418720.main := by
  intro k hk d w I
  let J : Ideal (P k d) := Ideal.span (liftF '' I.carrier)
  let K : Ideal (P k d) := Ideal.span (homF w '' I.carrier)
  let e := mo418720_equiv (k := k) w
  have he (f : P k d) : e f = subst w RatFunc.X⁻¹ f := rfl
  have hJK : J.map e.toRingHom = K := by
    change (Ideal.span (liftF '' I.carrier)).map e.toRingHom =
      Ideal.span (homF w '' I.carrier)
    rw [Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      change e (liftF f) ∈ K
      have hh : homF w f ∈ K := Ideal.subset_span ⟨f, hf, rfl⟩
      have hu : IsUnit (C ((RatFunc.X : F k) ^ deg w f) : P k d) :=
        (isUnit_iff_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)).map C
      rw [he]
      change C ((RatFunc.X : F k) ^ deg w f) *
        subst w RatFunc.X⁻¹ (liftF f) ∈ K at hh
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at hh
      simpa [← mul_assoc] using K.mul_mem_left (↑(u⁻¹) : P k d) hh
    · apply Ideal.span_le.mpr
      rintro _ ⟨f, hf, rfl⟩
      have hh : e (liftF f) ∈ Ideal.span (e.toRingHom '' (liftF '' I.carrier)) :=
        Ideal.subset_span ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      unfold homF
      rw [← he]
      exact Ideal.mul_mem_left _ _ hh
  let E : (P k d ⧸ J) ≃ₐ[F k] (P k d ⧸ K) :=
    Ideal.quotientEquivAlg J K e hJK.symm
  exact ⟨E, ⟨E.restrictScalars k, fun _ => rfl⟩,
    ⟨E.toLinearEquiv.restrictScalars (Polynomial k), fun _ => rfl⟩⟩
