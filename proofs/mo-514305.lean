import OMAStatements.S_mo_514305

open OMA.S_mo_514305

private lemma lift_compatible_seq {A : Type*} [CommRing A] (I : Ideal A) [IsAdicComplete I A]
    (a : ∀ n : ℕ, A ⧸ I ^ n)
    (hcompat : ∀ n : ℕ,
      Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (a (n + 1)) = a n) :
    ∃! x : A, ∀ n : ℕ, Ideal.Quotient.mk (I ^ n) x = a n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (a n)
  have hmem : ∀ n : ℕ, f (n + 1) - f n ∈ I ^ n := by
    intro n
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have := hcompat n
    rw [← hf (n + 1), ← hf n] at this
    simpa [Ideal.Quotient.factor_mk] using this
  have hmod : ∀ m n : ℕ, m ≤ n → f m ≡ f n [SMOD I ^ m • (⊤ : Submodule A A)] := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have h1 : f (k + 1) - f k ∈ I ^ k := hmem k
      have h2 : f k - f (k + 1) ∈ I ^ k := by
        simpa [neg_sub] using (I ^ k).neg_mem h1
      exact Ideal.pow_le_pow_right hmk h2
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I A) (f := f) (fun {m n} => hmod m n)
  refine ⟨x, ?_, ?_⟩
  · intro n
    have hxn := hx n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hxn
    rw [← hf n, Ideal.Quotient.eq]
    simpa [neg_sub] using (I ^ n).neg_mem hxn
  · intro y hy
    have hdiff : ∀ n : ℕ, y - x ∈ I ^ n := by
      intro n
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hy n]
      have hxn := hx n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hxn
      rw [← hf n]
      exact Ideal.Quotient.eq.mpr hxn
    have hdiff_smod : ∀ n : ℕ, y - x ≡ 0 [SMOD I ^ n • (⊤ : Submodule A A)] := by
      intro n
      rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
      exact hdiff n
    exact sub_eq_zero.mp (IsHausdorff.haus (inferInstance : IsHausdorff I A) (y - x) hdiff_smod)

theorem OMA.solution : type_of% @OMA.S_mo_514305.main := by
  intro A _ _ I _ hI W hcompat
  obtain ⟨x₁, hx₁, hx₁u⟩ := lift_compatible_seq I (fun n => (W n).a₁) fun n => by
    simpa using congrArg WeierstrassCurve.a₁ (hcompat n)
  obtain ⟨x₂, hx₂, hx₂u⟩ := lift_compatible_seq I (fun n => (W n).a₂) fun n => by
    simpa using congrArg WeierstrassCurve.a₂ (hcompat n)
  obtain ⟨x₃, hx₃, hx₃u⟩ := lift_compatible_seq I (fun n => (W n).a₃) fun n => by
    simpa using congrArg WeierstrassCurve.a₃ (hcompat n)
  obtain ⟨x₄, hx₄, hx₄u⟩ := lift_compatible_seq I (fun n => (W n).a₄) fun n => by
    simpa using congrArg WeierstrassCurve.a₄ (hcompat n)
  obtain ⟨x₆, hx₆, hx₆u⟩ := lift_compatible_seq I (fun n => (W n).a₆) fun n => by
    simpa using congrArg WeierstrassCurve.a₆ (hcompat n)
  let W_inf : WeierstrassCurve A := ⟨x₁, x₂, x₃, x₄, x₆⟩
  have hred : ∀ n : ℕ, W_inf.map (Ideal.Quotient.mk (I ^ n)) = W n := by
    intro n
    ext
    · exact hx₁ n
    · exact hx₂ n
    · exact hx₃ n
    · exact hx₄ n
    · exact hx₆ n
  have hunit : IsUnit (W 1).Δ → IsUnit W_inf.Δ := by
    intro hu
    have : Nontrivial (A ⧸ I ^ 1) :=
      Ideal.Quotient.nontrivial_iff.mpr (by
        rw [pow_one, hI]
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top)
    have hmap : Ideal.Quotient.mk (I ^ 1) W_inf.Δ = (W 1).Δ := by
      rw [← WeierstrassCurve.map_Δ, hred 1]
    by_contra hnu
    have hmem_max : W_inf.Δ ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    rw [← hI] at hmem_max
    have hzero : Ideal.Quotient.mk (I ^ 1) W_inf.Δ = 0 := by
      rw [pow_one, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem_max
    rw [hzero] at hmap
    rw [← hmap] at hu
    exact not_isUnit_zero hu
  refine ⟨W_inf, ⟨hred, hunit⟩, ?_⟩
  intro W' ⟨hred', _⟩
  ext
  · exact hx₁u W'.a₁ fun n => by simpa using congrArg WeierstrassCurve.a₁ (hred' n)
  · exact hx₂u W'.a₂ fun n => by simpa using congrArg WeierstrassCurve.a₂ (hred' n)
  · exact hx₃u W'.a₃ fun n => by simpa using congrArg WeierstrassCurve.a₃ (hred' n)
  · exact hx₄u W'.a₄ fun n => by simpa using congrArg WeierstrassCurve.a₄ (hred' n)
  · exact hx₆u W'.a₆ fun n => by simpa using congrArg WeierstrassCurve.a₆ (hred' n)
