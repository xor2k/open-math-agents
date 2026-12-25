import OMAStatements.S_mo_96504

open OMA.S_mo_96504 PowerSeries

lemma o260_antideriv (s : PowerSeries ℚ) :
    ∃ S : PowerSeries ℚ, constantCoeff S = 0 ∧ d⁄dX ℚ S = s := by
  refine ⟨mk fun n => if n = 0 then 0 else coeff (n - 1) s / n, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  · ext n
    rw [coeff_derivative, coeff_mk]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    push_cast
    field_simp

lemma o260_expsol (s : PowerSeries ℚ) :
    ∃ e : (PowerSeries ℚ)ˣ, d⁄dX ℚ (e : PowerSeries ℚ) = s * e := by
  obtain ⟨S, hS0, hS⟩ := o260_antideriv s
  have hsub : HasSubst S := HasSubst.of_constantCoeff_zero' hS0
  have hc : coeff 0 ((exp ℚ).subst S) = 1 := by
    rw [coeff_subst' hsub, finsum_eq_single _ 0]
    · simp
    · intro d hd
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hS0, zero_pow hd, smul_zero]
  have hu : IsUnit ((exp ℚ).subst S) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hc]
    exact isUnit_one
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, derivative_subst hsub, derivative_exp, hS, mul_comm]

lemma o260_red (R : PowerSeries ℚ) : ∃ e : (PowerSeries ℚ)ˣ, ∀ f : PowerSeries ℚ,
    crit R ((e : PowerSeries ℚ) * f) = (e : PowerSeries ℚ) * crit (C (constantCoeff R)) f := by
  have hdvd : (X : PowerSeries ℚ) ∣ R - C (constantCoeff R) := by
    rw [X_dvd_iff]
    simp
  obtain ⟨s, hs⟩ := hdvd
  obtain ⟨e, he⟩ := o260_expsol (-s)
  refine ⟨e, fun f => ?_⟩
  unfold crit
  rw [Derivation.leibniz, he, smul_eq_mul, smul_eq_mul]
  linear_combination ((e : PowerSeries ℚ) * f) * hs

lemma o260_coeff (h : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * d⁄dX ℚ h) = (n : ℚ) * coeff n h := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma o260_eigen (a b : ℚ) (h : PowerSeries ℚ) (h0 : h ≠ 0)
    (hh : crit (C a) h = C b * h) : ∃ n : ℕ, b = a + n := by
  have : ∃ n, coeff n h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (by ext n; simpa using hc n)
  obtain ⟨n, hn⟩ := this
  refine ⟨n, ?_⟩
  have h2 := congrArg (coeff n) hh
  unfold crit at h2
  rw [map_add, o260_coeff, coeff_C_mul, coeff_C_mul] at h2
  have h3 : (b - (a + n)) * coeff n h = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exact absurd h4 hn

lemma o260_half (R R' : PowerSeries ℚ) (E : PowerSeries ℚ ≃ₗ[ℚ] PowerSeries ℚ)
    (hE : ∀ f, E (crit R f) = crit R' (E f)) :
    ∃ n : ℕ, constantCoeff R = constantCoeff R' + n := by
  obtain ⟨e, he⟩ := o260_red R
  obtain ⟨e', he'⟩ := o260_red R'
  set c := constantCoeff R
  set c' := constantCoeff R'
  have h1 : crit (C c) 1 = C c * 1 := by unfold crit; simp
  let g := E (e : PowerSeries ℚ)
  have hg0 : g ≠ 0 := by
    intro hz
    have : (e : PowerSeries ℚ) = 0 := E.injective (by rw [map_zero]; exact hz)
    exact e.ne_zero this
  have hg : crit R' g = C c * g := by
    have := hE ((e : PowerSeries ℚ) * 1)
    rw [he, h1] at this
    simp only [mul_one] at this
    rw [← this, mul_comm, ← smul_eq_C_mul, LinearEquiv.map_smul, smul_eq_C_mul]
  let h := ((e'⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * g
  have hge : g = (e' : PowerSeries ℚ) * h := by
    simp only [h, ← mul_assoc, Units.mul_inv, one_mul]
  have h0 : h ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hge
    exact hg0 hge
  have hh : crit (C c') h = C c * h := by
    rw [hge, he'] at hg
    calc crit (C c') h
        = ((e'⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * ((e' : PowerSeries ℚ) * crit (C c') h) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((e'⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (C c * ((e' : PowerSeries ℚ) * h)) := by
          rw [hg]
      _ = C c * h := by
          rw [mul_left_comm, ← mul_assoc ((e'⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ),
            Units.inv_mul, one_mul]
  exact o260_eigen c' c h h0 hh

theorem OMA.solution : type_of% @OMA.S_mo_96504.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    obtain ⟨e, he⟩ := o260_expsol (-R)
    refine ⟨e, fun f => ?_⟩
    have key : d⁄dX ℚ ((e : PowerSeries ℚ) * f) + R * ((e : PowerSeries ℚ) * f) =
        (e : PowerSeries ℚ) * d⁄dX ℚ f := by
      rw [Derivation.leibniz, he, smul_eq_mul, smul_eq_mul]
      ring
    rw [key, ← mul_assoc, Units.inv_mul, one_mul]
  · intro R hR
    obtain ⟨e, he⟩ := o260_red R
    refine ⟨e, fun f => ?_⟩
    rw [he, hR, map_zero, ← mul_assoc, Units.inv_mul, one_mul]
  · intro R R'
    constructor
    · rintro ⟨E, hE⟩
      obtain ⟨n, hn⟩ := o260_half R R' E hE
      obtain ⟨m, hm⟩ := o260_half R' R E.symm (fun f => by
        apply E.injective
        rw [LinearEquiv.apply_symm_apply, hE, LinearEquiv.apply_symm_apply])
      have : ((n : ℚ) + m) = 0 := by linarith
      have hn0 : (n : ℚ) = 0 := by
        have h1 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
        have h2 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        linarith
      rw [hn, hn0, add_zero]
    · intro hc
      obtain ⟨e, he⟩ := o260_red R
      obtain ⟨e', he'⟩ := o260_red R'
      let u : (PowerSeries ℚ)ˣ := e' * e⁻¹
      let E : PowerSeries ℚ ≃ₗ[ℚ] PowerSeries ℚ :=
        { toFun := fun f => (u : PowerSeries ℚ) * f
          invFun := fun f => ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * f
          map_add' := fun f g => mul_add _ f g
          map_smul' := fun r f => by simp
          left_inv := fun f => by simp only [← mul_assoc, Units.inv_mul, one_mul]
          right_inv := fun f => by simp only [← mul_assoc, Units.mul_inv, one_mul] }
      refine ⟨E, fun f => ?_⟩
      have hf : f = (e : PowerSeries ℚ) * (((e⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * f) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      show (u : PowerSeries ℚ) * crit R f = crit R' ((u : PowerSeries ℚ) * f)
      have hu : (u : PowerSeries ℚ) * f =
          (e' : PowerSeries ℚ) * (((e⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * f) := by
        simp only [u, Units.val_mul, mul_assoc]
      rw [hu, he', ← hc]
      conv_lhs => rw [hf, he]
      simp only [u, Units.val_mul, mul_assoc]
      rw [← mul_assoc ((e⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ), Units.inv_mul, one_mul]
