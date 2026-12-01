import OMAStatements.S_mo_316933

open Polynomial

private lemma aeval_surjective_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Function.Surjective (aeval z : ℝ[X] →ₐ[ℝ] ℂ) := by
  intro u
  refine ⟨C (u.re - (u.im / z.im) * z.re) + C (u.im / z.im) * X, ?_⟩
  apply Complex.ext
  · simp [Complex.add_re, Complex.sub_re, Complex.mul_re]
  · simp [Complex.add_im, Complex.mul_im, div_mul_cancel₀ _ hz]

/-- A linear constraint admitting corrections of zero value has a maximal kernel
when multiplication by kernel elements acts through evaluation. -/
private lemma maximal_constraint (z : ℂ) (hz : z.im ≠ 0) (L : ℝ[X] →ₗ[ℝ] ℂ)
    (h_one : L 1 = 0)
    (h_mul : ∀ a b, L a = 0 → L (a * b) = aeval z a * L b)
    (h_correct : ∀ c : ℂ, ∃ f : ℝ[X], aeval z f = 0 ∧ L f = c) :
    ∃ A : Subalgebra ℝ ℝ[X], (A : Set ℝ[X]) = {f | L f = 0} ∧ IsCoatom A ∧
      Module.finrank ℝ (ℝ[X] ⧸ A.toSubmodule) = 2 := by
  let A : Subalgebra ℝ ℝ[X] :=
    { carrier := {f | L f = 0}
      add_mem' := fun {a b} ha hb => by
        change L (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      mul_mem' := fun {a b} ha hb => by
        change L (a * b) = 0
        rw [h_mul a b ha, hb, mul_zero]
      algebraMap_mem' := fun r => by
        change L (algebraMap ℝ ℝ[X] r) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h_one, smul_zero] }
  have h_surj : Function.Surjective L := fun c =>
    let ⟨f, _, hf⟩ := h_correct c
    ⟨f, hf⟩
  have h_eval (c : ℂ) : ∃ a : ℝ[X], a ∈ A ∧ aeval z a = c := by
    obtain ⟨p, hp⟩ := aeval_surjective_of_im_ne_zero hz c
    obtain ⟨f, hf, hLf⟩ := h_correct (L p)
    refine ⟨p - f, ?_, by rw [map_sub, hp, hf, sub_zero]⟩
    change L (p - f) = 0
    rw [map_sub, hLf, sub_self]
  refine ⟨A, rfl, SetLike.isCoatom_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := h_surj 1
    intro h_top
    have h : f ∈ A := h_top ▸ Algebra.mem_top
    change L f = 0 at h
    exact one_ne_zero (hf.symm.trans h)
  · intro B f hAB hf hfB
    change ¬ L f = 0 at hf
    apply top_unique
    intro g _
    obtain ⟨a, ha, hva⟩ := h_eval (L g / L f)
    have h_diff : g - a * f ∈ A := by
      change L (g - a * f) = 0
      rw [map_sub, h_mul a f ha, hva, div_mul_cancel₀ _ hf, sub_self]
    have h_sum := B.add_mem (hAB h_diff) (B.mul_mem (hAB ha) hfB)
    rwa [sub_add_cancel] at h_sum
  · change Module.finrank ℝ (ℝ[X] ⧸ LinearMap.ker L) = 2
    exact (L.quotKerEquivOfSurjective h_surj).finrank_eq.trans Complex.finrank_real_complex

private noncomputable def conjugateQuadratic (z : ℂ) : ℝ[X] :=
  (X - C z.re) ^ 2 + C (z.im ^ 2)

private lemma aeval_conjugateQuadratic (z w : ℂ) :
    aeval w (conjugateQuadratic z) = (w - z) * (w - (starRingEnd ℂ) z) := by
  have h_conj : (z.re : ℂ) - z.im * Complex.I = (starRingEnd ℂ) z := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  calc
    aeval w (conjugateQuadratic z) = (w - (z.re : ℂ)) ^ 2 + (z.im : ℂ) ^ 2 := by
      simp [conjugateQuadratic, Complex.coe_algebraMap]
    _ = (w - ((z.re : ℂ) + z.im * Complex.I)) *
        (w - ((z.re : ℂ) - z.im * Complex.I)) := by
      linear_combination (z.im : ℂ) ^ 2 * Complex.I_sq
    _ = _ := by rw [Complex.re_add_im, h_conj]

private lemma aeval_derivative_conjugateQuadratic_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    aeval z (derivative (conjugateQuadratic z)) ≠ 0 := by
  have h_deriv : aeval z (derivative (conjugateQuadratic z)) =
      (z - (z.re : ℂ)) + (z - (z.re : ℂ)) := by
    simp [conjugateQuadratic, pow_two, derivative_mul, map_sub, Complex.coe_algebraMap]
  intro h
  have him := congrArg Complex.im (h_deriv.symm.trans h)
  simp [Complex.add_im, Complex.sub_im] at him
  exact hz (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_316933.main := by
  constructor
  · intro z hz
    let L := (aeval z : ℝ[X] →ₐ[ℝ] ℂ).toLinearMap.comp derivative
    have h_one : L 1 = 0 := by simp [L]
    have h_mul (a b : ℝ[X]) (ha : L a = 0) :
        L (a * b) = aeval z a * L b := by
      change aeval z (derivative a) = 0 at ha
      change aeval z (derivative (a * b)) = aeval z a * aeval z (derivative b)
      simp [derivative_mul, ha]
    have h_correct (c : ℂ) : ∃ f : ℝ[X], aeval z f = 0 ∧ L f = c := by
      let q := conjugateQuadratic z
      have hq : aeval z q = 0 := by simp [q, aeval_conjugateQuadratic]
      have hq' : L q ≠ 0 := aeval_derivative_conjugateQuadratic_ne_zero hz
      obtain ⟨p, hp⟩ := aeval_surjective_of_im_ne_zero hz (c / L q)
      refine ⟨q * p, by simp [hq], ?_⟩
      change aeval z (derivative (q * p)) = c
      rw [derivative_mul, map_add, map_mul, map_mul, hq, zero_mul, add_zero, hp]
      change L q * (c / L q) = c
      rw [mul_comm, div_mul_cancel₀ _ hq']
    exact maximal_constraint z hz L h_one h_mul h_correct
  · intro z w hz hw hwz hwconj
    let L : ℝ[X] →ₗ[ℝ] ℂ := (aeval z).toLinearMap - (aeval w).toLinearMap
    have h_one : L 1 = 0 := by simp [L]
    have h_mul (a b : ℝ[X]) (ha : L a = 0) :
        L (a * b) = aeval z a * L b := by
      change aeval z a - aeval w a = 0 at ha
      change aeval z (a * b) - aeval w (a * b) = aeval z a * (aeval z b - aeval w b)
      rw [map_mul, map_mul, ← sub_eq_zero.mp ha, mul_sub]
    have h_correct (c : ℂ) : ∃ f : ℝ[X], aeval z f = 0 ∧ L f = c := by
      let q := conjugateQuadratic z
      have hqz : aeval z q = 0 := by simp [q, aeval_conjugateQuadratic]
      have hqw : aeval w q ≠ 0 := by
        change aeval w (conjugateQuadratic z) ≠ 0
        rw [aeval_conjugateQuadratic]
        exact mul_ne_zero (sub_ne_zero.mpr hwz) (sub_ne_zero.mpr hwconj)
      obtain ⟨p, hp⟩ := aeval_surjective_of_im_ne_zero hw (-c / aeval w q)
      refine ⟨q * p, by simp [hqz], ?_⟩
      change aeval z (q * p) - aeval w (q * p) = c
      rw [map_mul, map_mul, hqz, zero_mul, hp, mul_comm, div_mul_cancel₀ _ hqw,
        zero_sub, neg_neg]
    obtain ⟨A, hA, h_max, h_dim⟩ := maximal_constraint z hz L h_one h_mul h_correct
    refine ⟨A, ?_, h_max, h_dim⟩
    rw [hA]
    ext f
    exact sub_eq_zero
