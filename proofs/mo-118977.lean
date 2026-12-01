import OMAStatements.S_mo_118977

open Matrix MeasureTheory
open OMA.S_mo_118977

private noncomputable def identityIndicator (a : M) : ℂ :=
  if a = 1 then 1 else 0

private lemma identityIndicator_class : ClassFn identityIndicator := by
  intro a _ b _
  exact if_congr mul_eq_one_comm rfl rfl

private lemma log_identityIndicator (x : ℝ) :
    logFn identityIndicator x = if x = 0 then 1 else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    have hmem : (0 : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    have hmat : (!![(1 : ℂ), 0; 0, 1] : M) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simp [logFn, identityIndicator, hmem, hmat]
  · rw [if_neg hx]
    unfold logFn
    split_ifs with hmem
    · unfold identityIndicator
      apply if_neg
      intro hmat
      have hcos : Real.cos x = 1 := by
        simpa [Complex.exp_ofReal_mul_I_re] using
          congrArg (fun a : M => (a 0 0).re) hmat
      have hleft : -(2 * Real.pi) < x := by linarith [hmem.1, Real.pi_pos]
      have hright : x < 2 * Real.pi := by linarith [hmem.2, Real.pi_pos]
      exact hx ((Real.cos_eq_one_iff_of_lt_of_lt hleft hright).mp hcos)
    · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118977.main) := by
  intro h
  have hzero : logFn (fun _ : M => 0) = fun _ => 0 := by
    funext x
    simp [logFn]
  have hs : Function.support (logFn identityIndicator) = ({0} : Set ℝ) := by
    ext x
    by_cases hx : x = 0 <;> simp [Function.mem_support, log_identityIndicator, hx]
  have hsupport : tsupport (logFn identityIndicator) = ({0} : Set ℝ) := by
    rw [tsupport, hs, closure_singleton]
  have hft : ft (logFn (fun _ : M => 0)) = ft (logFn identityIndicator) := by
    funext ξ
    rw [hzero]
    have hae : (fun x : ℝ => Complex.exp (-(ξ * x : ℝ) * Complex.I) *
        logFn identityIndicator x) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
      simp [log_identityIndicator, hx]
    simpa [ft] using (integral_congr_ae hae).symm
  have heq := h (fun _ => 0) identityIndicator (by intro a _ b _; rfl)
    identityIndicator_class
    (by simpa [hzero, tsupport] using (convex_empty : Convex ℝ (∅ : Set ℝ)))
    (by rw [hsupport]; exact convex_singleton 0) hft
  rw [hzero, hsupport] at heq
  simp [tsupport] at heq
