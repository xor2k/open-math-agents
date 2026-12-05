import OMAStatements.S_mo_351954

open OMA.S_mo_351954

noncomputable def mo351954Conformal (f : ℝ → ℝ) (hs : ContDiff ℝ ⊤ f)
    (hp : ∀ x, 0 < f x) (ht : ∀ x, f (x + 1) = f x) : Metric where
  E p := f p.1
  F _ := 0
  G p := f p.1
  regE := ⟨hs.comp contDiff_fst, fun x _ => ht x, fun _ _ => rfl⟩
  regF := ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩
  regG := ⟨hs.comp contDiff_fst, fun x _ => ht x, fun _ _ => rfl⟩
  pos p := hp p.1
  detPos p := by simpa using mul_pos (hp p.1) (hp p.1)

lemma mo351954Density (f : ℝ → ℝ) (hs : ContDiff ℝ ⊤ f)
    (hp : ∀ x, 0 < f x) (ht : ∀ x, f (x + 1) = f x) (x y : ℝ) :
    (mo351954Conformal f hs hp ht).density (x, y) = -(deriv f x)^2 / 2 := by
  have h : f x ≠ 0 := ne_of_gt (hp x)
  have hsq : Real.sqrt (f x * f x) = f x := by
    rw [← pow_two, Real.sqrt_sq (hp x).le]
  simp [Metric.density, Metric.pair, Metric.XX, Metric.YY, Metric.XY, Metric.sharp,
    dx, dy, mo351954Conformal, deriv_const, hsq]
  field_simp [h]
  ring

lemma mo351954Number (f : ℝ → ℝ) (hs : ContDiff ℝ ⊤ f)
    (hp : ∀ x, 0 < f x) (ht : ∀ x, f (x + 1) = f x) :
    (mo351954Conformal f hs hp ht).number = ∫ x in (0 : ℝ)..1, -(deriv f x)^2 / 2 := by
  unfold Metric.number
  simp_rw [mo351954Density]
  simp

lemma mo351954Deriv (a x : ℝ) :
    deriv (fun t : ℝ => 2 + Real.sin (a * t)) x = a * Real.cos (a * x) := by
  have hm : HasDerivAt (fun t : ℝ => a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  simpa [mul_comm] using ((Real.hasDerivAt_sin (a * x)).comp x hm).const_add 2 |>.deriv

theorem OMA.solution : type_of% @OMA.S_mo_351954.main := by
  let a : ℝ := 2 * Real.pi
  have ha : 0 < a := mul_pos (by norm_num) Real.pi_pos
  have hf : ContDiff ℝ ⊤ (fun t : ℝ => 2 + Real.sin (a * t)) :=
    contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hp (x : ℝ) : 0 < 2 + Real.sin (a * x) := by
    linarith [Real.neg_one_le_sin (a * x)]
  have ht (x : ℝ) : 2 + Real.sin (a * (x + 1)) = 2 + Real.sin (a * x) := by
    rw [mul_add, mul_one]
    exact congrArg (fun z : ℝ => 2 + z) (Real.sin_add_two_pi (a * x))
  refine ⟨mo351954Conformal (fun _ => 1) contDiff_const (fun _ => by norm_num) (fun _ => rfl),
    mo351954Conformal (fun t => 2 + Real.sin (a * t)) hf hp ht, ?_, ?_⟩
  · rw [mo351954Number]
    simp
  · rw [mo351954Number]
    simp_rw [mo351954Deriv]
    have hcont : Continuous fun x : ℝ => (a * Real.cos (a * x)) ^ 2 / 2 := by fun_prop
    let A : ℝ → ℝ := fun x => (a ^ 2 / 4) * x +
      (a / 4) * (Real.sin (a * x) * Real.cos (a * x))
    have hA (x : ℝ) : HasDerivAt A ((a * Real.cos (a * x)) ^ 2 / 2) x := by
      have hm : HasDerivAt (fun t : ℝ => a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have hsin := (Real.hasDerivAt_sin (a * x)).comp x hm
      have hcos := (Real.hasDerivAt_cos (a * x)).comp x hm
      have hd := ((hasDerivAt_id x).const_mul (a ^ 2 / 4)).add
        ((hsin.mul hcos).const_mul (a / 4))
      have he : (a * Real.cos (a * x)) ^ 2 / 2 =
          a ^ 2 / 4 * 1 + a / 4 *
            (Real.cos (a * x) * a * Real.cos (a * x) +
              Real.sin (a * x) * (-Real.sin (a * x) * a)) := by
        linear_combination (a ^ 2 / 4) * Real.sin_sq_add_cos_sq (a * x)
      rw [he]
      convert hd using 1 <;> rfl
    have hA0 : A 0 = 0 := by simp [A]
    have hA1 : A 1 = a ^ 2 / 4 := by
      have hsin : Real.sin a = 0 := Real.sin_two_pi
      simp [A, hsin]
    have hv : (∫ x in (0 : ℝ)..1, (a * Real.cos (a * x)) ^ 2 / 2) = a ^ 2 / 4 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hA x)
        (hcont.intervalIntegrable 0 1), hA1, hA0, sub_zero]
    simp_rw [neg_div, intervalIntegral.integral_neg]
    rw [hv]
    exact neg_neg_of_pos (by positivity)
