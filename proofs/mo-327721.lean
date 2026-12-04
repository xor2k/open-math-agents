import OMAStatements.S_mo_327721

open OMA.S_mo_327721

lemma mo327721_den {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ≠ 0 := by
  intro he
  have he' : u = 1 := (sub_eq_zero.mp he).symm
  simpa [he'] using hu

lemma mo327721_chart_deriv (u : ℂ) (hu : 1 - u ≠ 0) :
    HasDerivAt chart (2 * Complex.I / (1 - u)^2) u := by
  have hn : HasDerivAt (fun z : ℂ => 1 + z) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℂ)
  have hd : HasDerivAt (fun z : ℂ => 1 - z) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℂ)
  have h : HasDerivAt chart
      (Complex.I * ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u)^2)) u :=
    (hn.div hd hu).const_mul Complex.I
  have he : Complex.I * ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u)^2) =
      2 * Complex.I / (1 - u)^2 := by ring
  rwa [he] at h

lemma mo327721_chart_sq (u : ℂ) (hu : 1 - u ≠ 0) :
    chart u ^ 2 + 1 = -4 * u / (1-u)^2 := by
  rw [chart, mul_pow, Complex.I_sq]
  field_simp
  ring

lemma mo327721_chart_inj (v u : ℂ) (hv : 1 - v ≠ 0) (hu : 1 - u ≠ 0)
    (he : chart v = chart u) : v = u := by
  unfold chart at he
  have h := mul_left_cancel₀ Complex.I_ne_zero he
  have hh := (div_eq_div_iff hv hu).mp h
  linear_combination hh / 2

lemma mo327721_exp_norm (t : ℝ) :
    ‖Complex.exp (((-4 * Real.pi : ℝ) : ℂ) * (t : ℂ))‖ =
      Real.exp (-4 * Real.pi * t) := by
  rw [Complex.norm_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_327721.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Complex.I_sq]
  · ext p
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨rfl, Complex.exp_ne_zero s⟩
    · rintro ⟨hp, hq⟩
      exact ⟨Complex.log p.2, Prod.ext hp.symm (Complex.exp_log hq)⟩
  · intro s
    simpa [Complex.I_sq] using
      And.intro (hasDerivAt_const s Complex.I) (Complex.hasDerivAt_exp s)
  · intro p hp
    obtain ⟨hr, hz⟩ := hp
    refine ⟨?_, ?_⟩
    · intro he
      exact hz (congrArg Prod.snd he)
    · rw [hr, Complex.I_im]
      exact fun he => one_ne_zero he.1
  · simp [chart]
  · simpa using mo327721_chart_deriv 0 (by simp)
  · let c : ℂ := 2 * Real.pi * Complex.I
    let a : ℂ := ((-4 * Real.pi : ℝ) : ℂ)
    let k : ℂ := Complex.exp a
    have ha : a = 2 * Complex.I * c := by
      dsimp [a, c]
      push_cast
      linear_combination (4 * (Real.pi : ℂ)) * Complex.I_sq.symm
    have hk : ‖k‖ < 1 := by
      have hh := mo327721_exp_norm 1
      simp only [Complex.ofReal_one, mul_one] at hh
      change ‖Complex.exp a‖ < 1
      rw [hh]
      exact Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hc : Complex.exp c = 1 := by
      simpa [c, mul_assoc, mul_comm, mul_left_comm] using Complex.exp_two_pi_mul_I
    refine ⟨fun u z => chart (u * Complex.exp (a * z)),
      fun _ z => Complex.exp (c * z), k, hk, Complex.exp_ne_zero _, ?_⟩
    intro u hu
    have hku : ‖k*u‖ < 1 := by
      rw [norm_mul]
      calc
        ‖k‖ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
        _ < 1 := by simpa using hu
    refine ⟨by simp, by simp, by simp [k, mul_comm], by simpa using hc, ?_, ?_⟩
    · intro hne he
      have he' : k * u = u :=
        mo327721_chart_inj _ _ (mo327721_den hku) (mo327721_den hu)
          (by simpa [k, mul_comm] using he)
      have hk1 : k = 1 := mul_right_cancel₀ hne (he'.trans (one_mul u).symm)
      simpa [hk1] using hk
    · intro t ht
      let v : ℂ := u * Complex.exp (a * (t : ℂ))
      have he : ‖Complex.exp (a * (t : ℂ))‖ ≤ 1 := by
        rw [mo327721_exp_norm t]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) ht.1)
      have hv : 1 - v ≠ 0 := mo327721_den (by
        dsimp [v]
        rw [norm_mul]
        calc
          ‖u‖ * ‖Complex.exp (a * (t : ℂ))‖ ≤ ‖u‖ * 1 :=
            mul_le_mul_of_nonneg_left he (norm_nonneg _)
          _ < 1 := by simpa using hu)
      refine ⟨rfl, fun h => by simp [h, chart], ?_, ?_⟩
      · have hv' : HasDerivAt (fun z : ℂ => u * Complex.exp (a * z))
            (a * v) (t : ℂ) := by
          have h := (Complex.hasDerivAt_exp (a * (t : ℂ))).comp (t : ℂ)
            ((hasDerivAt_id (t : ℂ)).const_mul a)
          simpa [v, Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
            h.const_mul u
        have h := (mo327721_chart_deriv v hv).comp (t : ℂ) hv'
        change HasDerivAt (fun z : ℂ => chart (u * Complex.exp (a * z)))
          (c * (chart v ^ 2 + 1)) (t : ℂ)
        rw [mo327721_chart_sq v hv]
        have hval : 2 * Complex.I / (1 - v)^2 * (a * v) =
            c * (-4 * v / (1 - v)^2) := by
          calc
            _ = (4 * Complex.I ^ 2) * (c * v / (1 - v)^2) := by rw [ha]; ring
            _ = _ := by rw [Complex.I_sq]; ring
        rw [hval] at h
        exact h
      · have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ)
          ((hasDerivAt_id (t : ℂ)).const_mul c)
        change HasDerivAt (fun z : ℂ => Complex.exp (c * z))
          (c * Complex.exp (c * (t : ℂ))) (t : ℂ)
        simpa only [Function.comp_def, mul_one, mul_comm (Complex.exp (c * (t : ℂ))) c]
          using h
