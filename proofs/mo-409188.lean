import OMAStatements.S_mo_409188

open OMA.S_mo_409188

namespace KoranyiVoronoi

private theorem hmul_assoc (a b c : H) :
    hmul (hmul a b) c = hmul a (hmul b c) := by
  ext <;> simp [hmul] <;> ring

private theorem mul_zero_left (a : H) : hmul 0 a = a := by
  ext <;> simp [hmul]

private theorem mul_zero_right (a : H) : hmul a 0 = a := by
  ext <;> simp [hmul]

private theorem inv_mul (a : H) : hmul (hinv a) a = 0 := by
  ext <;> simp [hmul, hinv]
  ring

private theorem mul_inv (a : H) : hmul a (hinv a) = 0 := by
  ext <;> simp [hmul, hinv]
  ring

private theorem inv_product (a b : H) :
    hinv (hmul a b) = hmul (hinv b) (hinv a) := by
  ext <;> simp [hmul, hinv]
  ring

private theorem translate_difference (a b c : H) :
    hmul (hinv (hmul a b)) (hmul a c) = hmul (hinv b) c := by
  rw [inv_product, hmul_assoc, ← hmul_assoc (hinv a), inv_mul,
    mul_zero_left]

private theorem rho_nonneg (a : H) : 0 ≤ rho a := by
  unfold rho
  positivity

private theorem rho_eq_zero (a : H) : rho a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hz : a.2.2 ^ 2 = 0 := by
      unfold rho at h
      nlinarith [sq_nonneg (a.1 ^ 2 + a.2.1 ^ 2), sq_nonneg a.2.2]
    have hxy : (a.1 ^ 2 + a.2.1 ^ 2) ^ 2 = 0 := by
      unfold rho at h
      linarith
    have hsum : a.1 ^ 2 + a.2.1 ^ 2 = 0 := sq_eq_zero_iff.mp hxy
    have hx : a.1 ^ 2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1]
    have hy : a.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1]
    exact Prod.ext (sq_eq_zero_iff.mp hx) (Prod.ext (sq_eq_zero_iff.mp hy) (sq_eq_zero_iff.mp hz))
  · rintro rfl
    norm_num [rho]

private theorem dist_zero (a b : H) : Kdist a b = 0 ↔ a = b := by
  unfold Kdist
  rw [Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (rho_nonneg _), rho_eq_zero]
  constructor
  · intro h
    calc
      a = hmul a (hmul (hinv a) b) := by rw [h, mul_zero_right]
      _ = b := by rw [← hmul_assoc, mul_inv, mul_zero_left]
  · rintro rfl
    exact inv_mul a

private theorem dist_symm (a b : H) : Kdist a b = Kdist b a := by
  have h : hmul (hinv a) b = hinv (hmul (hinv b) a) := by
    ext <;> simp [hmul, hinv]
    ring
  have hinv_rho (g : H) : rho (hinv g) = rho g := by simp [rho, hinv]
  simp only [Kdist, h, hinv_rho]

private noncomputable def gauge (a : H) : ℝ := Real.sqrt (Real.sqrt (rho a))

private def horizontal (a : H) : ℂ := ⟨a.1, a.2.1⟩

private noncomputable def gaugeComplex (a : H) : ℂ :=
  ⟨a.1 ^ 2 + a.2.1 ^ 2, 4 * a.2.2⟩

private theorem gauge_nonneg (a : H) : 0 ≤ gauge a := Real.sqrt_nonneg _

private theorem gauge_sq (a : H) : gauge a ^ 2 = ‖gaugeComplex a‖ := by
  rw [gauge, Real.sq_sqrt (Real.sqrt_nonneg _), Complex.norm_def]
  congr 1
  simp only [rho, Complex.normSq_apply, gaugeComplex]
  ring

private theorem horizontal_le_gauge (a : H) : ‖horizontal a‖ ≤ gauge a := by
  have h := le_trans (le_abs_self (gaugeComplex a).re)
    (Complex.abs_re_le_norm (gaugeComplex a))
  have hs : ‖horizontal a‖ ^ 2 = (gaugeComplex a).re := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, horizontal, gaugeComplex]
    ring
  rw [← gauge_sq, ← hs] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero (gauge_nonneg a) h

/-- The complex cross term records both the horizontal inner product and the central increment. -/
private theorem gaugeComplex_mul (a b : H) :
    gaugeComplex (hmul a b) =
      gaugeComplex a + gaugeComplex b + 2 * ((starRingEnd ℂ) (horizontal a) * horizontal b) := by
  apply Complex.ext
  · simp [gaugeComplex, horizontal, hmul, Complex.mul_re]
    ring
  · simp [gaugeComplex, horizontal, hmul, Complex.mul_im]
    ring

private theorem gauge_triangle (a b : H) : gauge (hmul a b) ≤ gauge a + gauge b := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (gauge_nonneg a) (gauge_nonneg b))
  rw [gauge_sq, gaugeComplex_mul]
  calc
    _ ≤ ‖gaugeComplex a + gaugeComplex b‖ +
        ‖(2 : ℂ) * ((starRingEnd ℂ) (horizontal a) * horizontal b)‖ := norm_add_le _ _
    _ ≤ ‖gaugeComplex a‖ + ‖gaugeComplex b‖ +
        2 * (‖horizontal a‖ * ‖horizontal b‖) := by
      simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat]
      gcongr
      exact norm_add_le _ _
    _ ≤ gauge a ^ 2 + gauge b ^ 2 + 2 * (gauge a * gauge b) := by
      rw [← gauge_sq, ← gauge_sq]
      gcongr <;> first | apply horizontal_le_gauge | apply gauge_nonneg
    _ = (gauge a + gauge b) ^ 2 := by ring

private theorem dist_triangle (a b c : H) : Kdist a c ≤ Kdist a b + Kdist b c := by
  have h : hmul (hmul (hinv a) b) (hmul (hinv b) c) = hmul (hinv a) c := by
    rw [hmul_assoc, ← hmul_assoc b, mul_inv, mul_zero_left]
  have ht := gauge_triangle (hmul (hinv a) b) (hmul (hinv b) c)
  rw [h] at ht
  exact ht

private theorem dilation_mul (t : ℝ) (a b : H) :
    dil t (hmul a b) = hmul (dil t a) (dil t b) := by
  ext <;> simp [dil, hmul] <;> ring

private theorem dilation_comp (s t : ℝ) (a : H) :
    dil (s * t) a = dil s (dil t a) := by
  ext <;> simp [dil] <;> ring

private theorem dilation_zero (t : ℝ) : dil t 0 = 0 := by
  ext <;> simp [dil]

private theorem dilation_scale (t : ℝ) (ht : 0 < t) (a b : H) :
    Kdist (dil t a) (dil t b) = t * Kdist a b := by
  have hinv_dil : hinv (dil t a) = dil t (hinv a) := by
    ext <;> simp [hinv, dil]
  have hrho (g : H) : rho (dil t g) = t ^ 4 * rho g := by
    simp [rho, dil]
    ring
  unfold Kdist
  rw [hinv_dil, ← dilation_mul, hrho, Real.sqrt_mul (by positivity : 0 ≤ t ^ 4),
    show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t),
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

private theorem model : ModelChecks where
  assoc := hmul_assoc
  unit a := ⟨mul_zero_left a, mul_zero_right a⟩
  inverse a := ⟨inv_mul a, mul_inv a⟩
  mul_smooth := by unfold hmul; fun_prop
  inv_smooth := by unfold hinv; fun_prop
  commutator_central a b c := by
    dsimp
    ext <;> simp [hmul, hinv]
    ring
  metric_nonneg _ _ := Real.sqrt_nonneg _
  metric_zero := dist_zero
  metric_symm := dist_symm
  metric_triangle := dist_triangle
  metric_left a b c := by simp only [Kdist, translate_difference a b c]
  metric_continuous := by unfold Kdist rho hmul hinv; fun_prop
  dil_smooth := by unfold dil; fun_prop
  dil_mul := dilation_mul
  dil_one a := by ext <;> simp [dil]
  dil_comp := dilation_comp
  homothety := dilation_scale

private theorem dist_lt_of_rho_lt {a b c d : H}
    (h : rho (hmul (hinv a) b) < rho (hmul (hinv c) d)) : Kdist a b < Kdist c d :=
  Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (rho_nonneg _) h)

/-- The base sites are zero and ((1,0,-1)), and the test point is ((0,2,-2)). -/
private theorem witnesses (M : ℝ) (hM : 0 < M) :
    ∃ (a g : H), M < Kdist 0 a ∧ Kdist 0 g < Kdist a g ∧
      Kdist a (dil (1 / 2) g) < Kdist 0 (dil (1 / 2) g) := by
  let a : H := (1, 0, -1)
  let g : H := (0, 2, -2)
  have ha : 1 < Kdist 0 a := by
    calc
      1 = Real.sqrt (Real.sqrt 1) := by norm_num
      _ < Kdist 0 a := by
        apply Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
        apply Real.sqrt_lt_sqrt (by norm_num)
        norm_num [a, rho, hmul, hinv]
  have hg : Kdist 0 g < Kdist a g := by
    apply dist_lt_of_rho_lt
    norm_num [a, g, rho, hmul, hinv]
  have hh : Kdist a (dil (1 / 2) g) < Kdist 0 (dil (1 / 2) g) := by
    apply dist_lt_of_rho_lt
    norm_num [a, g, rho, hmul, hinv, dil]
  let s := M + 1
  have hs : 0 < s := by dsimp [s]; linarith
  have scale (p q : H) := dilation_scale s hs p q
  have scale_zero (q : H) : Kdist 0 (dil s q) = s * Kdist 0 q := by
    simpa only [dilation_zero] using scale 0 q
  have half_comm : dil (1 / 2) (dil s g) = dil s (dil (1 / 2) g) := by
    rw [← dilation_comp, ← dilation_comp, mul_comm]
  refine ⟨dil s a, dil s g, ?_, ?_, ?_⟩
  · rw [scale_zero]
    have h := mul_lt_mul_of_pos_left ha hs
    dsimp [s] at *
    linarith
  · rw [scale_zero, scale]
    exact mul_lt_mul_of_pos_left hg hs
  · rw [half_comm, scale, scale_zero]
    exact mul_lt_mul_of_pos_left hh hs

end KoranyiVoronoi

theorem OMA.solution : type_of% @OMA.S_mo_409188.main :=
  ⟨KoranyiVoronoi.model, KoranyiVoronoi.witnesses⟩
