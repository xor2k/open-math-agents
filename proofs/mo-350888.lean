import OMAStatements.S_mo_350888

open OMA.S_mo_350888
open Filter Finset Polynomial
open scoped Topology ENNReal

namespace Mo350888

def a (b : ℝ) (n : ℕ) : ℂ := 1 + Complex.I * (b ^ n : ℝ)

lemma sq_norm_a (n : ℕ) : ‖a (1 / 2) n‖ ^ 2 = 1 + (1 / 4 : ℝ) ^ n := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (a (1 / 2) n).re = 1 := by
    simp only [a, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have him : (a (1 / 2) n).im = (1 / 2 : ℝ) ^ n := by
    simp only [a, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  rw [hre, him]
  have h : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  linarith

lemma norm_a (n : ℕ) : ‖a (1 / 2) n‖ = Real.sqrt (1 + (1 / 4 : ℝ) ^ n) := by
  rw [← sq_norm_a, Real.sqrt_sq (norm_nonneg _)]

lemma a_radius : (FormalMultilinearSeries.ofScalars ℂ (a (1 / 2))).radius = 1 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨r, hr, hrad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    obtain ⟨C, -, hC⟩ :=
      (FormalMultilinearSeries.ofScalars ℂ (a (1 / 2))).norm_mul_pow_le_of_lt_radius hrad
    have hr' : (1 : ℝ) < r := by exact_mod_cast hr
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hr'
    have hlow : 1 ≤ ‖a (1 / 2) n‖ := by
      have hh := sq_norm_a n
      have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
      nlinarith [norm_nonneg (a (1 / 2) n)]
    have hCn := hC n
    rw [FormalMultilinearSeries.ofScalars_norm] at hCn
    have hm := mul_le_mul_of_nonneg_right hlow (pow_nonneg r.coe_nonneg n)
    linarith
  · change ((1 : NNReal) : ℝ≥0∞) ≤ _
    apply (FormalMultilinearSeries.ofScalars ℂ (a (1 / 2))).le_radius_of_bound 2
    intro n
    simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    have hp : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [sq_norm_a n, norm_nonneg (a (1 / 2) n)]

def geom (z : ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n => z ^ n)

lemma geom_mul (z : ℂ) :
    ((1 - C z * X : Polynomial ℂ) : PowerSeries ℂ) * geom z = 1 := by
  have hc : ((1 - C z * X : Polynomial ℂ) : PowerSeries ℂ) =
      1 - PowerSeries.C z * PowerSeries.X := by simp
  rw [hc, sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero =>
    simp [geom]
  | succ n =>
    simp [geom, PowerSeries.coeff_succ_X_mul, pow_succ, mul_comm]

lemma a_rational : IsRationalPowerSeries (a (1 / 2)) := by
  let A : Polynomial ℂ := 1 - X
  let B : Polynomial ℂ := 1 - C (1 / 2) * X
  refine ⟨B + C Complex.I * A, A * B, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
    simp [A, B, Polynomial.coeff_mul] at hz
  · have hs : PowerSeries.mk (a (1 / 2)) = geom 1 + PowerSeries.C Complex.I * geom (1 / 2) := by
      ext n
      simp [geom, a, PowerSeries.coeff_C_mul]
    have hA : (A : PowerSeries ℂ) * geom 1 = 1 := by simpa [A] using geom_mul 1
    have hB : (B : PowerSeries ℂ) * geom (1 / 2) = 1 := geom_mul _
    rw [hs]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_C]
    calc
      _ = (B : PowerSeries ℂ) * ((A : PowerSeries ℂ) * geom 1) +
          PowerSeries.C Complex.I * (A : PowerSeries ℂ) *
            ((B : PowerSeries ℂ) * geom (1 / 2)) := by ring
      _ = _ := by rw [hA, hB, mul_one, mul_one]

def smallZeros (f : ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∃ x ∈ Set.Ioo 0 δ, f x = 0

lemma shift_deriv (c r x : ℝ) (hx : 0 < 1 + c * x) :
    HasDerivAt (fun y : ℝ => (1 + c * y) ^ r)
      (r * (1 + c * x) ^ (r - 1) * c) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + c * y) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_add 1
  exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).comp x h

lemma eliminate (s : Finset ℕ) (j : ℕ) (c w : ℕ → ℝ) (r : ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : smallZeros (fun x => ∑ i ∈ insert j s, w i * (1 + c i * x) ^ r))
    (hj : j ∉ s) :
    smallZeros (fun x => ∑ i ∈ s, (w i * r * (c i - c j)) * (1 + c i * x) ^ (r - 1)) := by
  let F : ℝ → ℝ := fun x => ∑ i ∈ insert j s, w i * (1 + c i * x) ^ r
  let D : ℝ → ℝ := fun x => ∑ i ∈ insert j s, w i * (r * (1 + c i * x) ^ (r - 1) * c i)
  let G : ℝ → ℝ := fun x => F x / (1 + c j * x) ^ r
  have hp (x : ℝ) (hx : 0 ≤ x) (i : ℕ) : 0 < 1 + c i * x := by
    linarith [mul_nonneg (hc i) hx]
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt G
      ((D x * (1 + c j * x) ^ r - F x * (r * (1 + c j * x) ^ (r - 1) * c j)) /
        ((1 + c j * x) ^ r) ^ 2) x := by
    have hf : HasDerivAt F (D x) x :=
      HasDerivAt.fun_sum fun i _ => (shift_deriv _ _ _ (hp x hx i)).const_mul _
    exact hf.div (shift_deriv _ _ _ (hp x hx j)) (Real.rpow_pos_of_pos (hp x hx j) _).ne'
  intro δ hδ
  obtain ⟨b, hb, hbz⟩ := h δ hδ
  obtain ⟨a, ha, haz⟩ := h b hb.1
  have h₀ : G a = G b := by
    change F a / _ = F b / _
    change F a = 0 at haz
    change F b = 0 at hbz
    rw [haz, hbz, zero_div, zero_div]
  obtain ⟨x, hx, hxz⟩ := exists_hasDerivAt_eq_zero ha.2
    (fun y hy => (hd y (ha.1.le.trans hy.1)).continuousAt.continuousWithinAt)
    h₀ (fun y hy => hd y (ha.1.le.trans hy.1.le))
  have hx₀ : 0 < x := ha.1.trans hx.1
  have he (i : ℕ) : (1 + c i * x) ^ r = (1 + c i * x) ^ (r - 1) * (1 + c i * x) := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add (hp x hx₀.le i), Real.rpow_one]
  have hn := (div_eq_zero_iff.mp hxz).resolve_right
    (pow_ne_zero _ (Real.rpow_pos_of_pos (hp x hx₀.le j) _).ne')
  rw [he j] at hn
  have hfac : (D x * (1 + c j * x) - F x * (r * c j)) * (1 + c j * x) ^ (r - 1) = 0 := by
    linear_combination hn
  have hvan := (mul_eq_zero.mp hfac).resolve_right (Real.rpow_pos_of_pos (hp x hx₀.le j) _).ne'
  have hid :
      D x * (1 + c j * x) - F x * (r * c j) =
        ∑ i ∈ insert j s, (w i * r * (c i - c j)) * (1 + c i * x) ^ (r - 1) := by
    dsimp [D, F]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i]
    ring
  rw [hid, Finset.sum_insert hj] at hvan
  simp only [sub_self, mul_zero, zero_mul, zero_add] at hvan
  exact ⟨x, ⟨hx₀, hx.2.trans hb.2⟩, hvan⟩

lemma independent (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hinj : Function.Injective c) (k : ℕ) (w : ℕ → ℝ)
    (h : smallZeros (fun x => ∑ i ∈ s, w i * (1 + c i * x) ^ ((1 / 2 : ℝ) - k))) :
    ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.induction_on generalizing k w with
  | empty => simp
  | @insert j s hj ih =>
    let r : ℝ := 1 / 2 - k
    have hr : r ≠ 0 := by
      dsimp [r]
      cases k with
      | zero => norm_num
      | succ k =>
        push_cast
        have hk : 0 ≤ (k : ℝ) := by positivity
        linarith
    have hh := eliminate s j c w r hc h hj
    have hrr : r - 1 = (1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      dsimp [r]
      push_cast
      ring
    rw [hrr] at hh
    have hw (i : ℕ) (hi : i ∈ s) : w i = 0 := by
      have hz := ih (k + 1) (fun i => w i * r * (c i - c j)) hh i hi
      have hn : c i - c j ≠ 0 := sub_ne_zero.mpr (fun e => hj (hinj e ▸ hi))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)).resolve_right hr
    obtain ⟨x, hx, hz⟩ := h 1 zero_lt_one
    dsimp only at hz
    rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi => by rw [hw i hi, zero_mul]), add_zero] at hz
    have hp : 0 < 1 + c j * x := by linarith [mul_nonneg (hc j) hx.1.le]
    have hjz := (mul_eq_zero.mp hz).resolve_right (Real.rpow_pos_of_pos hp _).ne'
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hjz
    · exact hw _ hi

lemma norm_not_rational : ¬ IsRationalPowerSeries (fun n => (‖a (1 / 2) n‖ : ℂ)) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  let s := Finset.range (Q.natDegree + 1)
  let N := max P.natDegree Q.natDegree + 1
  have hsum (n : ℕ) (hn : N ≤ n) :
      ∑ i ∈ s, Q.coeff i * (‖a (1 / 2) (n - i)‖ : ℂ) = 0 := by
    have hh := congrArg (PowerSeries.coeff n) hPQ
    simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk] at hh
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * (‖a (1 / 2) j‖ : ℂ))] at hh
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < n by
      exact lt_of_le_of_lt (le_max_left _ _) hn)] at hh
    rw [← hh]
    apply Finset.sum_subset
    · intro i hi
      have hd : Q.natDegree < n := lt_of_le_of_lt (le_max_right _ _) hn
      dsimp [s] at hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i hi his
      have hd : Q.natDegree < i := by
        dsimp [s] at his
        simp only [Finset.mem_range] at his
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_mul]
  have hw (L : ℂ →L[ℝ] ℝ) :
      ∀ i ∈ s, L (Q.coeff i) = 0 := by
    apply independent s (fun i => (4 : ℝ) ^ i) (fun i => by positivity)
      (show Function.Injective (fun i : ℕ => (4 : ℝ) ^ i) from
        (show StrictMono (fun i : ℕ => (4 : ℝ) ^ i) from
          fun i j hij => pow_lt_pow_right₀ (by norm_num) hij).injective)
      0 (fun i => L (Q.coeff i))
    intro δ hδ
    have ht : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hnδ, hn⟩ := ((Metric.tendsto_nhds.mp ht δ hδ).and (eventually_ge_atTop N)).exists
    have htpos : 0 < (1 / 4 : ℝ) ^ n := by positivity
    refine ⟨(1 / 4 : ℝ) ^ n, ⟨htpos, ?_⟩, ?_⟩
    · simpa only [Real.dist_eq, sub_zero, abs_of_pos htpos] using hnδ
    · have hL := congrArg L (hsum n hn)
      rw [map_sum, map_zero] at hL
      rw [← hL]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := by
        have hd : Q.natDegree < n := lt_of_le_of_lt (le_max_right _ _) hn
        dsimp [s] at hi
        simp only [Finset.mem_range] at hi
        omega
      have hp : (4 : ℝ) ^ i * (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ (n - i) := by
        conv_lhs => rw [← Nat.sub_add_cancel hin, pow_add]
        have hh : (4 : ℝ) ^ i * (1 / 4 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
        linear_combination (1 / 4 : ℝ) ^ (n - i) * hh
      rw [hp, Nat.cast_zero, sub_zero, ← Real.sqrt_eq_rpow, ← norm_a, mul_comm (Q.coeff i),
        ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  have hi : Q.natDegree ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hr := hw Complex.reCLM _ hi
  have hm := hw Complex.imCLM _ hi
  have hz : Q.coeff Q.natDegree = 0 := by
    apply Complex.ext
    · exact hr
    · exact hm
  apply hQ
  apply Polynomial.leadingCoeff_eq_zero.mp
  rwa [← Polynomial.coeff_natDegree]

end Mo350888

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350888.main) := by
  intro h
  exact Mo350888.norm_not_rational (h (Mo350888.a (1 / 2)) Mo350888.a_rational Mo350888.a_radius)
