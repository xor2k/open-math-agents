import OMAStatements.S_mo_375209
open OMA.S_mo_375209
open Polynomial

lemma mo375209_nonunit_mem {K : Type*} [Field K] (V : ValuationSubring K)
    {x : K} (hx : x ∈ V.nonunits) : x ∈ V :=
  (V.valuation_le_one_iff x).mp (V.mem_nonunits_iff.mp hx).le

lemma mo375209_mul_nonunit {K : Type*} [Field K] (W : ValuationSubring K)
    {x y : K} (hx : x ∈ W.nonunits) (hy : y ∈ W) : x * y ∈ W.nonunits := by
  rw [W.mem_nonunits_iff, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (W.mem_nonunits_iff.mp hx)
    ((W.valuation_le_one_iff y).mpr hy)

lemma mo375209_nonunits_mono {K : Type*} [Field K] {V W : ValuationSubring K}
    (hVW : V ≤ W) {x : K} (hx : x ∈ W.nonunits) : x ∈ V.nonunits := by
  rw [V.mem_nonunits_iff]
  by_contra! h
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
  have hi : x⁻¹ ∈ V := (V.valuation_le_one_iff _).mp (by
    rw [Valuation.map_inv]
    exact (inv_le_one₀ (zero_lt_one.trans_le h)).2 h)
  have hc := mo375209_mul_nonunit W hx (hVW hi)
  rw [mul_inv_cancel₀ hx0, W.mem_nonunits_iff, map_one] at hc
  exact (lt_irrefl _) hc

lemma mo375209_coeff_scale {K : Type*} [Field K] (t : K) (P : K[X]) (i : ℕ) :
    (P.comp (C t * X)).coeff i = P.coeff i * t ^ i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [add_comp, coeff_add, hP, hQ, add_mul]
  | monomial n a =>
    simp only [monomial_comp, mul_pow, ← C_pow, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : i = n
    · subst i
      simp
    · simp [h, Ne.symm h]

lemma mo375209_translate {K : Type*} [Field K] (W : ValuationSubring K)
    (P : K[X]) (hP : ∀ i, P.coeff i ∈ W) (a : K) (ha : a ∈ W) (i : ℕ) :
    (P.comp (X + C a)).coeff i ∈ W := by
  have hnat (n : ℕ) : (n : K) ∈ W := by
    induction n with
    | zero => simp [W.zero_mem]
    | succ n ih => simpa only [Nat.cast_succ] using W.add_mem _ _ ih W.one_mem
  rw [← taylor_apply, taylor_coeff, eval_eq_sum, Polynomial.sum_def]
  apply W.toSubring.sum_mem
  intro j hj
  rw [hasseDeriv_coeff]
  exact W.mul_mem _ _ (W.mul_mem _ _ (hnat _) (hP _)) (W.toSubring.pow_mem ha _)

lemma mo375209_rescale {K : Type*} [Field K] (V W : ValuationSubring K)
    (hVW : V ≤ W) (hV : HasLift V) (u : K) (hu : u ∈ V.nonunits)
    (hWu : W.valuation u = 1) (R : K[X]) (hR : ∀ i, R.coeff i ∈ W) (a : K)
    (ha : R.eval a ≠ 0) (hd : R.derivative.eval a ≠ 0)
    (hdi : (R.derivative.eval a)⁻¹ ∈ W)
    (he : R.eval a * (R.derivative.eval a)⁻¹ ∈ W.nonunits)
    (hc0 : a = 0 ∨ R.coeff 0 = 0)
    (hc1 : R.coeff 1 = R.derivative.eval a ∨ R.coeff 1 = 0) :
    ∃ b : K, a - b ∈ W.nonunits ∧ R.eval b = 0 := by
  let d := R.derivative.eval a
  change d ≠ 0 at hd
  change d⁻¹ ∈ W at hdi
  change R.eval a * d⁻¹ ∈ W.nonunits at he
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hWu
  let t := (R.eval a * d⁻¹) / u
  have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero ha (inv_ne_zero hd)) hu0
  have ht : t ∈ W.nonunits := by
    rw [W.mem_nonunits_iff] at he ⊢
    simpa [t, Valuation.map_div, hWu] using he
  let k := (t * d)⁻¹
  have hk0 : k ≠ 0 := inv_ne_zero (mul_ne_zero ht0 hd)
  have hk : k * t = d⁻¹ := by
    simp [k, mul_inv_rev, ht0]
  have hnorm : k * R.eval a = u := by
    dsimp [k, t]
    field_simp
  let Q := C k * R.comp (C t * X)
  have hQc : ∀ i, Q.coeff i ∈ V := by
    intro i
    change (C k * R.comp (C t * X)).coeff i ∈ V
    rw [coeff_C_mul, mo375209_coeff_scale]
    cases i with
    | zero =>
      rw [pow_zero, mul_one]
      rcases hc0 with rfl | hz
      · rw [coeff_zero_eq_eval_zero, hnorm]
        exact mo375209_nonunit_mem V hu
      · simp [hz]
    | succ i =>
      have hscale : k * (R.coeff (i+1) * t ^ (i+1)) =
          d⁻¹ * R.coeff (i+1) * t ^ i := by
        rw [← hk, pow_succ]
        ring
      rw [hscale]
      cases i with
      | zero =>
        rw [pow_zero, mul_one]
        change R.coeff 1 = d ∨ R.coeff 1 = 0 at hc1
        rcases hc1 with h | h <;> simp [h, hd]
      | succ i =>
        rw [pow_succ]
        rw [← mul_assoc, mul_comm _ t]
        exact mo375209_nonunit_mem V (mo375209_nonunits_mono hVW
          (mo375209_mul_nonunit W ht
            (W.mul_mem _ _ (W.mul_mem _ _ hdi (hR _))
              (W.toSubring.pow_mem (mo375209_nonunit_mem W ht) i))))
  have htarg : t * (a / t) = a := by
    field_simp
  have hQe (x : K) : Q.eval x = k * R.eval (t * x) := by
    simp [Q, eval_comp]
  have hQd : Q.derivative.eval (a / t) = 1 := by
    simp only [Q, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
      derivative_X, mul_one, eval_mul, eval_C, eval_comp, eval_X, htarg]
    rw [← mul_assoc, hk]
    exact inv_mul_cancel₀ hd
  have hQa : Q.eval (a / t) ∈ V.nonunits := by
    rwa [hQe, htarg, hnorm]
  obtain ⟨c, hc, hcz⟩ := hV Q hQc (a / t) hQa (by simp [hQd])
  refine ⟨t * c, ?_, ?_⟩
  · have hdist : a - t * c = t * (a / t - c) := by rw [mul_sub, htarg]
    rw [hdist]
    exact mo375209_mul_nonunit W ht (hVW (mo375209_nonunit_mem V hc))
  · rw [hQe] at hcz
    exact (mul_eq_zero.mp hcz).resolve_left hk0

theorem OMA.solution : type_of% @OMA.S_mo_375209.main := by
  classical
  intro K _ V W hVW hV
  by_cases hWV : W ≤ V
  · rwa [← le_antisymm hVW hWV]
  have hex : ∃ z : K, z ∈ W ∧ z ∉ V := by
    by_contra! h
    exact hWV (fun {x} hx => h x hx)
  obtain ⟨z, hzW, hzV⟩ := hex
  have hvz : 1 < V.valuation z := lt_of_not_ge (fun h => hzV ((V.valuation_le_one_iff _).mp h))
  have hu : z⁻¹ ∈ V.nonunits := by
    rw [V.mem_nonunits_iff, Valuation.map_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans hvz)).2 hvz
  have hWz : W.valuation z = 1 := by
    have hle := (W.valuation_le_one_iff _).mpr hzW
    have hi := (W.valuation_le_one_iff _).mpr
      (hVW ((V.valuation_le_one_iff _).mp (V.mem_nonunits_iff.mp hu).le))
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hvz
    refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
    have hprod := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt hi
    rw [← map_mul, mul_inv_cancel₀ hz0, map_one] at hprod
    exact (lt_irrefl _) hprod
  have hWu : W.valuation z⁻¹ = 1 := by rw [Valuation.map_inv, hWz, inv_one]
  intro P hP a hPa hd
  by_cases hroot : P.eval a = 0
  · exact ⟨a, by simp [W.mem_nonunits_iff], hroot⟩
  have hd0 : P.derivative.eval a ≠ 0 := by
    intro e
    simp [e] at hd
  have hdi : (P.derivative.eval a)⁻¹ ∈ W :=
    (W.valuation_le_one_iff _).mp (by rw [Valuation.map_inv, hd, inv_one])
  by_cases ha : a ∈ W
  · let R := P.comp (X + C a)
    have hR : ∀ i, R.coeff i ∈ W := mo375209_translate W P hP a ha
    have hRe (x : K) : R.eval x = P.eval (x + a) := by simp [R, eval_comp]
    have hR0 : R.eval 0 = P.eval a := by simp [hRe]
    have hRd : R.derivative.eval 0 = P.derivative.eval a := by
      simp [R, derivative_comp, eval_comp]
    have hR1 : R.coeff 1 = R.derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    obtain ⟨b, hb, hbz⟩ := mo375209_rescale V W hVW hV z⁻¹ hu hWu R hR 0
      (by rwa [hR0]) (by rwa [hRd]) (by rwa [hRd])
      (by rw [hR0, hRd]; exact mo375209_mul_nonunit W hPa hdi)
      (Or.inl rfl) (Or.inl hR1)
    exact ⟨b + a, by simpa [sub_add_eq_sub_sub] using hb, by simpa only [hRe] using hbz⟩
  · have ha0 : a ≠ 0 := fun h => ha (h ▸ W.zero_mem)
    have hai : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left ha
    let E := P.derivative.eval a + (2 * a⁻¹) * P.eval a
    have hE : W.valuation E = 1 := by
      have hh := mo375209_mul_nonunit W hPa (W.mul_mem _ _ (by simpa only [one_add_one_eq_two] using W.add_mem 1 1 W.one_mem W.one_mem) hai)
      have hh' : W.valuation ((2 * a⁻¹) * P.eval a) < W.valuation (P.derivative.eval a) := by
        rw [hd, mul_comm]
        exact W.mem_nonunits_iff.mp hh
      dsimp only [E]
      rw [W.valuation.map_add_eq_of_lt_left hh', hd]
    have hE0 : E ≠ 0 := by
      intro h
      simp [h] at hE
    have hEi : E⁻¹ ∈ W :=
      (W.valuation_le_one_iff _).mp (by rw [Valuation.map_inv, hE, inv_one])
    let R := X ^ 2 * P
    have hR : ∀ i, R.coeff i ∈ W := by
      intro i
      change (X ^ 2 * P).coeff i ∈ W
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hP _
      · exact W.zero_mem
    have hRe (x : K) : R.eval x = x^2 * P.eval x := by simp [R]
    have hRd : R.derivative.eval a = a^2 * E := by
      simp [R, derivative_mul, derivative_pow, E]
      field_simp
      ring
    have hRi : (R.derivative.eval a)⁻¹ ∈ W := by
      rw [hRd, mul_inv_rev, ← inv_pow]
      exact W.mul_mem _ _ hEi (W.toSubring.pow_mem hai 2)
    have hRatio : R.eval a * (R.derivative.eval a)⁻¹ = P.eval a * E⁻¹ := by
      rw [hRe, hRd]
      field_simp
    have hR0 : R.coeff 0 = 0 := by simp [R]
    have hR1 : R.coeff 1 = 0 := by simp [R, coeff_X_pow_mul']
    obtain ⟨b, hb, hbz⟩ := mo375209_rescale V W hVW hV z⁻¹ hu hWu R hR a
      (by rw [hRe]; exact mul_ne_zero (pow_ne_zero _ ha0) hroot)
      (by rw [hRd]; exact mul_ne_zero (pow_ne_zero _ ha0) hE0)
      hRi (by rw [hRatio]; exact mo375209_mul_nonunit W hPa hEi)
      (Or.inr hR0) (Or.inr hR1)
    refine ⟨b, hb, ?_⟩
    rw [hRe] at hbz
    refine (mul_eq_zero.mp hbz).resolve_left (pow_ne_zero _ ?_)
    rintro rfl
    apply ha
    rw [sub_zero] at hb
    exact mo375209_nonunit_mem W hb
