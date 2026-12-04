import OMAStatements.S_mo_204283

open OMA.S_mo_204283

namespace Mo204283

abbrev Seq (E : Type) [PseudoMetricSpace E] := BoundedContinuousFunction ℕ E

abbrev Space := Seq (Seq ℂ)

def bounded {E : Type} [SeminormedAddCommGroup E] (f : ℕ → E) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C) : Seq E :=
  BoundedContinuousFunction.ofNormedAddCommGroup f continuous_of_discreteTopology C h

@[simp] lemma bounded_apply {E : Type} [SeminormedAddCommGroup E] (f : ℕ → E)
    (C : ℝ) (h : ∀ n, ‖f n‖ ≤ C) (n : ℕ) : bounded f C h n = f n := rfl

noncomputable def weight (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹

lemma norm_weight (n : ℕ) : ‖weight n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [weight, norm_inv]
  have h : (n : ℂ) + 1 = ((n : ℝ) + 1 : ℝ) := by norm_cast
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma weight_ne (n : ℕ) : weight n ≠ 0 := by
  intro h
  have hh := norm_weight n
  rw [h, norm_zero] at hh
  have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

noncomputable def diagonal (x : Seq ℂ) : Seq ℂ :=
  bounded (fun n => weight n * x n) ‖x‖ (by
    intro n
    rw [norm_mul, norm_weight]
    have w : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      _ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right w (norm_nonneg _)
      _ ≤ _ := by simpa using x.norm_coe_le_norm n)

@[simp] lemma diagonal_apply (x : Seq ℂ) (n : ℕ) :
    diagonal x n = weight n * x n := rfl

lemma diagonal_norm (x : Seq ℂ) : ‖diagonal x‖ ≤ ‖x‖ := by
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    (fun n => by
      rw [diagonal_apply, norm_mul, norm_weight]
      have w : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (mul_le_of_le_one_left (norm_nonneg _) w).trans (x.norm_coe_le_norm n))

noncomputable def step (x : Space) (n : ℕ) : Seq ℂ :=
  match n with
  | 0 => 0
  | 1 => diagonal (x 0)
  | j + 2 => x (j + 1)

lemma step_le (x : Space) (n : ℕ) : ‖step x n‖ ≤ ‖x‖ := by
  rcases n with _ | _ | n
  · exact (norm_zero (E := Seq ℂ)).trans_le (norm_nonneg _)
  · exact (diagonal_norm _).trans (x.norm_coe_le_norm 0)
  · exact x.norm_coe_le_norm (n + 1)

noncomputable def shift : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    { toFun := fun x => bounded (step x) ‖x‖ (step_le x)
      map_add' := by
        intro x y
        ext n k
        rcases n with _ | _ | n
        · change (0 : ℂ) = 0 + 0
          simp
        · change weight k * (x 0 k + y 0 k) = weight k * x 0 k + weight k * y 0 k
          exact mul_add _ _ _
        · rfl
      map_smul' := by
        intro c x
        ext n k
        rcases n with _ | _ | n
        · change (0 : ℂ) = c * 0
          simp
        · change weight k * (c * x 0 k) = c * (weight k * x 0 k)
          ring
        · rfl }
    1 (by
      intro x
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (step_le x))

@[simp] lemma shift_zero (x : Space) : shift x 0 = 0 := rfl

@[simp] lemma shift_one (x : Space) : shift x 1 = diagonal (x 0) := rfl

@[simp] lemma shift_tail (x : Space) (n : ℕ) : shift x (n + 2) = x (n + 1) := rfl

lemma shift_injective : Function.Injective shift := by
  intro x y h
  ext n k
  cases n with
  | zero =>
    have hh := congrArg (fun z : Space => z 1 k) h
    change weight k * x 0 k = weight k * y 0 k at hh
    exact mul_left_cancel₀ (weight_ne k) hh
  | succ n =>
    exact congrArg (fun z : Space => z (n + 2) k) h

def point {E : Type} [SeminormedAddCommGroup E] (n : ℕ) (u : E) : Seq E :=
  bounded (fun j => if j = n then u else 0) ‖u‖ (by
    intro j
    split_ifs <;> simp)

@[simp] lemma point_apply {E : Type} [SeminormedAddCommGroup E]
    (n j : ℕ) (u : E) : point n u j = if j = n then u else 0 := rfl

lemma norm_point {E : Type} [SeminormedAddCommGroup E]
    (n : ℕ) (u : E) : ‖point n u‖ = ‖u‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    intro j
    rw [point_apply]
    split_ifs <;> simp
  · simpa using (point n u).norm_coe_le_norm n

lemma shift_not_below : ¬ IsBoundedBelow shift := by
  intro h
  obtain ⟨K, hK⟩ := shift.antilipschitz_of_injective_of_isClosed_range h.1 h.2
  obtain ⟨n, hn⟩ := exists_nat_gt (K : ℝ)
  let x : Space := point 0 (point n (1 : ℂ))
  have hx : ‖x‖ = 1 := by simp [x, norm_point]
  have hs : ‖shift x‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro j
    rcases j with _ | _ | j
    · simp; positivity
    · rw [shift_one]
      apply (BoundedContinuousFunction.norm_le (by positivity)).2
      intro k
      by_cases hk : k = n
      · subst k
        simp [x, norm_weight]
      · simp [x, hk]; positivity
    · rw [shift_tail]
      simp [x]; positivity
  have hnorm := hK.le_mul_dist x 0
  rw [map_zero, dist_zero_right, dist_zero_right, hx] at hnorm
  have hh := hnorm.trans (mul_le_mul_of_nonneg_left hs K.coe_nonneg)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hh
  linarith

noncomputable def perturb (μ : ℂ) : Space →L[ℂ] Space :=
  shift - μ • ContinuousLinearMap.id ℂ Space

lemma perturb_below (μ : ℂ) (hμ : μ ≠ 0) (hsmall : ‖μ‖ < 1 / 2) :
    IsBoundedBelow (perturb μ) := by
  have hp : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  let K : NNReal := ⟨max ‖μ‖⁻¹ 2, le_trans (by norm_num) (le_max_right _ _)⟩
  have hi : ‖μ‖⁻¹ ≤ (K : ℝ) := le_max_left _ _
  have ht : 2 ≤ (K : ℝ) := le_max_right _ _
  have hb (x : Space) : ‖x‖ ≤ (K : ℝ) * ‖perturb μ x‖ := by
    let y := perturb μ x
    have hzero : y 0 = -(μ • x 0) := by
      change shift x 0 - μ • x 0 = _
      rw [shift_zero, zero_sub]
    have h0 : ‖x 0‖ ≤ (K : ℝ) * ‖y‖ := by
      have hh := y.norm_coe_le_norm 0
      rw [hzero, norm_neg, norm_smul] at hh
      calc
        ‖x 0‖ = ‖μ‖⁻¹ * (‖μ‖ * ‖x 0‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
        _ ≤ ‖μ‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hh (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    have htail (j : ℕ) : ‖x (j + 1)‖ ≤ ‖y‖ + ‖μ‖ * ‖x‖ := by
      have he : x (j + 1) = y (j + 2) + μ • x (j + 2) := by
        change x (j + 1) = (shift x (j + 2) - μ • x (j + 2)) + μ • x (j + 2)
        rw [shift_tail, sub_add_cancel]
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add (y.norm_coe_le_norm _) ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (norm_nonneg _)
    have hm : ‖x‖ ≤ max ((K : ℝ) * ‖y‖) (‖y‖ + ‖μ‖ * ‖x‖) := by
      apply (BoundedContinuousFunction.norm_le
        ((mul_nonneg K.coe_nonneg (norm_nonneg _)).trans (le_max_left _ _))).2
      intro j
      cases j with
      | zero => exact h0.trans (le_max_left _ _)
      | succ j => exact (htail j).trans (le_max_right _ _)
    rcases le_max_iff.mp hm with hm | hm
    · exact hm
    · have h₁ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg x)
      have h₂ := mul_le_mul_of_nonneg_right ht (norm_nonneg y)
      change ‖x‖ ≤ (K : ℝ) * ‖y‖
      linarith
  have ha : AntilipschitzWith K (perturb μ) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simpa only [dist_eq_norm, map_sub] using hb (x - y)
  exact ⟨ha.injective, ha.isClosed_range (perturb μ).uniformContinuous⟩

lemma shift_preserves_norm (x : Space) (h : x 0 = 0) : ‖shift x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (step_le x)
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    intro j
    cases j with
    | zero => rw [h, norm_zero]; exact norm_nonneg _
    | succ j =>
      rw [← shift_tail x j]
      exact (shift x).norm_coe_le_norm (j + 2)

lemma shift_pow_zero (x : Space) (n : ℕ) : ((shift ^ (n + 1)) x) 0 = 0 := by
  rw [pow_succ', mul_apply_eq_comp, shift_zero]

lemma shift_pow_norm (x : Space) (n : ℕ) : ‖(shift ^ (n + 1)) x‖ = ‖shift x‖ := by
  induction n with
  | zero => rw [Nat.zero_add, pow_one]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_preserves_norm _ (shift_pow_zero x n), ih]

lemma restrict_pow (M : Submodule ℂ Space) (hM : ∀ x ∈ M, shift x ∈ M)
    (x : M) (n : ℕ) :
    (((restrict shift M hM) ^ n) x : Space) = (shift ^ n) (x : Space) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change shift ((((restrict shift M hM) ^ n) x : M) : Space) = _
    rw [ih]

lemma quasi_submodule_bot (M : Submodule ℂ Space) (hM : ∀ x ∈ M, shift x ∈ M)
    (hq : IsQuasinilpotent (restrict shift M hM)) : M = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  let z : M := ⟨x, hx⟩
  let a := min (‖shift x‖ / ‖x‖) 1
  have ha : 0 < a := by
    have hh : shift x ≠ 0 := by
      intro h
      apply hn
      exact shift_injective (h.trans shift.map_zero.symm)
    exact lt_min (div_pos (norm_pos_iff.mpr hh) (norm_pos_iff.mpr hn)) zero_lt_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb (n : ℕ) : a ≤ ‖(restrict shift M hM) ^ (n + 1)‖ := by
    refine (min_le_left _ _).trans ((div_le_iff₀ (norm_pos_iff.mpr hn)).2 ?_)
    have he := ((restrict shift M hM) ^ (n + 1)).le_opNorm z
    change ‖((((restrict shift M hM) ^ (n + 1)) z : M) : Space)‖ ≤
      ‖(restrict shift M hM) ^ (n + 1)‖ * ‖x‖ at he
    rw [restrict_pow, shift_pow_norm] at he
    exact he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq a ha
  have hc := hN (N + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hc
  have hd : 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  have hf : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ N + 1 by omega)
  have hg := (Real.rpow_le_rpow_of_exponent_ge ha ha1 hf).trans
    (Real.rpow_le_rpow ha.le (hb N) hd)
  rw [Real.rpow_one] at hg
  exact (not_lt_of_ge hg) hc

lemma shift_no_decomp : ¬ HasDecomp shift := by
  rintro ⟨M, P, _, _, hcompl, hM, hP, hq, hb⟩
  have hm := quasi_submodule_bot M hM hq
  have he := hcompl.sup_eq_top
  rw [hm, bot_sup_eq] at he
  subst P
  let f : Space → (⊤ : Submodule ℂ Space) := fun x => ⟨x, Submodule.mem_top⟩
  have hf : Continuous f := continuous_id.subtype_mk _
  apply shift_not_below
  refine ⟨shift_injective, ?_⟩
  convert hb.2.preimage hf using 1
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨f y, Subtype.ext rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩

end Mo204283

open Mo204283

lemma shift_sub_zero :
    shift - (0 : ℂ) • ContinuousLinearMap.id ℂ Space = shift := by
  ext x n k
  change shift x n k - (0 : ℂ) * x n k = shift x n k
  rw [zero_mul, sub_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204283.main) := by
  intro h
  have h0 : (0 : ℂ) ∈ approxPointSpectrum shift := by
    change ¬ IsBoundedBelow (shift - (0 : ℂ) • ContinuousLinearMap.id ℂ Space)
    rw [shift_sub_zero]
    exact shift_not_below
  have hi : IsIsolatedIn (0 : ℂ) (approxPointSpectrum shift) := by
    refine ⟨h0, 1 / 2, by norm_num, ?_⟩
    intro μ hμ hsmall
    by_contra hne
    apply hμ
    exact perturb_below μ hne (by simpa using hsmall)
  have hd := (h Space shift 0 h0).mp hi
  rw [shift_sub_zero] at hd
  exact shift_no_decomp hd
