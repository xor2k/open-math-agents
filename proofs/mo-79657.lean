import OMAStatements.S_mo_79657

open MeasureTheory OMA.S_mo_79657

namespace P79657
variable {n : ℕ}

lemma W_pos (f : (Fin n → ℝ) → ℝ) (x) : 0 < W f x :=
  Real.sqrt_pos.2 (by positivity)

lemma W_sq (f : (Fin n → ℝ) → ℝ) (x) : W f x ^ 2 = 1 + ∑ j, D f j x ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma abs_le_W (f : (Fin n → ℝ) → ℝ) (x) (i : Fin n) : |D f i x| ≤ W f x := by
  apply Real.abs_le_sqrt
  have := Finset.single_le_sum (f := fun j => D f j x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  linarith

lemma one_le_W (f : (Fin n → ℝ) → ℝ) (x) : 1 ≤ W f x := by
  apply Real.le_sqrt_of_sq_le
  have : 0 ≤ ∑ j, D f j x ^ 2 := by positivity
  linarith

lemma W_diff (f : (Fin n → ℝ) → ℝ) (x y) :
    |W f x - W f y| ≤ ∑ j, |D f j x - D f j y| := by
  have hs : 0 < W f x + W f y := add_pos (W_pos f x) (W_pos f y)
  have h : (W f x - W f y) * (W f x + W f y)
      = ∑ j, (D f j x - D f j y) * (D f j x + D f j y) := by
    have : (W f x - W f y) * (W f x + W f y) = W f x ^ 2 - W f y ^ 2 := by ring
    rw [this, W_sq, W_sq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : |W f x - W f y| * (W f x + W f y)
      ≤ (∑ j, |D f j x - D f j y|) * (W f x + W f y) := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, h, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add (abs_le_W f x j) (abs_le_W f y j))
  exact le_of_mul_le_mul_right h2 hs

lemma nu_lip (f : (Fin n → ℝ) → ℝ) (L : NNReal) (hL : ∀ i, LipschitzWith L (D f i))
    (i : Fin n) : LipschitzWith ((n + 1) * L) (nu f i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd : ∀ j, |D f j x - D f j y| ≤ L * dist x y := fun j => by
    simpa [Real.dist_eq] using (hL j).dist_le_mul x y
  have hx := W_pos f x
  have hy := W_pos f y
  have e : nu f i x - nu f i y = (D f i x - D f i y) / W f x
      + (D f i y / W f y) * ((W f y - W f x) / W f x) := by
    unfold nu
    field_simp
    ring
  have h1 : |(D f i x - D f i y) / W f x| ≤ L * dist x y := by
    rw [abs_div, abs_of_pos hx]
    exact (div_le_self (abs_nonneg _) (one_le_W f x)).trans (hd i)
  have h2 : |(D f i y / W f y) * ((W f y - W f x) / W f x)| ≤ n * (L * dist x y) := by
    rw [abs_mul, abs_div, abs_of_pos hy, abs_div, abs_of_pos hx]
    have a : |D f i y| / W f y ≤ 1 := (div_le_one hy).2 (abs_le_W f y i)
    have b : |W f y - W f x| / W f x ≤ n * (L * dist x y) := by
      refine (div_le_self (abs_nonneg _) (one_le_W f x)).trans ?_
      rw [abs_sub_comm]
      refine (W_diff f x y).trans ?_
      refine (Finset.sum_le_sum fun j _ => hd j).trans ?_
      simp
    have := mul_le_mul a b (by positivity) zero_le_one
    simpa using this
  rw [Real.dist_eq, e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  push_cast
  ring

lemma H_formula (f : (Fin n → ℝ) → ℝ) (x) (hd : ∀ i, DifferentiableAt ℝ (D f i) x) :
    H f x = (∑ i, D (D f i) i x) / W f x
      - (∑ i, ∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3 := by
  have hW := W_pos f x
  have hsum : HasFDerivAt (fun y => 1 + ∑ j, D f j y ^ 2)
      (∑ j, (2 * D f j x) • fderiv ℝ (D f j) x) x := by
    have h := HasFDerivAt.sum (u := Finset.univ) fun j _ => ((hd j).hasFDerivAt.pow 2)
    have e : (fun y => ∑ j, D f j y ^ 2) = ∑ j, (fun y => D f j y) ^ 2 := by
      funext y; rw [Finset.sum_apply]; rfl
    have e' : (∑ j, (2 * D f j x) • fderiv ℝ (D f j) x)
        = ∑ j, (2 • D f j x ^ (2 - 1)) • fderiv ℝ (D f j) x :=
      Finset.sum_congr rfl fun j _ => by
        rw [show 2 - 1 = 1 from rfl, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    refine HasFDerivAt.const_add 1 ?_
    rw [e, e']
    exact h
  have hne : (1 + ∑ j, D f j x ^ 2) ≠ 0 := by positivity
  have hWd : HasFDerivAt (W f)
      ((1 / (2 * W f x)) • ∑ j, (2 * D f j x) • fderiv ℝ (D f j) x) x :=
    hsum.sqrt hne
  have key : ∀ i, D (nu f i) i x
      = D (D f i) i x / W f x - (∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3 := by
    intro i
    have hi := (hasDerivAt_inv hW.ne').comp_hasFDerivAt x hWd
    have hm := (hd i).hasFDerivAt.mul hi
    have hn : HasFDerivAt (nu f i) (D f i x • (-(W f x ^ 2)⁻¹) •
        ((1 / (2 * W f x)) • ∑ j, (2 * D f j x) • fderiv ℝ (D f j) x)
        + (W f x)⁻¹ • fderiv ℝ (D f i) x) x := by
      exact hm
    have hs : ∑ j, 2 * D f j x * D (D f j) i x = 2 * ∑ j, D f j x * D (D f j) i x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs2 : ∑ j, D f i x * D f j x * D (D f j) i x
        = D f i x * ∑ j, D f j x * D (D f j) i x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    show fderiv ℝ (nu f i) x (Pi.single i 1) = _
    rw [hn.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul]
    change D f i x * (-(W f x ^ 2)⁻¹ * (1 / (2 * W f x) * ∑ j, 2 * D f j x * D (D f j) i x))
      + (W f x)⁻¹ * D (D f i) i x = _
    rw [hs, hs2]
    field_simp
    ring
  unfold H
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div]

lemma symm (f : (Fin n → ℝ) → ℝ) (hf : Differentiable ℝ f) (x)
    (hd : ∀ i, DifferentiableAt ℝ (D f i) x) (i j : Fin n) :
    D (D f j) i x = D (D f i) j x := by
  let f'' : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
    ∑ k, (fderiv ℝ (D f k) x).smulRight (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k)
  have hdec : fderiv ℝ f = fun y => ∑ k, D f k y •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) := by
    funext y
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ k, v k • (Pi.single k 1 : Fin n → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [hv]
    rw [map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [D, mul_comm]
  have h2 : HasFDerivAt (fderiv ℝ f) f'' x := by
    rw [hdec]
    have h := HasFDerivAt.sum (u := Finset.univ) fun k _ =>
      ((hd k).hasFDerivAt.smul_const
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k))
    have e : (fun y => ∑ k, D f k y •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k))
        = ∑ k, fun y => D f k y •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) := by
      funext y; rw [Finset.sum_apply]
    rw [e]
    exact h
  have hs := second_derivative_symmetric (f := f) (f' := fderiv ℝ f) (f'' := f'')
    (fun y => (hf y).hasFDerivAt) h2 (Pi.single i 1) (Pi.single j 1)
  have ev : ∀ a b : Fin n, f'' (Pi.single a 1) (Pi.single b 1) = D (D f b) a x := by
    intro a b
    simp only [f'', ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp [D]
    · intro k _ hk; simp [hk]
    · simp
  rwa [ev, ev] at hs

lemma bound (f : (Fin n → ℝ) → ℝ) (L : NNReal) (hL : ∀ i, LipschitzWith L (D f i)) (x)
    (i j : Fin n) : |D (D f j) i x| ≤ L := by
  have h := norm_fderiv_le_of_lipschitz ℝ (hL j) (x₀ := x)
  have h2 := (fderiv ℝ (D f j) x).le_of_opNorm_le h (Pi.single i 1)
  simpa [D, Pi.norm_single] using h2

lemma H_bound (f : (Fin n → ℝ) → ℝ) (L : NNReal) (hL : ∀ i, LipschitzWith L (D f i)) (x)
    (hd : ∀ i, DifferentiableAt ℝ (D f i) x) : |H f x| ≤ 2 * n * L := by
  have hW := W_pos f x
  have h1W := one_le_W f x
  rw [H_formula f x hd]
  have a : |(∑ i, D (D f i) i x) / W f x| ≤ n * L := by
    rw [abs_div, abs_of_pos hW]
    refine (div_le_self (abs_nonneg _) h1W).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => bound f L hL x i i).trans ?_
    simp
  have b : |(∑ i, ∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3| ≤ n * L := by
    rw [abs_div, abs_of_pos (pow_pos hW 3), div_le_iff₀ (pow_pos hW 3)]
    have s1 : |∑ i, ∑ j, D f i x * D f j x * D (D f j) i x|
        ≤ (∑ i, |D f i x|) ^ 2 * L := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (bound f L hL x i j) (by positivity)
    have s2 : (∑ i, |D f i x|) ^ 2 ≤ n * W f x ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |D f i x|)).trans ?_
      simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [W_sq]; linarith
    refine s1.trans ((mul_le_mul_of_nonneg_right s2 L.2).trans ?_)
    have : W f x ^ 2 ≤ W f x ^ 3 := pow_le_pow_right₀ h1W (by norm_num)
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (Nat.cast_nonneg n) L.2)
    calc (n : ℝ) * W f x ^ 2 * (L : ℝ) = (n : ℝ) * (L : ℝ) * W f x ^ 2 := by ring
      _ ≤ (n : ℝ) * (L : ℝ) * W f x ^ 3 := this
  refine (abs_sub _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))

end P79657

open P79657 in
theorem OMA.solution : type_of% @OMA.S_mo_79657.main := by
  intro n f L hf hL
  have hdiff : ∀ᵐ x : Fin n → ℝ, ∀ i, DifferentiableAt ℝ (D f i) x :=
    ae_all_iff.2 fun i => (hL i).ae_differentiableAt
  refine ⟨?_, ?_⟩
  · filter_upwards [hdiff] with x hx
    exact ⟨hx, symm f hf x hx, bound f L hL x, H_formula f x hx, H_bound f L hL x hx⟩
  · intro φ K hφ hc
    have hnu := nu_lip f L hL
    have hA : ∀ i, Integrable (fun x => lineDeriv ℝ (nu f i) x (Pi.single i 1) * φ x) := by
      intro i
      have h := (hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc).bdd_mul
        (f := fun x => lineDeriv ℝ (nu f i) x (Pi.single i 1))
        (c := (((n + 1) * L : NNReal) : ℝ) * ‖(Pi.single i 1 : Fin n → ℝ)‖)
        (aestronglyMeasurable_lineDeriv (hnu i).continuous volume)
        (Filter.Eventually.of_forall fun x => norm_lineDeriv_le_of_lipschitz ℝ (hnu i))
      exact h
    have hB : ∀ i, Integrable (fun x => nu f i x * D φ i x) := by
      intro i
      have hm : AEStronglyMeasurable (D φ i) volume :=
        (measurable_fderiv_apply_const ℝ φ (Pi.single i 1)).aestronglyMeasurable
      have hsupp : HasCompactSupport (D φ i) := hc.fderiv_apply ℝ (Pi.single i 1)
      have hDi : Integrable (D φ i) volume := by
        have hon : IntegrableOn (D φ i) (tsupport (D φ i)) volume := by
          refine IntegrableOn.of_bound hsupp.measure_lt_top hm.restrict
            ((K : ℝ) * ‖(Pi.single i 1 : Fin n → ℝ)‖) (Filter.Eventually.of_forall fun x => ?_)
          exact (fderiv ℝ φ x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hφ) _
        exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 hon
      refine hDi.bdd_mul (c := 1) (hnu i).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, nu, abs_div, abs_of_pos (W_pos f x)]
      exact (div_le_one (W_pos f x)).2 (abs_le_W f x i)
    have key : ∀ i, ∫ x, nu f i x * D φ i x
        = - ∫ x, lineDeriv ℝ (nu f i) x (Pi.single i 1) * φ x := by
      intro i
      have h := (hnu i).integral_lineDeriv_mul_eq (μ := volume) hφ hc (Pi.single i 1)
      rw [h, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hφ.ae_differentiableAt (μ := volume)] with x hx
      rw [hx.lineDeriv_eq_fderiv, map_neg, D]
      ring
    have hH : ∫ x, H f x * φ x
        = ∑ i, ∫ x, lineDeriv ℝ (nu f i) x (Pi.single i 1) * φ x := by
      rw [← integral_finset_sum _ fun i _ => hA i]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun i => (hnu i).ae_differentiableAt (μ := volume)] with x hx
      rw [H, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hx i).lineDeriv_eq_fderiv, D]
    rw [integral_finset_sum _ fun i _ => hB i, hH, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => key i
