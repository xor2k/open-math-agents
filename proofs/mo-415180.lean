import OMAStatements.S_mo_415180

open OMA.S_mo_415180 MeasureTheory Filter Topology

namespace OMA.P415180

variable {d : ℕ} {ι : Type} [Fintype ι]

/-! ### Scaling of integrals -/

theorem int_dil (f : Sp d → ℝ) {r : ℝ} (hr : 0 < r) : ∫ x, f (r • x) = r ^ (-(d : ℝ)) * ∫ x, f x := by
  rw [Measure.integral_comp_smul, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg hr.le _)), Real.rpow_neg hr.le, Real.rpow_natCast]

theorem fderiv_dil (f : Sp d → ℝ) (hf : Differentiable ℝ f) (s r : ℝ) (x : Sp d) :
    fderiv ℝ (fun x => r ^ s * f (r • x)) x = (r ^ s * r) • fderiv ℝ f (r • x) := by
  have h1 : HasFDerivAt (fun x : Sp d => r • x) (r • ContinuousLinearMap.id ℝ (Sp d)) x :=
    (hasFDerivAt_id x).const_smul r
  have h2 := ((hf (r • x)).hasFDerivAt.comp x h1).const_mul (r ^ s)
  have h3 : fderiv ℝ (fun x => r ^ s * f (r • x)) x = _ := h2.fderiv
  rw [h3]
  ext v
  simp [mul_assoc]

theorem kin_dil (φ : ι → Sp d → ℝ) (hφ : IsTest φ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    kin (dil (fun _ => s) r φ) = r ^ (2 * s + 2 - d) * kin φ := by
  rw [kin, kin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : Differentiable ℝ (φ i) := (hφ i).1.differentiable (by simp)
  have h1 : ∀ x, ‖fderiv ℝ (dil (fun _ => s) r φ i) x‖ ^ 2 = r ^ (2 * s + 2) * ‖fderiv ℝ (φ i) (r • x)‖ ^ 2 := by
    intro x
    have h2 := fderiv_dil (φ i) hd s r x
    have h3 : fderiv ℝ (dil (fun _ => s) r φ i) x = (r ^ s * r) • fderiv ℝ (φ i) (r • x) := h2
    rw [h3, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), Real.rpow_add hr, two_mul, Real.rpow_add hr,
      Real.rpow_two]
    ring
  simp only [h1]
  rw [integral_const_mul, int_dil (fun x => ‖fderiv ℝ (φ i) x‖ ^ 2) hr, ← mul_assoc, ← Real.rpow_add hr]
  rfl

theorem kin₁_dil (G : ι → ι → Fin d → ℝ) (φ : ι → Sp d → ℝ) (hφ : IsTest φ) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    kin₁ G (dil (fun _ => s) r φ) = r ^ (2 * s + 1 - d) * kin₁ G φ := by
  have h1 : ∀ x, (∑ i, ∑ j, ∑ μ, G i j μ * (dil (fun _ => s) r φ i x *
      fderiv ℝ (dil (fun _ => s) r φ j) x (EuclideanSpace.single μ 1))) =
      r ^ (2 * s + 1) * (fun y => ∑ i, ∑ j, ∑ μ, G i j μ * (φ i y * fderiv ℝ (φ j) y (EuclideanSpace.single μ 1))) (r • x) := by
    intro x
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro μ _
    have hd : Differentiable ℝ (φ j) := (hφ j).1.differentiable (by simp)
    have h2 := fderiv_dil (φ j) hd s r x
    have h3 : fderiv ℝ (dil (fun _ => s) r φ j) x = (r ^ s * r) • fderiv ℝ (φ j) (r • x) := h2
    rw [h3, Real.rpow_add hr, two_mul, Real.rpow_add hr, Real.rpow_one]
    simp only [dil, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [kin₁]
  simp only [h1]
  rw [integral_const_mul, int_dil (fun y => ∑ i, ∑ j, ∑ μ, G i j μ * (φ i y * fderiv ℝ (φ j) y (EuclideanSpace.single μ 1))) hr,
    ← mul_assoc, ← Real.rpow_add hr]
  rfl

theorem inv_iff (S : (ι → Sp d → ℝ) → ℝ) (s e : ℝ)
    (hS : ∀ φ, IsTest φ → ∀ r : ℝ, 0 < r → S (dil (fun _ => s) r φ) = r ^ e * S φ)
    (h0 : ∃ φ, IsTest φ ∧ S φ ≠ 0) : ScaleInv d (fun _ : ι => s) S ↔ e = 0 := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hne⟩ := h0
    have h1 := h φ hφ 2 two_pos
    rw [hS φ hφ 2 two_pos] at h1
    have h2 : (2 : ℝ) ^ e = 1 := mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
    have h3 := congrArg Real.log h2
    rw [Real.log_rpow two_pos, Real.log_one] at h3
    exact (mul_eq_zero.1 h3).resolve_right (Real.log_pos one_lt_two).ne'
  · rintro rfl φ hφ r hr
    rw [hS φ hφ r hr, Real.rpow_zero, one_mul]

/-! ### Test functions -/

/-- A bump function. -/
noncomputable def bmp (d : ℕ) : ContDiffBump (0 : Sp d) := ⟨1, 2, one_pos, one_lt_two⟩

theorem bmp_smooth : ContDiff ℝ (⊤ : ℕ∞) (bmp d) := (bmp d).contDiff

theorem bmp_supp : HasCompactSupport (bmp d) := (bmp d).hasCompactSupport

theorem bmp_zero : bmp d 0 = 1 := (bmp d).one_of_mem_closedBall (by simp [bmp])

theorem bmp_int (n : ℕ) (hn : n ≠ 0) : 0 < ∫ x, (bmp d x) ^ n := by
  have hc : Continuous fun x : Sp d => (bmp d x) ^ n := bmp_smooth.continuous.pow n
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_ ?_ ?_
  · exact bmp_supp.comp_left (g := fun t : ℝ => t ^ n) (zero_pow hn)
  · intro x; exact pow_nonneg (bmp d).nonneg _
  · simp only [bmp_zero, one_pow]; exact one_ne_zero

theorem kin_bmp (hd : 1 ≤ d) : ∃ φ : Unit → Sp d → ℝ, IsTest φ ∧ kin φ ≠ 0 := by
  refine ⟨fun _ => bmp d, fun _ => ⟨bmp_smooth, bmp_supp⟩, ?_⟩
  intro h
  have hdiff : Differentiable ℝ (bmp d) := bmp_smooth.differentiable (by simp)
  have hc : Continuous fun x : Sp d => ‖fderiv ℝ (bmp d) x‖ ^ 2 :=
    ((bmp_smooth.continuous_fderiv (by simp)).norm.pow 2)
  have hs : HasCompactSupport fun x : Sp d => ‖fderiv ℝ (bmp d) x‖ ^ 2 :=
    (bmp_supp.fderiv ℝ).comp_left (g := fun L : Sp d →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  have h0 : ∀ x : Sp d, fderiv ℝ (bmp d) x = 0 := by
    intro x
    by_contra hx
    have := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := x) hs
      (fun x => by positivity) (by simpa using hx)
    simp only [kin, Finset.univ_unique, Finset.sum_singleton] at h
    exact this.ne' h
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : ∀ x : Sp d, bmp d x = 1 := fun x => (is_const_of_fderiv_eq_zero hdiff h0 x 0).trans bmp_zero
  have h2 := bmp_supp (d := d)
  have h3 : (bmp d : Sp d → ℝ) = fun _ => 1 := funext h1
  rw [h3, HasCompactSupport, tsupport, Function.support_const one_ne_zero, closure_univ] at h2
  exact noncompact_univ (Sp d) h2

/-! ### The potential term -/

/-- The integral of a monomial in the fields. -/
noncomputable def mint (φ : ι → Sp d → ℝ) (m : ι →₀ ℕ) : ℝ := ∫ x, ∏ i, φ i x ^ m i

theorem mono_int (φ : ι → Sp d → ℝ) (hφ : IsTest φ) (m : ι →₀ ℕ) (hm : m ≠ 0) :
    Integrable fun x => ∏ i, φ i x ^ m i := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact continuous_finset_prod _ fun i _ => (hφ i).1.continuous.pow _
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm
    refine (hφ i).2.mono ?_
    intro x hx hx0
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx0]; exact zero_pow hi)

theorem pot_eq (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) (φ : ι → Sp d → ℝ) (hφ : IsTest φ) :
    pot P φ = ∑ m ∈ P.support, P.coeff m * mint φ m := by
  simp only [pot, MvPolynomial.eval_eq']
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_const_mul]; rfl
  · intro m hm
    apply (mono_int φ hφ m ?_).const_mul
    rintro rfl
    exact MvPolynomial.mem_support_iff.1 hm h0

theorem dil_test (w : ι → ℝ) (r : ℝ) (hr : 0 < r) (φ : ι → Sp d → ℝ) (hφ : IsTest φ) : IsTest (dil w r φ) := by
  intro i
  constructor
  · exact contDiff_const.mul ((hφ i).1.comp (contDiff_const_smul r))
  · exact ((hφ i).2.comp_smul hr.ne').mul_left

theorem mint_dil (w : ι → ℝ) {r : ℝ} (hr : 0 < r) (φ : ι → Sp d → ℝ) (m : ι →₀ ℕ) :
    mint (dil w r φ) m = r ^ (wt w m - d) * mint φ m := by
  have h1 : ∀ x, ∏ i, dil w r φ i x ^ m i = r ^ wt w m * (fun y => ∏ i, φ i y ^ m i) (r • x) := by
    intro x
    simp only [dil, mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [wt, Real.rpow_sum_of_pos hr]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm]
  rw [mint]
  simp only [h1]
  rw [integral_const_mul, int_dil (fun y => ∏ i, φ i y ^ m i) hr, ← mul_assoc, ← Real.rpow_add hr]
  rfl

theorem pot_dil (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) (w : ι → ℝ) (φ : ι → Sp d → ℝ) (hφ : IsTest φ)
    {r : ℝ} (hr : 0 < r) :
    pot P (dil w r φ) = ∑ m ∈ P.support, P.coeff m * mint φ m * r ^ (wt w m - d) := by
  rw [pot_eq P h0 _ (dil_test w r hr φ hφ)]
  apply Finset.sum_congr rfl
  intro m _
  rw [mint_dil w hr]; ring

/-- A nonempty part of the monomials of `P` gives a nonzero functional. -/
theorem exists_test (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) (s : Finset (ι →₀ ℕ)) (hs : s ⊆ P.support)
    (hne : s.Nonempty) : ∃ φ : ι → Sp d → ℝ, IsTest φ ∧ ∑ m ∈ s, P.coeff m * mint φ m ≠ 0 := by
  classical
  let J : (ι →₀ ℕ) → ℝ := fun m => ∫ x : Sp d, bmp d x ^ (∑ i, m i)
  let Q : MvPolynomial ι ℝ := ∑ m ∈ s, MvPolynomial.monomial m (P.coeff m * J m)
  have hQ : Q ≠ 0 := by
    obtain ⟨m, hm⟩ := hne
    intro h
    have h1 : Q.coeff m = P.coeff m * J m := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' s m, if_pos hm]
    rw [h, MvPolynomial.coeff_zero] at h1
    have h2 := MvPolynomial.mem_support_iff.1 (hs hm)
    have h3 : ∑ i, m i ≠ 0 := by
      intro h3
      apply h2
      have : m = 0 := by
        ext i
        exact (Finset.sum_eq_zero_iff.1 h3) i (Finset.mem_univ i)
      rw [this, h0]
    exact mul_ne_zero h2 (bmp_int _ h3).ne' h1.symm
  obtain ⟨t, ht⟩ : ∃ t : ι → ℝ, MvPolynomial.eval t Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (MvPolynomial.funext fun t => by rw [h t, map_zero])
  refine ⟨fun i x => t i * bmp d x, fun i => ⟨contDiff_const.mul bmp_smooth, bmp_supp.mul_left⟩, ?_⟩
  have h1 : MvPolynomial.eval t Q = ∑ m ∈ s, P.coeff m * mint (fun i (x : Sp d) => t i * bmp d x) m := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), mint]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [integral_const_mul]
    ring
  rwa [← h1]

theorem uv_iff (w : ι → ℝ) (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) :
    UVBounded d w (pot P) ↔ ∀ m ∈ P.support, wt w m ≤ d := by
  classical
  constructor
  · intro hB
    by_contra hcon
    push Not at hcon
    obtain ⟨m₁, hm₁, hlt⟩ := hcon
    obtain ⟨m₀, hm₀, hmax⟩ := P.support.exists_max_image (wt w) ⟨m₁, hm₁⟩
    have hpos : 0 < wt w m₀ - d := by linarith [hmax m₁ hm₁]
    obtain ⟨φ, hφ, hne⟩ := exists_test (d := d) P h0 (P.support.filter fun m => wt w m = wt w m₀)
      (Finset.filter_subset _ _) ⟨m₀, Finset.mem_filter.2 ⟨hm₀, rfl⟩⟩
    obtain ⟨B, hB⟩ := hB φ hφ
    have h1 : Tendsto (fun r : ℝ => ∑ m ∈ P.support, P.coeff m * mint φ m * r ^ (wt w m - wt w m₀)) atTop
        (𝓝 (∑ m ∈ P.support, if wt w m = wt w m₀ then P.coeff m * mint φ m else 0)) := by
      apply tendsto_finset_sum
      intro m hm
      split_ifs with h
      · simp [h]
      · have hlt : 0 < wt w m₀ - wt w m := by
          have := lt_of_le_of_ne (hmax m hm) h
          linarith
        have := (tendsto_rpow_neg_atTop hlt).const_mul (P.coeff m * mint φ m)
        rw [mul_zero, neg_sub] at this
        exact this
    rw [← Finset.sum_filter] at h1
    have h2 : Tendsto (fun r : ℝ => pot P (dil w r φ) * r ^ (-(wt w m₀ - d))) atTop (𝓝 0) := by
      have h3 := (tendsto_rpow_neg_atTop hpos).const_mul B
      rw [mul_zero] at h3
      apply squeeze_zero_norm' _ h3
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : 0 < r := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
      exact mul_le_mul_of_nonneg_right (hB r hr) (Real.rpow_nonneg hr0.le _)
    refine hne (tendsto_nhds_unique h1 (h2.congr' ?_))
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [pot_dil P h0 w φ hφ hr, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_assoc, ← Real.rpow_add hr]
    congr 2; ring
  · intro h φ hφ
    refine ⟨∑ m ∈ P.support, |P.coeff m * mint φ m|, fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    rw [pot_dil P h0 w φ hφ hr0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith [h m hm]))

theorem scale_iff (w : ι → ℝ) (P : MvPolynomial ι ℝ) (h0 : P.coeff 0 = 0) :
    ScaleInv d w (pot P) ↔ ∀ m ∈ P.support, wt w m = d := by
  classical
  constructor
  · intro hI
    have hle : ∀ m ∈ P.support, wt w m ≤ d := by
      rw [← uv_iff w P h0]
      intro φ hφ
      exact ⟨|pot P φ|, fun r hr => by rw [hI φ hφ r (by linarith)]⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨m₁, hm₁, hne₁⟩ := hcon
    obtain ⟨φ, hφ, hne⟩ := exists_test (d := d) P h0 (P.support.filter fun m => ¬ wt w m = d)
      (Finset.filter_subset _ _) ⟨m₁, Finset.mem_filter.2 ⟨hm₁, hne₁⟩⟩
    have h1 : Tendsto (fun r : ℝ => ∑ m ∈ P.support, P.coeff m * mint φ m * r ^ (wt w m - d)) atTop
        (𝓝 (∑ m ∈ P.support, if wt w m = d then P.coeff m * mint φ m else 0)) := by
      apply tendsto_finset_sum
      intro m hm
      split_ifs with h
      · simp [h]
      · have hlt : 0 < (d : ℝ) - wt w m := by
          have := lt_of_le_of_ne (hle m hm) h
          linarith
        have := (tendsto_rpow_neg_atTop hlt).const_mul (P.coeff m * mint φ m)
        rw [mul_zero, neg_sub] at this
        exact this
    rw [← Finset.sum_filter] at h1
    have h2 : Tendsto (fun r : ℝ => ∑ m ∈ P.support, P.coeff m * mint φ m * r ^ (wt w m - d)) atTop
        (𝓝 (pot P φ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [← pot_dil P h0 w φ hφ hr, hI φ hφ r hr]
    have h3 := tendsto_nhds_unique h1 h2
    rw [pot_eq P h0 φ hφ, ← Finset.sum_filter_add_sum_filter_not P.support (fun m => wt w m = d)] at h3
    exact hne (left_eq_add.1 h3)
  · intro h φ hφ r hr
    rw [pot_dil P h0 w φ hφ hr, pot_eq P h0 φ hφ]
    apply Finset.sum_congr rfl
    intro m hm
    rw [h m hm, sub_self, Real.rpow_zero, mul_one]

theorem fin_mono (w : ι → ℝ) (hw : ∀ i, 0 < w i) : {m : ι →₀ ℕ | wt w m ≤ d}.Finite := by
  classical
  let M : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ⌊(d : ℝ) / w i⌋₊
  refine (Set.finite_Iic M).subset ?_
  intro m hm i
  have h1 : (m i : ℝ) * w i ≤ wt w m :=
    Finset.single_le_sum (f := fun i => (m i : ℝ) * w i) (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j).le)
      (Finset.mem_univ i)
  have h2 : m i ≤ ⌊(d : ℝ) / w i⌋₊ := Nat.le_floor ((le_div_iff₀ (hw i)).2 (h1.trans hm))
  exact h2

theorem deg_iff (P : MvPolynomial ι ℝ) (hd : 1 ≤ d) :
    (∀ m ∈ P.support, wt (fun _ : ι => ((d : ℝ) - 2) / 2) m ≤ d) ↔ (P.totalDegree : ℝ) * ((d : ℝ) - 2) ≤ 2 * d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ∀ m : ι →₀ ℕ, wt (fun _ : ι => ((d : ℝ) - 2) / 2) m = ((m.sum fun _ e => e : ℕ) : ℝ) * (((d : ℝ) - 2) / 2) := by
    intro m
    rw [wt, ← Finset.sum_mul, Finsupp.sum_fintype _ _ (fun _ => rfl), Nat.cast_sum]
  simp only [h1]
  constructor
  · intro h
    rcases P.support.eq_empty_or_nonempty with he | hne
    · rw [MvPolynomial.support_eq_empty.1 he, MvPolynomial.totalDegree_zero, Nat.cast_zero, zero_mul]
      linarith
    · obtain ⟨m, hm, he⟩ := P.support.exists_mem_eq_sup hne fun m => m.sum fun _ e => e
      have := h m hm
      rw [MvPolynomial.totalDegree, he]
      linarith
  · intro h m hm
    have h2 : ((m.sum fun _ e => e : ℕ) : ℝ) ≤ P.totalDegree := by exact_mod_cast MvPolynomial.le_totalDegree hm
    have h3 : (0 : ℝ) ≤ ((m.sum fun _ e => e : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases le_total (2 : ℝ) d with hd2 | hd2
    · nlinarith
    · nlinarith

theorem action_iff (P : MvPolynomial ι ℝ) :
    UVBounded d (fun _ : ι => ((d : ℝ) - 2) / 2) (fun φ => 1 / 2 * kin φ + pot P φ) ↔
      UVBounded d (fun _ : ι => ((d : ℝ) - 2) / 2) (pot P) := by
  have hk : ∀ φ : ι → Sp d → ℝ, IsTest φ → ∀ r : ℝ, 0 < r → kin (dil (fun _ => ((d : ℝ) - 2) / 2) r φ) = kin φ := by
    intro φ hφ r hr
    rw [kin_dil φ hφ _ hr, show 2 * (((d : ℝ) - 2) / 2) + 2 - d = 0 by ring, Real.rpow_zero, one_mul]
  constructor
  · intro h φ hφ
    obtain ⟨B, hB⟩ := h φ hφ
    refine ⟨B + |1 / 2 * kin φ|, fun r hr => ?_⟩
    have h1 := hB r hr
    simp only [hk φ hφ r (by linarith)] at h1
    have h2 := abs_sub (1 / 2 * kin φ + pot P (dil (fun _ => ((d : ℝ) - 2) / 2) r φ)) (1 / 2 * kin φ)
    rw [add_sub_cancel_left] at h2
    linarith
  · intro h φ hφ
    obtain ⟨B, hB⟩ := h φ hφ
    refine ⟨|1 / 2 * kin φ| + B, fun r hr => ?_⟩
    simp only [hk φ hφ r (by linarith)]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hB r hr))

end OMA.P415180

open OMA.P415180

theorem OMA.solution : type_of% @OMA.S_mo_415180.main := by
  intro d hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [inv_iff kin s (2 * s + 2 - d) (fun φ hφ r hr => kin_dil φ hφ s hr) (kin_bmp hd)]
    constructor <;> intro h <;> linarith
  · intro ι _ G hG s
    rw [inv_iff (kin₁ G) s (2 * s + 1 - d) (fun φ hφ r hr => kin₁_dil G φ hφ s hr) hG]
    constructor <;> intro h <;> linarith
  · intro ι _ w P h0
    exact ⟨uv_iff w P h0, scale_iff w P h0⟩
  · intro ι _ w hw
    exact fin_mono w hw
  · intro ι _ P h0
    rw [action_iff, uv_iff _ P h0, deg_iff P hd]
  · intro α β _ _ P h0
    rw [uv_iff _ P h0]
    refine forall₂_congr fun m _ => ?_
    simp only [wt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Nat.cast_sum, ← Finset.sum_mul]
    constructor <;> intro h <;> linarith
