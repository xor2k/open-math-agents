import OMAStatements.S_mo_164903

open OMA.S_mo_164903

namespace OMA.Disproof_mo_164903

private lemma constant_of_circle {u v : Polynomial ℝ}
    (h : u ^ 2 + v ^ 2 = 1) : u.natDegree = 0 ∧ v.natDegree = 0 := by
  have h1 : ∀ u v : Polynomial ℝ, u ^ 2 + v ^ 2 = 1 → v.natDegree ≤ u.natDegree →
      u.natDegree = 0 := by
    intro u v huv hle
    by_contra hu0
    have hu_pos : 0 < u.natDegree := Nat.pos_of_ne_zero hu0
    have hu_ne : u ≠ 0 := by
      intro h0
      simp [h0] at hu_pos
    have hu2_deg : (u ^ 2).natDegree = 2 * u.natDegree := by
      rw [sq, Polynomial.natDegree_mul hu_ne hu_ne, two_mul]
    have hv2_coeff : 0 ≤ (v ^ 2).coeff (2 * u.natDegree) := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hv2_deg : (v ^ 2).natDegree = 2 * v.natDegree := by
          rw [sq, Polynomial.natDegree_mul hv0 hv0, two_mul]
        rcases eq_or_lt_of_le hle with h_eq | h_lt
        · rw [← h_eq, ← hv2_deg, Polynomial.coeff_natDegree, sq, Polynomial.leadingCoeff_mul]
          exact mul_self_nonneg _
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
          rw [hv2_deg]
          omega
    have hu2_coeff : 0 < (u ^ 2).coeff (2 * u.natDegree) := by
      rw [← hu2_deg, Polynomial.coeff_natDegree, sq, Polynomial.leadingCoeff_mul]
      exact mul_self_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hu_ne)
    have hcoeff : (u ^ 2 + v ^ 2).coeff (2 * u.natDegree) = 0 := by
      rw [huv, Polynomial.coeff_one, if_neg]
      omega
    rw [Polynomial.coeff_add] at hcoeff
    linarith
  rcases le_total v.natDegree u.natDegree with hle | hle
  · have hu := h1 u v h hle
    exact ⟨hu, by omega⟩
  · have hv := h1 v u (by rw [add_comm, h]) hle
    exact ⟨by omega, hv⟩

private lemma norm_sq (x y : ℝ) :
    ‖Complex.ofReal x + Complex.ofReal y * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, sq]

private lemma interpolate_near (g : ℝ → ℝ) (hg : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, p.eval 0 = g 0 ∧ p.eval 1 = g 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t - g t| < 2 * δ := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn δ hδ
  refine ⟨q + Polynomial.C (g 0 - q.eval 0) * (1 - Polynomial.X) +
      Polynomial.C (g 1 - q.eval 1) * Polynomial.X, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro t ht
    have h0 : |g 0 - q.eval 0| < δ := by
      rw [abs_sub_comm]
      exact hq 0 (by norm_num)
    have h1 : |g 1 - q.eval 1| < δ := by
      rw [abs_sub_comm]
      exact hq 1 (by norm_num)
    have heq : (q + Polynomial.C (g 0 - q.eval 0) * (1 - Polynomial.X) +
        Polynomial.C (g 1 - q.eval 1) * Polynomial.X).eval t - g t =
        (q.eval t - g t) + (g 0 - q.eval 0) * (1 - t) + (g 1 - q.eval 1) * t := by
      simp
      ring
    rw [heq]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc
      _ ≤ |q.eval t - g t| + |(g 0 - q.eval 0) * (1 - t)| + |(g 1 - q.eval 1) * t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |q.eval t - g t| + |g 0 - q.eval 0| * (1 - t) + |g 1 - q.eval 1| * t := by
        rw [abs_mul, abs_of_nonneg h1t, abs_mul, abs_of_nonneg ht.1]
      _ < δ + δ * (1 - t) + δ * t := by
        linarith only [hq t ht, mul_le_mul_of_nonneg_right h0.le h1t,
          mul_le_mul_of_nonneg_right h1.le ht.1]
      _ = 2 * δ := by ring

private lemma positive_error (f : ℂ → ℝ)
    (hmem : ∀ z, z ∈ zeroSet f ↔ ‖z‖ = 1) (hc : IsClosed (zeroSet f))
    {u v : Polynomial ℝ} (hi : Interpolates u v 1 (-1)) :
    0 < maxError (zeroSet f) u v := by
  have hn : (zeroSet f).Nonempty := ⟨1, (hmem 1).mpr norm_one⟩
  have hp : Continuous (point u v) := by
    unfold point
    fun_prop
  have hbdd := (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image
    ((Metric.continuous_infDist_pt (zeroSet f)).comp hp)).bddAbove
  by_contra! hle
  have h_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (u ^ 2 + v ^ 2 - 1 : Polynomial ℝ).IsRoot t := by
    intro t ht
    have hdist : Metric.infDist (point u v t) (zeroSet f) ≤ maxError (zeroSet f) u v :=
      le_csSup hbdd ⟨t, ht, rfl⟩
    have hpt := (hc.mem_iff_infDist_zero hn).mpr
      (le_antisymm (hdist.trans hle) Metric.infDist_nonneg)
    have hsq : ‖point u v t‖ ^ 2 = 1 := by rw [(hmem _).mp hpt, one_pow]
    unfold point at hsq
    rw [norm_sq] at hsq
    simp [Polynomial.IsRoot, hsq]
  have hinf : Set.Infinite {x : ℝ | (u ^ 2 + v ^ 2 - 1 : Polynomial ℝ).IsRoot x} :=
    (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono h_on
  have hpoly : u ^ 2 + v ^ 2 = 1 :=
    sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
  obtain ⟨hu, hv⟩ := constant_of_circle hpoly
  have heq : point u v 0 = point u v 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu, Polynomial.eq_C_of_natDegree_eq_zero hv]
    simp [point]
  rw [hi.1, hi.2] at heq
  norm_num at heq

private lemma dist_bound (a b : Polynomial ℝ) (t x y : ℝ) :
    dist (point a b t) (Complex.ofReal x + Complex.ofReal y * Complex.I) ≤
      |a.eval t - x| + |b.eval t - y| := by
  have hdiff : point a b t - (Complex.ofReal x + Complex.ofReal y * Complex.I) =
      Complex.ofReal (a.eval t - x) + Complex.ofReal (b.eval t - y) * Complex.I := by
    unfold point
    push_cast
    ring
  rw [dist_eq_norm, hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

end OMA.Disproof_mo_164903

open OMA.Disproof_mo_164903

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164903.main) := by
  intro hmain
  let f : ℂ → ℝ := fun z => ‖z‖ - 1
  have hmem : ∀ z : ℂ, z ∈ zeroSet f ↔ ‖z‖ = 1 := by
    intro z
    simp [zeroSet, f, sub_eq_zero]
  have hc : IsClosed (zeroSet f) := by
    change IsClosed (f ⁻¹' {0})
    exact isClosed_singleton.preimage (continuous_norm.sub continuous_const)
  let γ : ℝ → ℂ := fun t =>
    Complex.ofReal (Real.cos (Real.pi * t)) + Complex.ofReal (Real.sin (Real.pi * t)) * Complex.I
  have hγ : ∀ t : ℝ, γ t ∈ zeroSet f := by
    intro t
    rw [hmem]
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      dsimp [γ]
      rw [OMA.Disproof_mo_164903.norm_sq]
      exact Real.cos_sq_add_sin_sq (Real.pi * t)
    nlinarith [norm_nonneg (γ t)]
  have hcont : Continuous γ := by fun_prop
  have hp1 : (-1 : ℂ) ∈ connectedComponentIn (zeroSet f) 1 := by
    have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponentIn (zeroSet f) (γ 0) := by
      refine (isPreconnected_Icc.image γ hcont.continuousOn).subset_connectedComponentIn ?_ ?_
      · exact ⟨0, by norm_num, rfl⟩
      · rintro z ⟨t, _, rfl⟩
        exact hγ t
    have hγ0 : γ 0 = 1 := by simp [γ]
    have hγ1 : γ 1 = -1 := by simp [γ]
    rw [← hγ1, ← hγ0]
    exact hsub ⟨1, by norm_num, rfl⟩
  obtain ⟨u, v, hi, hmin⟩ := hmain f 1 (-1) ((hmem 1).mpr norm_one) hp1
  have hpos := positive_error f hmem hc hi
  let δ := maxError (zeroSet f) u v / 5
  have hδ : 0 < δ := div_pos hpos (by norm_num)
  obtain ⟨a, ha0, ha1, ha⟩ := interpolate_near
    (fun t => Real.cos (Real.pi * t)) (by fun_prop) hδ
  obtain ⟨b, hb0, hb1, hb⟩ := interpolate_near
    (fun t => Real.sin (Real.pi * t)) (by fun_prop) hδ
  have hab : Interpolates a b 1 (-1) := by
    constructor <;> simp [point, ha0, ha1, hb0, hb1]
  have hub : maxError (zeroSet f) a b ≤ 4 * δ := by
    unfold maxError
    refine csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    calc
      _ ≤ dist (point a b t) (γ t) := Metric.infDist_le_dist_of_mem (hγ t)
      _ ≤ |a.eval t - Real.cos (Real.pi * t)| + |b.eval t - Real.sin (Real.pi * t)| :=
        dist_bound a b t _ _
      _ ≤ 4 * δ := by linarith only [ha t ht, hb t ht]
  unfold δ at hub
  linarith only [hpos, hmin a b hab, hub]
