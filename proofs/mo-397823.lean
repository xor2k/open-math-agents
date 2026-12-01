import OMAStatements.S_mo_397823

open scoped BigOperators

open OMA.S_mo_397823

private lemma coordinate_zero {N : ℕ} (hN : 0 < N) :
    coordinate N 0 = -1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [coordinate, hn]

private lemma coordinate_last {N : ℕ} (hN : 0 < N) :
    coordinate N (Fin.last (2 * N)) = 1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [coordinate, Fin.val_last, div_eq_iff hn]
  push_cast
  ring

/-- A positive coefficient gives a linear lower bound for the growth of the exponential sum. -/
private lemma exponential_sum_has_positive_value {I : Type*} [Fintype I]
    (a e : I → ℝ) (k : I) (hk : 0 < a k) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < ∑ i, a i * Real.exp (e i + t * a i) := by
  let F : ℝ → ℝ := fun t => ∑ i, a i * Real.exp (e i + t * a i)
  let c := a k ^ 2 * Real.exp (e k)
  have hc : 0 < c := mul_pos (pow_pos hk _) (Real.exp_pos _)
  let t := (|F 0| + 1) / c
  have ht : 0 ≤ t := div_nonneg (by positivity) hc.le
  have hdiff (i : I) : 0 ≤ a i * Real.exp (e i + t * a i) - a i * Real.exp (e i) := by
    apply sub_nonneg.mpr
    rcases le_total 0 (a i) with hi | hi
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg ht hi))) hi
    · exact mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hi))) hi
  have hsingle : c * t ≤ a k * Real.exp (e k + t * a k) - a k * Real.exp (e k) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * a k))
      (mul_nonneg hk.le (Real.exp_pos (e k)).le)
    rw [Real.exp_add]
    dsimp [c]
    linarith only [h]
  have hsum : c * t ≤ F t - F 0 := by
    have h := Finset.single_le_sum (f := fun i =>
      a i * Real.exp (e i + t * a i) - a i * Real.exp (e i))
      (s := Finset.univ) (fun i _ => hdiff i) (Finset.mem_univ k)
    unfold F
    simp only [zero_mul, add_zero, ← Finset.sum_sub_distrib]
    exact hsingle.trans h
  have hct : c * t = |F 0| + 1 := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ hc.ne']
  exact ⟨t, ht, by change 0 < F t; linarith only [hsum, hct, neg_abs_le (F 0)]⟩

private lemma exponential_sum_has_root {I : Type*} [Fintype I]
    (a e : I → ℝ) (lo hi : I) (hlo : a lo < 0) (hhi : 0 < a hi) :
    ∃ t : ℝ, (∑ i, a i * Real.exp (e i + t * a i)) = 0 := by
  let F : ℝ → ℝ := fun t => ∑ i, a i * Real.exp (e i + t * a i)
  obtain ⟨u, hu, hFu⟩ := exponential_sum_has_positive_value (fun i => - a i) e lo
    (neg_pos.mpr hlo)
  obtain ⟨v, hv, hFv⟩ := exponential_sum_has_positive_value a e hi hhi
  have hFl : F (-u) ≤ 0 := by
    simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at hFu
    simpa only [F, neg_mul] using (neg_pos.mp hFu).le
  have hcont : Continuous F := by
    unfold F
    fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc
    (le_trans (neg_nonpos.mpr hu) hv) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F (-u)) (F v) from ⟨hFl, hFv.le⟩)
  exact ⟨t, ht⟩

/-- The logarithmic tangent bound, adapted from `LaneCLai.phiL_mono` in Erdos977.erdos_977.variants.lai.lean. -/
private lemma weighted_log_ratio_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (Real.log p - Real.log q) * q ≤ p - q := by
  rcases hq.eq_or_lt with rfl | hq
  · simpa using hp.le
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h
  calc
    (Real.log p - Real.log q) * q ≤ (p / q - 1) * q :=
      mul_le_mul_of_nonneg_right h hq.le
    _ = p - q := by rw [sub_mul, div_mul_cancel₀ _ hq.ne', one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hxlo hxhi
  let a := fun i => coordinate N i - x
  have ha0 : a 0 < 0 := by
    dsimp [a]
    rw [coordinate_zero hN]
    exact sub_neg.mpr hxlo
  have ha1 : 0 < a (Fin.last (2 * N)) := by
    dsimp [a]
    rw [coordinate_last hN]
    exact sub_pos.mpr hxhi
  obtain ⟨t, ht⟩ := exponential_sum_has_root a e 0 (Fin.last (2 * N)) ha0 ha1
  let w := fun i => Real.exp (e i + t * a i)
  let Z := ∑ i, w i
  let p := fun i => w i / Z
  have hZ : 0 < Z := by
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hp (i) : 0 < p i := div_pos (Real.exp_pos _) hZ
  have hp_sum : (∑ i, p i) = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hp_centered : (∑ i, a i * p i) = 0 := by
    simp only [p, ← mul_div_assoc, ← Finset.sum_div]
    rw [show (∑ i, a i * w i) = 0 from ht, zero_div]
  have centered (q : Fin (2 * N + 1) → ℝ) :
      (∑ i, a i * q i) = (∑ i, coordinate N i * q i) - x * (∑ i, q i) := by
    simp only [a, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hp_mean : (∑ i, coordinate N i * p i) = x := by
    rw [centered p, hp_sum, mul_one] at hp_centered
    exact sub_eq_zero.mp hp_centered
  have logp (i) : e i - Real.log (p i) = Real.log Z - t * a i := by
    dsimp only [p, w]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  have affine_sum (q : Fin (2 * N + 1) → ℝ) (hs : (∑ i, q i) = 1)
      (hm : (∑ i, a i * q i) = 0) :
      (∑ i, (e i - Real.log (p i)) * q i) = Real.log Z := by
    simp only [logp, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hs, hm, mul_one, mul_zero, sub_zero]
  have hobjp : objective e p = Real.log Z := affine_sum p hp_sum hp_centered
  refine ⟨t, ht, hp, hp_sum, hp_mean, ?_⟩
  change ∀ q, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
    (∑ i, coordinate N i * q i) = x → objective e q ≤ objective e p
  intro q hq hq_sum hq_mean
  have hq_centered : (∑ i, a i * q i) = 0 := by
    rw [centered q, hq_sum, hq_mean, mul_one, sub_self]
  calc
    objective e q ≤ ∑ i, ((e i - Real.log (p i)) * q i + (p i - q i)) := by
      unfold objective
      apply Finset.sum_le_sum
      intro i _
      linarith only [weighted_log_ratio_le (hp i) (hq i)]
    _ = objective e p := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum, hq_sum,
        sub_self, add_zero, affine_sum q hq_sum hq_centered, hobjp]
