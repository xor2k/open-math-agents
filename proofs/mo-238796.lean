import OMAStatements.S_mo_238796

open Filter Topology OMA.S_mo_238796

private lemma hasSum_tail_succ {c : ℕ → ℂ} {n : ℕ} {s z : ℂ}
    (h : HasSum (fun k : ℕ ↦ LSeries.term c s (k + (n + 1))) z) :
    HasSum (fun k : ℕ ↦ LSeries.term c s (k + (n + 2)))
      (z - LSeries.term c s (n + 1)) := by
  have hindex : 1 + (n + 1) = n + 2 := by omega
  simpa only [Finset.sum_range_one, zero_add, Nat.add_assoc, hindex] using
    (hasSum_nat_add_iff' 1).2 h

private lemma norm_scaled_term_le {c : ℕ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : n < m)
    {b x : ℝ} (hx : b ≤ x) :
    ‖(n : ℂ) ^ (x : ℂ) * LSeries.term c (x : ℂ) m‖ ≤
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (x - b) * (n : ℝ) ^ b *
        ‖LSeries.term c (b : ℂ) m‖ := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (hn.trans hm)
  have hm0 : m ≠ 0 := (hn.trans hm).ne'
  simp only [norm_mul, Complex.norm_natCast_cpow_of_pos hn, LSeries.norm_term_eq, hm0,
    if_false, Complex.ofReal_re]
  calc
    (n : ℝ) ^ x * (‖c m‖ / (m : ℝ) ^ x) =
        ((n : ℝ) / (m : ℝ)) ^ (x - b) * (n : ℝ) ^ b * (‖c m‖ / (m : ℝ) ^ b) := by
      conv_lhs => rw [show x = (x - b) + b by ring]
      rw [Real.rpow_add hn', Real.rpow_add hm', Real.div_rpow hn'.le hm'.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hm

/-- After multiplication by `n ^ x`, the tail starting at `n + 1` is bounded
by its absolute sum at `b` times `n ^ b * (n / (n + 1)) ^ (x - b)`. -/
private lemma tendsto_scaled_tail {c : ℕ → ℂ} {n : ℕ} (hn : 0 < n) {b : ℝ} {g : ℝ → ℂ}
    (h : ∀ x : ℝ, b ≤ x →
      HasSum (fun k : ℕ ↦ LSeries.term c (x : ℂ) (k + (n + 1))) (g x)) :
    Tendsto (fun x : ℝ ↦ (n : ℂ) ^ (x : ℂ) * g x) atTop (𝓝 0) := by
  let q : ℝ := (n : ℝ) / ((n + 1 : ℕ) : ℝ)
  let A (k : ℕ) : ℝ := ‖LSeries.term c (b : ℂ) (k + (n + 1))‖
  have hA : Summable A := (h b le_rfl).summable.norm
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    apply (div_lt_one (by positivity)).2
    exact_mod_cast Nat.lt_succ_self n
  have hshift : Tendsto (fun x : ℝ ↦ x - b) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-b) tendsto_id
  have hq : Tendsto (fun x : ℝ ↦ q ^ (x - b)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one q (neg_one_lt_zero.trans_le hq₀) hq₁).comp hshift
  have hbound : Tendsto (fun x : ℝ ↦ q ^ (x - b) * (n : ℝ) ^ b * ∑' k, A k) atTop
      (𝓝 0) := by
    simpa only [zero_mul] using (hq.mul_const ((n : ℝ) ^ b)).mul_const (∑' k, A k)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [eventually_ge_atTop b] with x hx
  have hs := (h x hx).mul_left ((n : ℂ) ^ (x : ℂ))
  rw [← hs.tsum_eq, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hs.summable.norm.tsum_mono (hA.mul_left _) fun k ↦ ?_)
  exact norm_scaled_term_le hn (by omega) hx

private lemma coefficient_eq_of_tail {f : ℂ → ℂ} {c : ℕ → ℂ} {a : ℝ} {n : ℕ}
    (h : ∀ s : ℂ, a < s.re →
      HasSum (fun k : ℕ ↦ LSeries.term c s (k + (n + 1))) (seriesResidual f n s)) :
    coefficients f (n + 1) = c (n + 1) := by
  let b := a + 1
  have hab : a < b := by dsimp [b]; linarith
  have htail : Tendsto
      (fun x : ℝ ↦ ((n + 1 : ℕ) : ℂ) ^ (x : ℂ) *
        (seriesResidual f n x - LSeries.term c (x : ℂ) (n + 1))) atTop (𝓝 0) :=
    tendsto_scaled_tail (Nat.succ_pos n) (b := b) fun x hx ↦
      hasSum_tail_succ (h x (by simpa only [Complex.ofReal_re] using hab.trans_le hx))
  have hlim : Tendsto
      (fun x : ℝ ↦ (n + 1 : ℂ) ^ (x : ℂ) * seriesResidual f n x)
      atTop (𝓝 (c (n + 1))) := by
    rw [← add_zero (c (n + 1))]
    refine (tendsto_const_nhds.add htail).congr fun x ↦ ?_
    simp only [Nat.cast_succ, mul_sub, LSeries.pow_mul_term_eq, add_sub_cancel]
  exact hlim.limUnder_eq

theorem OMA.solution : type_of% @OMA.S_mo_238796.main := by
  intro f a
  refine ⟨?_, fun h ↦ ⟨coefficients f, h⟩⟩
  rintro ⟨c, hc⟩
  have hres (n : ℕ) : ∀ s : ℂ, a < s.re →
      HasSum (fun k : ℕ ↦ LSeries.term c s (k + (n + 1))) (seriesResidual f n s) := by
    induction n with
    | zero =>
        intro s hs
        simpa [seriesResidual] using
          (hasSum_nat_add_iff' 1).2 (show HasSum (LSeries.term c s) (f s) from hc s hs)
    | succ n ih =>
        intro s hs
        rw [seriesResidual, ← coefficients, coefficient_eq_of_tail ih]
        simpa only [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Nat.cast_succ] using
          hasSum_tail_succ (ih s hs)
  intro s hs
  apply (LSeriesHasSum_congr s (f s) ?_).mp (hc s hs)
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact (coefficient_eq_of_tail (hres n)).symm
