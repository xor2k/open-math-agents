import OMAStatements.S_mo_410147

open OMA.S_mo_410147

lemma mo410147_norm_factor (μ L : ℂ) (hμ : μ ≠ 0) (p q : ℝ) :
    peripheralLength μ L p q = ‖((p : ℂ) + (q : ℂ) * (L / μ))‖ * ‖μ‖ := by
  unfold peripheralLength
  rw [← norm_mul]
  congr 1
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hμ]

lemma mo410147_form_factor (μ L : ℂ) (hμ : μ ≠ 0) (p q : ℝ) :
    surgeryForm μ L p q =
      surgeryForm μ L 1 0 *
        ((p + q * (L / μ).re)^2 + (q * (L / μ).im)^2) := by
  have hbase : surgeryForm μ L 1 0 = ‖μ‖ ^ 2 / cuspArea μ L := by
    simp [surgeryForm, peripheralLength]
  rw [hbase, surgeryForm, mo410147_norm_factor μ L hμ, mul_pow, Complex.sq_norm]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_410147.main := by
  intro K σ vol inj μ L E c₁ c₂ harea hmer hsig hexc
  have hμ (k : K) : μ k ≠ 0 := by
    intro hz
    have h := hmer k
    rw [hz, norm_zero] at h
    linarith
  constructor
  · intro k p q hg he
    have hlen := hexc k p q hg he
    rw [mo410147_norm_factor (μ k) (L k) (hμ k)] at hlen
    have hre : |(p : ℝ) + (q : ℝ) * (L k / μ k).re| ≤ 6 := by
      let z : ℂ := (p : ℂ) + (q : ℂ) * (L k / μ k)
      have hz : z.re = (p : ℝ) + (q : ℝ) * (L k / μ k).re := by
        simp [z, Complex.add_re, Complex.mul_re]
      rw [← hz]
      calc
        |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        _ ≤ ‖z‖ * ‖μ k‖ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmer k) (norm_nonneg z)
        _ ≤ 6 := by simpa only [z, Complex.ofReal_intCast] using hlen
    refine ⟨hre, ?_⟩
    intro hq
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have hdiv :
        |(p : ℝ) / (q : ℝ) + (L k / μ k).re| ≤ 6 / |(q : ℝ)| := by
      have hid : (p : ℝ) / (q : ℝ) + (L k / μ k).re =
          ((p : ℝ) + (q : ℝ) * (L k / μ k).re) / (q : ℝ) := by
        field_simp
      rw [hid, abs_div]
      exact div_le_div_of_nonneg_right hre (abs_nonneg _)
    calc
      |(p : ℝ) / (q : ℝ) + 2 * (σ k : ℝ)| =
          |((p : ℝ) / (q : ℝ) + (L k / μ k).re) +
            (2 * (σ k : ℝ) - (L k / μ k).re)| := by congr 1 <;> ring
      _ ≤ |(p : ℝ) / (q : ℝ) + (L k / μ k).re| +
          |2 * (σ k : ℝ) - (L k / μ k).re| := abs_add_le _ _
      _ ≤ 6 / |(q : ℝ)| + (c₁ * vol k * inj k ^ (-3 : ℤ) + c₂) :=
        add_le_add hdiv (hsig k)
  · intro k
    have hform := mo410147_form_factor (μ k) (L k) (hμ k)
    refine ⟨hform, ?_⟩
    have hbase : 0 < surgeryForm (μ k) (L k) 1 0 := by
      have hn : 0 < ‖μ k‖ := lt_of_lt_of_le zero_lt_one (hmer k)
      simpa [surgeryForm, peripheralLength] using div_pos (pow_pos hn 2) (harea k)
    rw [hform 1 1, hform 1 (-1)]
    apply (eq_div_iff (ne_of_gt (mul_pos (by norm_num) hbase))).2
    ring
