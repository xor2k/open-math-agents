import OMAStatements.S_mo_389690

/-!
The matrix is the cosine kernel integrated over a quarter of a period. Its quadratic form is
the integral of a squared trigonometric polynomial, and integration over a full period gives
a scalar multiple of the identity.
-/

open scoped Matrix.Norms.L2Operator RealInnerProductSpace
open Finset Matrix MeasureTheory Real WithLp

namespace OMA.Mo389690

noncomputable section

private def kernel (b : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ t in (0 : ℝ)..b, cos (((i.val : ℝ) - j.val) * t)

private abbrev B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := kernel (π / 2) n

private def lower (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then B n i j else 0

private lemma kernel_symm (b : ℝ) (n : ℕ) : (kernel b n).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  unfold kernel
  simp only [← neg_sub (i.val : ℝ) (j.val : ℝ), neg_mul, cos_neg]

private lemma kernel_apply (b : ℝ) {n : ℕ} (i j : Fin n) :
    kernel b n i j = if i = j then b else
      sin (((i.val : ℝ) - j.val) * b) / ((i.val : ℝ) - j.val) := by
  by_cases hij : i = j
  · subst j
    simp [kernel]
  · have h : (i.val : ℝ) - j.val ≠ 0 := by
      intro he
      apply hij
      exact Fin.ext (by exact_mod_cast sub_eq_zero.mp he)
    rw [if_neg hij, kernel, ← mul_right_inj' h, intervalIntegral.mul_integral_comp_mul_left,
      mul_zero, integral_cos, sin_zero, sub_zero]
    field_simp

private lemma kernel_full (n : ℕ) :
    kernel (2 * π) n = (2 * π : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [kernel_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [if_neg hij, smul_eq_mul, mul_zero]
    have h : ((i.val : ℝ) - j.val) * (2 * π) =
        ((2 * ((i.val : ℤ) - j.val) : ℤ) : ℝ) * π := by push_cast; ring
    rw [h, sin_int_mul_pi, zero_div]

private def mass {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, x i * cos ((i.val : ℝ) * t)) ^ 2 +
  (∑ i, x i * sin ((i.val : ℝ) * t)) ^ 2

private lemma mass_continuous {n : ℕ} (x : Fin n → ℝ) : Continuous (mass x) := by
  unfold mass
  fun_prop

private lemma dot_kernel {n : ℕ} (b : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (kernel b n *ᵥ x) = ∫ t in (0 : ℝ)..b, mass x t := by
  classical
  have hexpand (t : ℝ) :
      mass x t = ∑ i, ∑ j, (x i * x j) * cos (((i.val : ℝ) - j.val) * t) := by
    simp only [mass, pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      sub_mul, cos_sub]
    congr 1 with i
    congr 1 with j
    ring
  simp_rw [hexpand]
  have h (i j : Fin n) : Continuous (fun t : ℝ =>
      (x i * x j) * cos (((i.val : ℝ) - j.val) * t)) := by fun_prop
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum (fun j _ => (h _ j).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, kernel]
    congr 1 with i
    congr 1 with j
    ring
  · intro i _
    exact (continuous_finsetSum _ fun j _ => h i j).intervalIntegrable _ _

private lemma B_norm_le (n : ℕ) : ‖B n‖ ≤ 2 * π := by
  rw [Matrix.cstar_norm_def]
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (B n)
  have hT : T.IsSymmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff,
      Matrix.isHermitian_iff_isSymm]
    exact kernel_symm _ _
  change ‖T‖ ≤ _
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · subst x
    simp [pi_nonneg]
  have hmass (t : ℝ) : 0 ≤ mass (ofLp x) t := by unfold mass; positivity
  have hlo : 0 ≤ ∫ t in (0 : ℝ)..π / 2, mass (ofLp x) t :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ => hmass t
  have hhi : 0 ≤ ∫ t in π / 2..2 * π, mass (ofLp x) t :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun t _ => hmass t
  have hcont := mass_continuous (ofLp x)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) (2 * π))
  have hfull : (∫ t in (0 : ℝ)..2 * π, mass (ofLp x) t) = (2 * π) * ‖x‖ ^ 2 := by
    rw [← dot_kernel, kernel_full, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, EuclideanSpace.norm_sq_eq, dotProduct]
    congr 1
    simp [Real.norm_eq_abs, pow_two]
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  change |⟪T x, x⟫ / ‖x‖ ^ 2| ≤ _
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, dot_kernel, abs_of_nonneg
    (div_nonneg hlo (sq_nonneg _)), div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  change (∫ t in (0 : ℝ)..π / 2, mass (ofLp x) t) ≤ _
  linarith

private lemma entry_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  let x := EuclideanSpace.single j (1 : ℝ)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
  have he : ofLp (T x) i = A i j := by
    rw [Matrix.ofLp_toEuclideanCLM]
    change (A *ᵥ Pi.single j (1 : ℝ)) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    ‖A i j‖ = ‖ofLp (T x) i‖ := by rw [he]
    _ ≤ ‖T x‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖A‖ := by simpa [x, T, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm x

private lemma B_norm_ge {n : ℕ} (hn : 0 < n) : π / 2 ≤ ‖B n‖ := by
  let i : Fin n := ⟨0, hn⟩
  simpa [kernel_apply, abs_of_nonneg pi_nonneg] using
    entry_norm_le (B n) i i

private def coeff (k : ℕ) : ℝ :=
  if k = 0 then π / 2 else sin (k * (π / 2)) / k

private lemma B_apply_sub {n : ℕ} {i j : Fin n} (h : j ≤ i) :
    B n i j = coeff (i.val - j.val) := by
  have hv : j.val ≤ i.val := h
  have he : i = j ↔ i.val - j.val = 0 :=
    ⟨fun h => by simp [h], fun h => Fin.ext (by omega)⟩
  change kernel (π / 2) n i j = _
  simp only [kernel_apply, coeff, he, Nat.cast_sub hv]

private def shift (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val = j.val + k then 1 else 0

-- Each column of a partial shift is zero or a distinct coordinate vector.
private lemma shift_norm_le (n k : ℕ) : ‖shift n k‖ ≤ 1 := by
  classical
  let v : Fin n → ℝ := fun j => if j.val + k < n then 1 else 0
  have hdiag : (shift n k)ᴴ * shift n k = Matrix.diagonal v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, shift,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      by_cases hi : i.val + k < n
      · let r : Fin n := ⟨i.val + k, hi⟩
        rw [Finset.sum_eq_single r]
        · simp [r, v, hi]
        · intro l _ hl
          have h : l.val ≠ i.val + k := fun he => hl (Fin.ext he)
          simp [h]
        · simp
      · rw [show v i = 0 by simp [v, hi]]
        apply Finset.sum_eq_zero
        intro l _
        have h : l.val ≠ i.val + k := by have := l.isLt; omega
        simp [h]
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro l _
      have h : i.val ≠ j.val := fun he => hij (Fin.ext he)
      split_ifs with hi hj <;> try simp
      omega
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => by
    unfold v
    split_ifs <;> simp
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (shift n k)
  rw [hdiag, Matrix.l2_opNorm_diagonal] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by nlinarith)

private lemma lower_as_sum (n : ℕ) :
    lower n = ∑ k ∈ range n, coeff k • shift n k := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, shift, lower]
  by_cases h : j ≤ i
  · have hv : j.val ≤ i.val := h
    let d := i.val - j.val
    have hd : d < n := by dsimp [d]; have := i.isLt; omega
    rw [if_pos h, B_apply_sub h, Finset.sum_eq_single d]
    · have h' : i.val = j.val + d := by dsimp [d]; omega
      rw [if_pos h', mul_one]
    · intro k _ hne
      have hk : i.val ≠ j.val + k := by dsimp [d] at hne; omega
      simp [hk]
    · simp [hd]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hv : i.val < j.val := Fin.lt_def.mp (lt_of_not_ge h)
    have hk : i.val ≠ j.val + k := by omega
    simp [hk]

private lemma coeff_norm_le (k : ℕ) : ‖coeff k‖ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
  cases k with
  | zero =>
    simp [coeff, Real.norm_eq_abs, abs_of_nonneg pi_nonneg]
    linarith [pi_lt_four]
  | succ k =>
    have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    simp only [coeff, Nat.succ_ne_zero, if_false, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (le_trans zero_le_one hk), ← div_eq_mul_inv]
    have hne : (0 : ℝ) < (↑(k + 1) : ℝ) := lt_of_lt_of_le zero_lt_one hk
    calc
      _ ≤ 1 / (↑(k + 1) : ℝ) :=
        div_le_div_of_nonneg_right (abs_sin_le_one _) hne.le
      _ ≤ _ := by
        apply (div_le_div_iff₀ hne (by positivity)).mpr
        linarith

private lemma harmonic_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ range n, ((k : ℝ) + 1)⁻¹ := by
  simp [harmonic]

private lemma lower_norm_le (n : ℕ) : ‖lower n‖ ≤ 2 * (harmonic n : ℝ) := by
  rw [lower_as_sum, harmonic_real, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (shift_norm_le n k)).trans (coeff_norm_le k)

private lemma sum_embed_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (e i)) ≤ ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ (univ : Finset α).map e, f i := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i

private def marker (n r : ℕ) (i : Fin n) : ℝ :=
  if i.val % 4 = r then 1 else 0

private lemma marker_norm_le (n r : ℕ) :
    ‖(toLp 2 (marker n r) : EuclideanSpace ℝ (Fin n))‖ ≤ √(n : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      change ‖marker n r i‖ ^ 2 ≤ (1 : ℝ)
      unfold marker
      split_ifs <;> norm_num
    _ = _ := by simp

private lemma coeff_four_mul_add_one (d : ℕ) :
    coeff (4 * d + 1) = ((4 : ℝ) * d + 1)⁻¹ := by
  have hs : sin (((4 : ℝ) * d + 1) * (π / 2)) = 1 := by
    rw [show ((4 : ℝ) * d + 1) * (π / 2) = π / 2 + d * (2 * π) by ring,
      sin_add_nat_mul_two_pi, sin_pi_div_two]
  simp [coeff, hs]

private lemma row_term_nonneg {n : ℕ} (i j : Fin n) (hi : i.val % 4 = 1) :
    0 ≤ lower n i j * marker n 0 j := by
  by_cases hj : j.val % 4 = 0
  · by_cases h : j ≤ i
    · have hval : j.val ≤ i.val := h
      have hd : i.val - j.val = 4 * (i.val / 4 - j.val / 4) + 1 := by omega
      rw [lower, if_pos h, B_apply_sub h, hd, coeff_four_mul_add_one]
      simp only [marker, if_pos hj, mul_one]
      positivity
    · simp [lower, h]
  · simp [marker, hj]

-- The indicated residue classes give differences of the form 4s + 1 and positive reciprocals.
private lemma row_ge {n m k : ℕ} (hm : m ≤ k) (hk : 4 * k + 1 < n) :
    (harmonic m : ℝ) / 4 ≤ (lower n *ᵥ marker n 0) ⟨4 * k + 1, hk⟩ := by
  let i : Fin n := ⟨4 * k + 1, hk⟩
  let e : Fin m ↪ Fin n := {
    toFun := fun s => ⟨4 * (k - s.val), by have := s.isLt; omega⟩
    inj' := by
      intro s t h
      apply Fin.ext
      have he := congrArg Fin.val h
      change 4 * (k - s.val) = 4 * (k - t.val) at he
      have hs := s.isLt
      have ht := t.isLt
      omega }
  have hi : i.val % 4 = 1 := by dsimp [i]; omega
  have he (s : Fin m) : lower n i (e s) * marker n 0 (e s) =
      ((4 : ℝ) * s.val + 1)⁻¹ := by
    have hs := s.isLt
    have hv : (e s).val = 4 * (k - s.val) := rfl
    have h : e s ≤ i := by apply Fin.le_def.mpr; dsimp [i]; omega
    have hd : i.val - (e s).val = 4 * s.val + 1 := by dsimp [i]; omega
    have hj : (e s).val % 4 = 0 := by omega
    rw [lower, if_pos h, B_apply_sub h, hd, coeff_four_mul_add_one]
    simp [marker, hj]
  change _ ≤ ∑ j, lower n i j * marker n 0 j
  calc
    (harmonic m : ℝ) / 4 = ∑ s : Fin m, (4 * ((s.val : ℝ) + 1))⁻¹ := by
      rw [harmonic_real, Fin.sum_univ_eq_sum_range (fun s : ℕ => (4 * ((s : ℝ) + 1))⁻¹),
        Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      rw [_root_.mul_inv_rev, div_eq_mul_inv]
    _ ≤ ∑ s : Fin m, lower n i (e s) * marker n 0 (e s) := by
      apply Finset.sum_le_sum
      intro s _
      rw [he]
      exact inv_anti₀ (by positivity) (by linarith)
    _ ≤ _ := sum_embed_le e _ fun j => row_term_nonneg i j hi

private lemma lower_norm_ge {n : ℕ} (hn : 128 ≤ n) : log (n : ℝ) / 128 ≤ ‖lower n‖ := by
  let m := n / 8
  let e : Fin m ↪ Fin n := {
    toFun := fun k => ⟨4 * (m + k.val) + 1, by have := k.isLt; dsimp [m] at *; omega⟩
    inj' := by
      intro k l h
      apply Fin.ext
      have he := congrArg Fin.val h
      change 4 * (m + k.val) + 1 = 4 * (m + l.val) + 1 at he
      omega }
  let x : EuclideanSpace ℝ (Fin n) := toLp 2 (marker n 0)
  let y : EuclideanSpace ℝ (Fin n) := toLp 2 (marker n 1)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (lower n)
  have hsum : (m : ℝ) * ((harmonic m : ℝ) / 4) ≤ ⟪y, T x⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
    change _ ≤ ∑ i, marker n 1 i * (lower n *ᵥ marker n 0) i
    calc
      _ = ∑ _ : Fin m, (harmonic m : ℝ) / 4 := by simp
      _ ≤ ∑ k : Fin m, marker n 1 (e k) * (lower n *ᵥ marker n 0) (e k) := by
        apply Finset.sum_le_sum
        intro k _
        have h : (e k).val % 4 = 1 := by change (4 * (m + k.val) + 1) % 4 = 1; omega
        simp only [marker, if_pos h, one_mul]
        exact row_ge (k := m + k.val) (by omega) (e k).isLt
      _ ≤ _ := sum_embed_le e (fun i => marker n 1 i * (lower n *ᵥ marker n 0) i) fun i => by
        by_cases hi : i.val % 4 = 1
        · simp only [marker, if_pos hi, one_mul]
          change 0 ≤ ∑ j, lower n i j * marker n 0 j
          exact Finset.sum_nonneg fun j _ => row_term_nonneg i j hi
        · simp [marker, hi]
  have hbound : ⟪y, T x⟫ ≤ (n : ℝ) * ‖lower n‖ := by
    calc
      _ ≤ ‖y‖ * ‖T x‖ := real_inner_le_norm _ _
      _ ≤ √(n : ℝ) * (‖T‖ * √(n : ℝ)) :=
        mul_le_mul (marker_norm_le n 1)
          ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_left (marker_norm_le n 0) (norm_nonneg _)))
          (norm_nonneg _) (sqrt_nonneg _)
      _ = _ := by
        rw [show √(n : ℝ) * (‖T‖ * √(n : ℝ)) = (√(n : ℝ))^2 * ‖T‖ by ring,
          sq_sqrt (by positivity)]
        rfl
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hn_le : (n : ℝ) ≤ 16 * m := by
    exact_mod_cast (show n ≤ 16 * m by dsimp [m]; omega)
  have hmul := mul_le_mul_of_nonneg_right hn_le (norm_nonneg (lower n))
  have hH : (harmonic m : ℝ) / 64 ≤ ‖lower n‖ := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith [hsum.trans hbound, hmul]
  have h8 : 8 ≤ m + 1 := by dsimp [m]; omega
  have hn_sq : n ≤ (m + 1) ^ 2 := by
    calc
      n ≤ 8 * (m + 1) := by dsimp [m]; omega
      _ ≤ (m + 1) ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right (m + 1) h8
  have hlog := log_le_log (show (0 : ℝ) < n by positivity)
    (show (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 by exact_mod_cast hn_sq)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hharm := log_add_one_le_harmonic m
  push_cast at hharm
  linarith

end

end OMA.Mo389690

open OMA.Mo389690 in
theorem OMA.solution : type_of% @OMA.S_mo_389690.main := by
  refine ⟨B, kernel_symm (π / 2), 1 / 128 / (2 * π), 4 / (π / 2),
    by positivity, by positivity, 128, ?_⟩
  intro n hn
  change 0 < ‖B n‖ ∧
    1 / 128 / (2 * π) * ‖B n‖ * log (n : ℝ) ≤ ‖lower n‖ ∧
    ‖lower n‖ ≤ 4 / (π / 2) * ‖B n‖ * log (n : ℝ)
  have hn_pos : 0 < n := by omega
  have hB := B_norm_ge hn_pos
  have hlog : 1 ≤ log (n : ℝ) := calc
    1 = log (exp 1) := (log_exp _).symm
    _ ≤ log (n : ℝ) := log_le_log (exp_pos _) (exp_one_lt_three.le.trans (by
      exact_mod_cast (show 3 ≤ n by omega)))
  have hlog₀ : 0 ≤ log (n : ℝ) := by linarith
  refine ⟨(by positivity : 0 < π / 2).trans_le hB, ?_, ?_⟩
  · have hc : 1 / 128 / (2 * π) * ‖B n‖ ≤ 1 / 128 := by
      calc
        _ ≤ 1 / 128 / (2 * π) * (2 * π) :=
          mul_le_mul_of_nonneg_left (B_norm_le n) (by positivity)
        _ = _ := div_mul_cancel₀ _ (by positivity)
    calc
      _ ≤ (1 / 128) * log (n : ℝ) := mul_le_mul_of_nonneg_right hc hlog₀
      _ = log (n : ℝ) / 128 := by ring
      _ ≤ _ := lower_norm_ge hn
  · have hC : 4 ≤ 4 / (π / 2) * ‖B n‖ := by
      calc
        _ = 4 / (π / 2) * (π / 2) := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
    calc
      _ ≤ 2 * (harmonic n : ℝ) := lower_norm_le n
      _ ≤ 2 * (1 + log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by norm_num)
      _ ≤ 4 * log (n : ℝ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hlog₀
