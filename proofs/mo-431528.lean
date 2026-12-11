import OMAStatements.S_mo_431528

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate BigOperators

namespace OMA.Fourier

open OMA.S_mo_431528

private lemma factorial_ne (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero j

private lemma coeff_succ (a : ℝ) (j : ℕ) :
    coeff a (j + 1) = coeff a j * ((a : ℂ) + j) / ((j : ℂ) + 1) := by
  simp only [coeff, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [div_mul_eq_mul_div, div_div, mul_comm ((j : ℂ) + 1)]

private lemma coeff_zero (a : ℝ) : coeff a 0 = 1 := by
  simp [coeff, ascPochhammer_zero]

private lemma coeff_conj (a : ℝ) (j : ℕ) : conj (coeff a j) = coeff a j := by
  induction j with
  | zero => simp [coeff_zero]
  | succ j ih =>
    rw [coeff_succ]
    simp [ih]

private noncomputable def term (a : ℝ) (x : ℂ) (j : ℕ) := coeff a j * x ^ j

private lemma term_abs_summable (a : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun j => ‖term a x j‖ := by
  let r := (1 + ‖x‖) / 2
  have hr : r < 1 := by dsimp [r]; linarith
  have hrx : 0 < r - ‖x‖ := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ * |a| / (r - ‖x‖))
  refine summable_of_ratio_norm_eventually_le hr (eventually_atTop.2 ⟨N, ?_⟩)
  intro j hj
  have hj' : ‖x‖ * |a| ≤ (j : ℝ) * (r - ‖x‖) :=
    ((div_lt_iff₀ hrx).mp hN).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hrx.le)
  have hc : ‖(a : ℂ) + (j : ℂ)‖ ≤ |a| + (j : ℝ) := by
    simpa using norm_add_le (a : ℂ) (j : ℂ)
  have hd : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
    exact_mod_cast (show ‖(j : ℝ) + 1‖ = (j : ℝ) + 1 by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  have he : ‖(a : ℂ) + (j : ℂ)‖ * ‖x‖ / ((j : ℝ) + 1) ≤ r := by
    apply (div_le_iff₀ (by positivity)).2
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg x)).trans (by nlinarith only [hj', hr0])
  rw [norm_norm, norm_norm, term, coeff_succ, pow_succ, norm_mul, norm_div, norm_mul,
    norm_mul, hd, term, norm_mul]
  calc
    _ = (‖(a : ℂ) + (j : ℂ)‖ * ‖x‖ / ((j : ℝ) + 1)) * (‖coeff a j‖ * ‖x ^ j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

private lemma prod_abs_summable {f g : ℕ → ℂ}
    (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    Summable fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖ :=
  hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private lemma coeff_choose (a : ℝ) (j : ℕ) :
    Ring.choose (-(a : ℂ)) j = (-1 : ℂ) ^ j * coeff a j := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (-(a : ℂ)) j
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  rw [← descPochhammer_eval_eq_ascPochhammer] at h
  have h' := ascPochhammer_eval_neg_eq_descPochhammer ℂ (-(a : ℂ)) j
  rw [neg_neg, h] at h'
  have hs : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; simp
  unfold coeff
  rw [h', ← mul_div_assoc, ← mul_assoc, hs, one_mul, mul_div_cancel_left₀ _ (factorial_ne j)]

private lemma coeff_add (a b : ℝ) (j : ℕ) :
    coeff (a + b) j =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, coeff a p.1 * coeff b p.2 := by
  have h := Ring.add_choose_eq (r := -(a : ℂ)) (s := -(b : ℂ)) j (Commute.all _ _)
  rw [← neg_add, ← ofReal_add, coeff_choose] at h
  simp only [coeff_choose] at h
  apply mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0))
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

private noncomputable def gen (a : ℝ) (x : ℂ) := ∑' j, term a x j

private lemma gen_add (a b : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    gen (a + b) x = gen a x * gen b x := by
  have ha := term_abs_summable a hx
  have hb := term_abs_summable b hx
  have hp := prod_abs_summable ha hb
  have hp' : Summable fun p : ℕ × ℕ => term a x p.1 * term b x p.2 :=
    hp.of_norm_bounded (fun _ => by rw [norm_mul])
  unfold gen
  rw [(summable_norm_iff.mp ha).tsum_mul_tsum_eq_tsum_sum_antidiagonal
    (summable_norm_iff.mp hb) hp']
  apply tsum_congr
  intro j
  rw [term, coeff_add, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  unfold term
  ring

private lemma gen_nat {x : ℂ} (hx : ‖x‖ < 1) (m : ℕ) :
    gen (m : ℝ) x = ((1 - x)⁻¹) ^ m := by
  have hzero : ∀ j : ℕ, coeff 0 (j + 1) = 0 := by
    intro j
    induction j with
    | zero => simp [coeff_succ]
    | succ j ih => rw [coeff_succ, ih, zero_mul, zero_div]
  have hone : gen 1 x = (1 - x)⁻¹ := by
    unfold gen
    simpa only [term, coeff, ofReal_one, ← Nat.cast_factorial, div_self (factorial_ne _), one_mul]
      using tsum_geometric_of_norm_lt_one hx
  induction m with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, gen]
    rw [tsum_eq_single 0]
    · simp [term, coeff_zero]
    · intro j hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp [term, hzero]
  | succ m ih => rw [Nat.cast_succ, gen_add _ _ hx, ih, hone, pow_succ]

private lemma gen_conj (a : ℝ) (x : ℂ) : gen a (conj x) = conj (gen a x) := by
  unfold gen
  rw [Complex.conj_tsum]
  simp only [term, map_mul, map_pow, coeff_conj]

private lemma gen_kernel (m : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    gen ((m : ℝ) / 2) x * gen ((m : ℝ) / 2) (conj x) =
      ((‖1 - x‖ ^ m : ℝ) : ℂ)⁻¹ := by
  let a := (m : ℝ) / 2
  have h : gen a x ^ 2 = ((1 - x)⁻¹) ^ m := by
    rw [pow_two, ← gen_add _ _ hx, show a + a = (m : ℝ) by dsimp [a]; ring, gen_nat hx]
  have hnorm := congrArg norm h
  simp only [norm_pow, norm_inv, inv_pow] at hnorm
  change gen a x * gen a (conj x) = _
  rw [gen_conj, Complex.mul_conj', ← ofReal_pow, hnorm, ofReal_inv]

private noncomputable def wave (k : ℤ) (t : ℝ) : ℂ :=
  exp ((k : ℂ) * (t : ℂ) * I)

private lemma wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  unfold wave
  rw [← ofReal_intCast, ← ofReal_mul, norm_exp_ofReal_mul_I]

private lemma wave_conj (t : ℝ) : conj (wave 1 t) = wave (-1) t := by
  simp [wave, ← exp_conj, mul_neg, neg_mul]

private lemma wave_add (k l : ℤ) (t : ℝ) :
    wave (k + l) t = wave k t * wave l t := by
  simp only [wave, Int.cast_add, add_mul, exp_add]

private lemma wave_pow (k : ℤ) (j : ℕ) (t : ℝ) :
    wave k t ^ j = wave ((j : ℤ) * k) t := by
  unfold wave
  rw [← exp_nat_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private lemma wave_integral (k : ℤ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave k t) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst k
    simp [wave]
  · have hne : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    simp only [wave]
    calc
      _ = ∫ t : ℝ in 0..2 * Real.pi, exp (((k : ℂ) * I) * (t : ℂ)) := by
        congr 1
        funext t
        congr 1
        ring
      _ = 0 := by
        rw [integral_exp_mul_complex hne]
        have h : (k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * I) := by
          push_cast
          ring
        rw [h, exp_int_mul_two_pi_mul_I]
        simp

private noncomputable def amp (a : ℝ) (w : ℂ) (p : ℕ × ℕ) : ℂ :=
  term a w p.1 * term a (conj w) p.2

private def freq (k : ℤ) (p : ℕ × ℕ) : ℤ := k - p.1 + p.2

private lemma term_wave (a : ℝ) (w : ℂ) (k : ℤ) (p : ℕ × ℕ) (t : ℝ) :
    wave k t * (term a (w * wave (-1) t) p.1 * term a (conj w * wave 1 t) p.2) =
      amp a w p * wave (freq k p) t := by
  simp only [amp, term, mul_pow, wave_pow, freq, mul_neg, mul_one, sub_eq_add_neg, wave_add]
  ring

private lemma kernel_sum (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (k : ℤ) (t : ℝ) :
    wave k t / ((‖1 - w * wave (-1) t‖ ^ m : ℝ) : ℂ) =
      ∑' p : ℕ × ℕ, amp ((m : ℝ) / 2) w p * wave (freq k p) t := by
  let a := (m : ℝ) / 2
  let x := w * wave (-1) t
  have hx : ‖x‖ < 1 := by simpa [x, norm_mul, wave_norm] using hw
  have hcx : conj x = conj w * wave 1 t := by
    simp only [x, map_mul, ← wave_conj, conj_conj]
  have h1 := term_abs_summable a hx
  have h2 := term_abs_summable a (x := conj x) (by rwa [norm_conj])
  have hs : Summable fun p : ℕ × ℕ => term a x p.1 * term a (conj x) p.2 :=
    (prod_abs_summable h1 h2).of_norm_bounded (fun _ => by rw [norm_mul])
  have hm := (summable_norm_iff.mp h1).hasSum.mul_eq
    (summable_norm_iff.mp h2).hasSum hs.hasSum
  change _ = ∑' p, amp a w p * wave (freq k p) t
  rw [div_eq_mul_inv, ← gen_kernel m hx]
  change wave k t * (gen a x * gen a (conj x)) = _
  rw [show gen a x * gen a (conj x) = _ from hm, ← hs.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [hcx]
  exact term_wave a w k p t

private lemma integrate_kernel (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (k : ℤ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave k t / ((‖1 - w * wave (-1) t‖ ^ m : ℝ) : ℂ)) =
    ((2 * Real.pi : ℝ) : ℂ) *
      ∑' p : ℕ × ℕ, if freq k p = 0 then amp ((m : ℝ) / 2) w p else 0 := by
  let a := (m : ℝ) / 2
  let f := fun (p : ℕ × ℕ) (t : ℝ) => amp a w p * wave (freq k p) t
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hc (p : ℕ × ℕ) : Continuous (f p) := by
    unfold f wave
    fun_prop
  have hi (p : ℕ × ℕ) : IntervalIntegrable (f p) volume 0 (2 * Real.pi) :=
    (hc p).intervalIntegrable _ _
  have hs : Summable fun p : ℕ × ℕ =>
      ∫ t : ℝ in Ioc 0 (2 * Real.pi), ‖f p t‖ := by
    simp only [f, norm_mul, wave_norm, mul_one, setIntegral_const, smul_eq_mul, amp]
    exact (prod_abs_summable (term_abs_summable a hw)
      (term_abs_summable a (x := conj w) (by rwa [norm_conj]))).mul_left _
  simp_rw [kernel_sum m hw]
  change (∫ t : ℝ in 0..2 * Real.pi, ∑' p, f p t) = _
  rw [intervalIntegral.integral_of_le hle,
    ← integral_tsum_of_summable_integral_norm (fun p => (hi p).1) hs, ← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [← intervalIntegral.integral_of_le hle]
  simp only [f, intervalIntegral.integral_const_mul, wave_integral]
  split_ifs <;> ring

private noncomputable def hyperTerm (a : ℝ) (n : ℕ) (y : ℂ) (j : ℕ) : ℂ :=
  ((j.factorial : ℂ)⁻¹ * (ascPochhammer ℂ j).eval (a : ℂ) *
    (ascPochhammer ℂ j).eval ((a : ℂ) + n) *
    ((ascPochhammer ℂ j).eval ((n : ℂ) + 1))⁻¹) * y ^ j

private lemma hyper_eq (a : ℝ) (n : ℕ) (y : ℂ) :
    ordinaryHypergeometric (a : ℂ) ((a : ℂ) + n) ((n : ℂ) + 1) y =
      ∑' j, hyperTerm a n y j := by
  unfold ordinaryHypergeometric FormalMultilinearSeries.sum
  rw [ordinaryHypergeometricSeries_apply_eq']
  simp only [hyperTerm, smul_eq_mul]

private lemma poch_add (x : ℂ) (n j : ℕ) :
    (ascPochhammer ℂ (n + j)).eval x =
      (ascPochhammer ℂ n).eval x * (ascPochhammer ℂ j).eval (x + n) := by
  rw [← ascPochhammer_mul ℂ n j, Polynomial.eval_mul, Polynomial.eval_comp]
  simp

private lemma hyper_coeff (a : ℝ) (n j : ℕ) (y : ℂ) :
    coeff a (n + j) * coeff a j * y ^ j = coeff a n * hyperTerm a n y j := by
  have hf : (↑(n + j).factorial : ℂ) =
      (n.factorial : ℂ) * (ascPochhammer ℂ j).eval ((n : ℂ) + 1) := by
    simpa only [← Nat.cast_factorial, add_comm (n : ℂ) 1] using poch_add 1 n j
  have hn : (ascPochhammer ℂ j).eval ((n : ℂ) + 1) ≠ 0 := by
    intro hz
    exact factorial_ne (n + j) (by simp [hf, hz])
  unfold coeff hyperTerm
  rw [poch_add, hf]
  field_simp [factorial_ne n, factorial_ne j, hn]

private def diag (k : ℤ) (j : ℕ) : ℕ × ℕ := (k.toNat + j, (-k).toNat + j)

private lemma diagonal (a : ℝ) (w : ℂ) (k : ℤ) :
    (∑' p : ℕ × ℕ, if freq k p = 0 then amp a w p else 0) =
      (w ^ k.toNat * conj w ^ (-k).toNat) * coeff a k.natAbs *
        ordinaryHypergeometric (a : ℂ) ((a : ℂ) + (k.natAbs : ℂ))
          ((k.natAbs : ℂ) + 1) ((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
  let f := fun p : ℕ × ℕ => if freq k p = 0 then amp a w p else 0
  have hd : Function.Injective (diag k) := by
    intro j l h
    have h' := congrArg Prod.fst h
    simp only [diag] at h'
    omega
  have hs : Function.support f ⊆ Set.range (diag k) := by
    intro p hp
    have hf : freq k p = 0 := by
      by_contra hn
      exact hp (if_neg hn)
    rcases p with ⟨i, j⟩
    simp only [freq] at hf
    by_cases hk : 0 ≤ k
    · exact ⟨j, by unfold diag; congr 1 <;> omega⟩
    · exact ⟨i, by unfold diag; congr 1 <;> omega⟩
  have hf (j : ℕ) : freq k (diag k j) = 0 := by
    simp only [freq, diag]
    omega
  change (∑' p, f p) = _
  rw [← hd.tsum_eq hs, hyper_eq, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have hp : (w * conj w) ^ j = (((‖w‖ ^ (2 : ℕ) : ℝ) : ℂ)) ^ j := by
    rw [Complex.mul_conj', ofReal_pow]
  have ha :
      coeff a (k.toNat + j) * coeff a ((-k).toNat + j) =
        coeff a (k.natAbs + j) * coeff a j := by
    by_cases hk : 0 ≤ k
    · rw [show (-k).toNat = 0 by omega, show k.toNat = k.natAbs by omega, zero_add]
    · rw [show k.toNat = 0 by omega, show (-k).toNat = k.natAbs by omega, zero_add, mul_comm]
  simp only [f, hf, if_pos]
  simp only [amp, diag, term, pow_add]
  calc
    _ = (w ^ k.toNat * conj w ^ (-k).toNat) *
        ((coeff a (k.toNat + j) * coeff a ((-k).toNat + j)) * (w * conj w) ^ j) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [ha, hp, hyper_coeff]; ring

private lemma fold_lt {z : ℂ} (hz : ‖z‖ ≠ 1) : ‖fold z‖ < 1 := by
  unfold fold
  split_ifs with h
  · exact h
  · rw [norm_inv, norm_conj, inv_lt_one_iff₀]
    exact Or.inr (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz))

private lemma fold_norm (z u : ℂ) (hu : ‖u‖ = 1) :
    ‖u - z‖ = max 1 ‖z‖ * ‖1 - fold z * conj u‖ := by
  unfold fold
  split_ifs with h
  · have hs : u * conj u = 1 := by rw [Complex.mul_conj', hu]; simp
    rw [max_eq_left h.le, one_mul, ← hs, ← sub_mul, norm_mul, norm_conj, hu, mul_one]
  · have hz : z ≠ 0 := by
      intro hz
      simp [hz] at h
    have hv : 1 - (conj z)⁻¹ * conj u = conj ((z - u) / z) := by
      rw [map_div₀, map_sub, div_eq_mul_inv]
      have hzc : conj z ≠ 0 := by simpa using hz
      field_simp
    rw [max_eq_right (le_of_not_gt h), hv, norm_conj, norm_div, norm_sub_rev z u]
    exact (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)).symm

private lemma exp_norm_ne_one (t₀ : ℂ) (ht : t₀.im ≠ 0) :
    ‖exp (t₀ * I)‖ ≠ 1 := by
  rw [Complex.norm_exp, Complex.mul_re]
  simpa using ht

private lemma integral_scale (m : ℕ) (z : ℂ) (k : ℤ) :
    (∫ t : ℝ in 0..2 * Real.pi, wave k t / ((‖wave 1 t - z‖ ^ m : ℝ) : ℂ)) =
    (((max 1 ‖z‖) ^ m : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ in 0..2 * Real.pi, wave k t / ((‖1 - fold z * wave (-1) t‖ ^ m : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  rw [fold_norm z _ (wave_norm 1 t), wave_conj, mul_pow, ofReal_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end OMA.Fourier

open OMA.Fourier OMA.S_mo_431528 in
theorem OMA.solution : type_of% @OMA.S_mo_431528.main := by
  intro t₀ k m ht
  dsimp only
  let z := exp (t₀ * I)
  have hz : ‖z‖ ≠ 1 := exp_norm_ne_one t₀ ht
  have h (t : ℝ) : exp ((t : ℂ) * I) = wave 1 t := by simp [wave]
  simp_rw [h]
  change (∫ t : ℝ in 0..2 * Real.pi, wave k t / ((‖wave 1 t - z‖ ^ m : ℝ) : ℂ)) = _
  rw [integral_scale, integrate_kernel m (fold_lt hz), Fourier.diagonal,
    ofReal_div (2 * Real.pi) ((max 1 ‖z‖) ^ m)]
  simp only [div_eq_mul_inv, z]
  ring
