import OMAStatements.S_mo_272525

/-!
# Cancellation of the kernel and the decay in estimate (23): proofs

Source: https://mathoverflow.net/questions/272525
-/

open OMA.S_mo_272525
open MeasureTheory

namespace F242W272525

/-- A compactly supported integrable function times a continuous function is integrable. -/
lemma int_mul {r : ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hs : ∀ y : ℝ, r < |y| → ψ y = 0)
    {g : ℝ → ℂ} (hg : Continuous g) : Integrable (fun y => ψ y * g y) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono' (hψ.norm.mul_const C)
    (hψ.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  show ‖ψ y * g y‖ ≤ ‖ψ y‖ * C
  by_cases hy : |y| ≤ r
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y (abs_le.mp hy)) (norm_nonneg _)
  · rw [hs y (lt_of_not_ge hy)]
    simp

lemma cont_mono (r : ℝ) (a b : ℕ) :
    Continuous (fun y : ℝ => ((y : ℝ) : ℂ) ^ a * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ b) :=
  (Complex.continuous_ofReal.pow a).mul ((continuous_const.sub Complex.continuous_ofReal).pow b)

/-- Vanishing moments against y^k give vanishing moments against y^i (r - y)^k. -/
lemma mom_shift {r : ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hs : ∀ y : ℝ, r < |y| → ψ y = 0)
    {M : ℕ} (hmom : ∀ k : ℕ, k < M → ∫ y, ψ y * ((y : ℝ) : ℂ) ^ k = 0) :
    ∀ k i : ℕ, i + k < M →
      ∫ y, ψ y * (((y : ℝ) : ℂ) ^ i * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simpa using hmom i (by omega)
  | succ k ih =>
    intro i hi
    have e : (fun y : ℝ => ψ y * (((y : ℝ) : ℂ) ^ i * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ (k + 1)))
        = fun y : ℝ => (r : ℂ) * (ψ y * (((y : ℝ) : ℂ) ^ i * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k))
          - ψ y * (((y : ℝ) : ℂ) ^ (i + 1) * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k) := by
      funext y
      ring
    rw [e, integral_sub ((int_mul hψ hs (cont_mono r i k)).const_mul _)
      (int_mul hψ hs (cont_mono r (i + 1) k)),
      integral_const_mul, ih i (by omega), ih (i + 1) (by omega)]
    simp

lemma poly_zero {r : ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hs : ∀ y : ℝ, r < |y| → ψ y = 0)
    {M : ℕ} (hmom : ∀ k : ℕ, k < M → ∫ y, ψ y * ((y : ℝ) : ℂ) ^ k = 0) (d : ℕ → ℂ) :
    ∫ y, ψ y * ∑ k ∈ Finset.range M, d k * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k = 0 := by
  have e : (fun y : ℝ => ψ y * ∑ k ∈ Finset.range M, d k * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k)
      = fun y : ℝ => ∑ k ∈ Finset.range M,
          d k * (ψ y * (((y : ℝ) : ℂ) ^ 0 * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k)) := by
    funext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [e, integral_finsetSum]
  · refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk2 : 0 + k < M := by
      have := Finset.mem_range.mp hk
      omega
    rw [integral_const_mul, mom_shift hψ hs hmom k 0 hk2, mul_zero]
  · intro k _
    exact (int_mul hψ hs (cont_mono r 0 k)).const_mul _

/-- The core estimate: a kernel with vanishing moments against a function that is within B of
a polynomial of degree below M on the support. -/
lemma core {r B : ℝ} {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hs : ∀ y : ℝ, r < |y| → ψ y = 0)
    {M : ℕ} (hmom : ∀ k : ℕ, k < M → ∫ y, ψ y * ((y : ℝ) : ℂ) ^ k = 0) (d : ℕ → ℂ)
    (g : ℝ → ℂ) (hg : Continuous g)
    (hB : ∀ y : ℝ, |y| ≤ r →
      ‖g y - ∑ k ∈ Finset.range M, d k * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k‖ ≤ B) :
    ‖∫ y, ψ y * g y‖ ≤ B * ∫ y, ‖ψ y‖ := by
  have hP : Continuous
      (fun y : ℝ => ∑ k ∈ Finset.range M, d k * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k) :=
    continuous_finsetSum _ (fun k _ =>
      continuous_const.mul ((continuous_const.sub Complex.continuous_ofReal).pow k))
  have h1 : ∫ y, ψ y * g y = ∫ y, (ψ y * g y
      - ψ y * ∑ k ∈ Finset.range M, d k * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k) := by
    rw [integral_sub (int_mul hψ hs hg) (int_mul hψ hs hP), poly_zero hψ hs hmom d, sub_zero]
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hψ.norm.const_mul B)
    (Filter.Eventually.of_forall fun y => ?_)
  show ‖ψ y * g y - ψ y * ∑ k ∈ Finset.range M, d k * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k‖
    ≤ B * ‖ψ y‖
  by_cases hy : |y| ≤ r
  · rw [← mul_sub, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y hy) (norm_nonneg _)
  · rw [hs y (lt_of_not_ge hy)]
    simp

/-- The kernel modulated to frequency xi0. -/
noncomputable def psi (phi : ℝ → ℂ) (xi0 : ℝ) : ℝ → ℂ :=
  fun y => phi y * Complex.exp (((-(xi0 * y) : ℝ) : ℂ) * Complex.I)

lemma psi_norm (phi : ℝ → ℂ) (xi0 : ℝ) (y : ℝ) : ‖psi phi xi0 y‖ = ‖phi y‖ := by
  unfold psi
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma partI (n : ℕ) (r A xi0 : ℝ) (phi G : ℝ → ℂ) (hr : 0 < r)
    (hphi : Integrable phi) (hsupp : ∀ y : ℝ, r < |y| → phi y = 0)
    (hmom : ∀ k : ℕ, k < n + 1 → moment phi xi0 k = 0)
    (hG : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) G)
    (hA : ∀ t : ℝ, ‖iteratedDeriv (n + 1) G t‖ ≤ A) (x : ℝ) :
    ‖modConv phi xi0 G x‖ ≤ A * (2 * r) ^ (n + 1) / (n.factorial : ℝ) * ∫ y, ‖phi y‖ := by
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (hA 0)
  have hexpc : Continuous
      (fun y : ℝ => Complex.exp (((-(xi0 * y) : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hpsi : Integrable (psi phi xi0) := int_mul hphi hsupp hexpc
  have hpsis : ∀ y : ℝ, r < |y| → psi phi xi0 y = 0 := by
    intro y hy
    unfold psi
    rw [hsupp y hy, zero_mul]
  have hmom2 : ∀ k : ℕ, k < n + 1 → ∫ y, psi phi xi0 y * ((y : ℝ) : ℂ) ^ k = 0 :=
    fun k hk => hmom k hk
  have hab : x - r ≤ x + r := by linarith
  have hlt : x - r < x + r := by linarith
  have hf : ContDiffOn ℝ (n + 1) G (Set.Icc (x - r) (x + r)) := by
    exact_mod_cast hG.contDiffOn
  have hC : ∀ y ∈ Set.Icc (x - r) (x + r),
      ‖iteratedDerivWithin (n + 1) G (Set.Icc (x - r) (x + r)) y‖ ≤ A := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) hG.contDiffAt hy]
    exact hA y
  have htay : ∀ t ∈ Set.Icc (x - r) (x + r),
      ‖G t - taylorWithinEval G n (Set.Icc (x - r) (x + r)) (x - r) t‖
        ≤ A * (2 * r) ^ (n + 1) / (n.factorial : ℝ) := by
    intro t ht
    have h1 := taylor_mean_remainder_bound hab hf ht hC
    have h2 : 0 ≤ t - (x - r) := by linarith [ht.1]
    have h3 : t - (x - r) ≤ 2 * r := by linarith [ht.2]
    refine le_trans h1 ?_
    gcongr
  have hT : ∀ y : ℝ, taylorWithinEval G n (Set.Icc (x - r) (x + r)) (x - r) (x - y)
      = ∑ k ∈ Finset.range (n + 1), ((((k.factorial : ℝ)⁻¹ : ℝ) : ℂ)
          * iteratedDerivWithin k G (Set.Icc (x - r) (x + r)) (x - r))
          * ((r : ℂ) - ((y : ℝ) : ℂ)) ^ k := by
    intro y
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.real_smul, show x - y - (x - r) = r - y by ring]
    push_cast
    ring
  have hE : ∀ y : ℝ,
      phi y * (Complex.exp (((xi0 * (x - y) : ℝ) : ℂ) * Complex.I) * G (x - y))
      = Complex.exp (((xi0 * x : ℝ) : ℂ) * Complex.I) * (psi phi xi0 y * G (x - y)) := by
    intro y
    have h : (((xi0 * (x - y) : ℝ) : ℂ) * Complex.I)
        = ((xi0 * x : ℝ) : ℂ) * Complex.I + ((-(xi0 * y) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add]
    unfold psi
    ring
  have hconv : modConv phi xi0 G x
      = Complex.exp (((xi0 * x : ℝ) : ℂ) * Complex.I) * ∫ y, psi phi xi0 y * G (x - y) := by
    unfold modConv
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hE y)
  have hGc : Continuous (fun y : ℝ => G (x - y)) :=
    hG.continuous.comp (continuous_const.sub continuous_id)
  have hcore := core hpsi hpsis hmom2
    (fun k => (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ)
      * iteratedDerivWithin k G (Set.Icc (x - r) (x + r)) (x - r))
    (fun y : ℝ => G (x - y)) hGc (B := A * (2 * r) ^ (n + 1) / (n.factorial : ℝ))
    (fun y hy => by
      rw [← hT y]
      have hy2 := abs_le.mp hy
      exact htay (x - y) ⟨by linarith [hy2.2], by linarith [hy2.1]⟩)
  have hnorm : (fun y : ℝ => ‖psi phi xi0 y‖) = fun y : ℝ => ‖phi y‖ :=
    funext (psi_norm phi xi0)
  rw [hnorm] at hcore
  rw [hconv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hcore

lemma partII (M : ℕ) (C xi0 : ℝ) (phi : ℝ → ℂ) (hM : 0 < M)
    (h : ∀ (G : ℝ → ℂ) (A : ℝ), ContDiff ℝ M G → (∀ t : ℝ, ‖iteratedDeriv M G t‖ ≤ A) →
      ‖modConv phi xi0 G 0‖ ≤ C * A) :
    moment phi xi0 0 = 0 := by
  have h1 := h (fun _ => 1) 0 contDiff_const (fun t => by
    rw [iteratedDeriv_const, if_neg hM.ne']
    simp)
  rw [mul_zero] at h1
  have h2 : modConv phi xi0 (fun _ => 1) 0 = 0 := norm_le_zero_iff.mp h1
  have h3 : modConv phi xi0 (fun _ => 1) 0 = moment phi xi0 0 := by
    unfold modConv moment
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show phi y * (Complex.exp (((xi0 * (0 - y) : ℝ) : ℂ) * Complex.I) * 1)
      = phi y * Complex.exp (((-(xi0 * y) : ℝ) : ℂ) * Complex.I) * ((y : ℝ) : ℂ) ^ 0
    rw [show xi0 * (0 - y) = -(xi0 * y) by ring]
    ring
  rw [← h3]
  exact h2

end F242W272525

open F242W272525 in
theorem OMA.solution : type_of% @OMA.S_mo_272525.main := by
  refine ⟨?_, fun M C xi0 phi hM h => partII M C xi0 phi hM h⟩
  intro M r A xi0 phi G hM hr hphi hsupp hmom hG hA x
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, M = n + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact partI n r A xi0 phi G hr hphi hsupp hmom hG hA x
