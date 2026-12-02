import OMAStatements.S_mo_476403

open Filter Asymptotics Finset
open scoped Topology

namespace OMA.S_mo_476403

/- Subtracting the increments of disjoint triangular bumps from the coefficients of
a shifted zeta function preserves its pole and produces a fixed deficit at the peaks. -/

private noncomputable abbrev c : ℝ := 2 / 3

private def start (k : ℕ) : ℕ := 64 ^ k
private def width (k : ℕ) : ℕ := 16 ^ k
private def finish (k : ℕ) : ℕ := start k + 2 * width k
private def block (k : ℕ) : Finset ℕ := Finset.Icc (start k) (finish k)

private lemma start_pos (k : ℕ) : 0 < start k := pow_pos (by decide) _
private lemma width_pos (k : ℕ) : 0 < width k := pow_pos (by decide) _

private lemma width_le_start (k : ℕ) : width k ≤ start k := by
  exact Nat.pow_le_pow_left (by decide) _

private lemma finish_lt_start {i j : ℕ} (h : i < j) : finish i < start j := by
  have h1 : start (i+1) = start i * 64 := by simp [start, pow_succ]
  have h2 : start (i+1) ≤ start j := Nat.pow_le_pow_right (by decide) h
  have := start_pos i
  have := width_le_start i
  unfold finish
  omega

private lemma block_unique {n i j : ℕ} (hi : n ∈ block i) (hj : n ∈ block j) : i = j := by
  simp only [block, mem_Icc] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have := finish_lt_start h
    omega
  · exact h
  · have := finish_lt_start h
    omega

private def tent (k n : ℕ) : ℕ := min (n - start k) (finish k - n)

private noncomputable def bump (n : ℕ) : ℝ :=
  open Classical in
  if h : ∃ k, n ∈ block k then tent h.choose n else 0

private lemma bump_eq {n k : ℕ} (h : n ∈ block k) : bump n = tent k n := by
  classical
  unfold bump
  rw [dif_pos ⟨k, h⟩]
  congr 2
  exact block_unique (Exists.choose_spec (⟨k, h⟩ : ∃ k, n ∈ block k)) h

private lemma bump_zero {n : ℕ} (h : ¬ ∃ k, n ∈ block k) : bump n = 0 := by
  classical
  simp [bump, h]

private lemma bump_pos_support {n : ℕ} (h : bump n ≠ 0) :
    ∃ k, start k < n ∧ n < finish k := by
  by_cases hex : ∃ k, n ∈ block k
  · obtain ⟨k, hk⟩ := hex
    rw [bump_eq hk] at h
    refine ⟨k, ?_⟩
    have ht : tent k n ≠ 0 := by exact_mod_cast h
    unfold tent at ht
    omega
  · exact (h (bump_zero hex)).elim

private lemma bump_zero_at_zero : bump 0 = 0 := by
  apply bump_zero
  rintro ⟨k, hk⟩
  have := (mem_Icc.mp hk).1
  have := start_pos k
  omega

private lemma bump_step (n : ℕ) : ‖bump (n+1) - bump n‖ ≤ 1 := by
  by_cases h : bump n ≠ 0 ∨ bump (n+1) ≠ 0
  · have hex : ∃ k, n ∈ block k ∧ n+1 ∈ block k := by
      rcases h with h | h
      · obtain ⟨k, hk, hk'⟩ := bump_pos_support h
        exact ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · obtain ⟨k, hk, hk'⟩ := bump_pos_support h
        exact ⟨k, mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨k, hk, hk'⟩ := hex
    rw [bump_eq hk, bump_eq hk', Real.norm_eq_abs, abs_le]
    have h1 : tent k (n+1) ≤ tent k n + 1 := by unfold tent; omega
    have h2 : tent k n ≤ tent k (n+1) + 1 := by unfold tent; omega
    exact ⟨by exact_mod_cast (show -(1 : ℤ) ≤ (tent k (n+1) : ℤ) - tent k n by omega),
      by exact_mod_cast (show (tent k (n+1) : ℤ) - tent k n ≤ 1 by omega)⟩
  · push Not at h
    simp [h.1, h.2]

private lemma tent_le_width (k n : ℕ) : tent k n ≤ width k := by
  unfold tent finish
  omega

private lemma width_as_rpow (k : ℕ) : (start k : ℝ) ^ c = width k := by
  simp only [start, width, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64),
    mul_comm (k:ℝ) c, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64), Real.rpow_natCast]
  have h : (64:ℝ) ^ c = 16 := by
    rw [show (64:ℝ) = 4 ^ (3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num [c, Real.rpow_natCast_mul, ← Real.rpow_natCast (4:ℝ) 2]
  rw [h]

private lemma bump_nonneg (n : ℕ) : 0 ≤ bump n := by
  by_cases h : ∃ k, n ∈ block k
  · obtain ⟨k, hk⟩ := h
    rw [bump_eq hk]
    positivity
  · rw [bump_zero h]

private lemma bump_le (n : ℕ) : bump n ≤ (n : ℝ) ^ c := by
  by_cases h : ∃ k, n ∈ block k
  · obtain ⟨k, hk⟩ := h
    rw [bump_eq hk]
    exact (by exact_mod_cast tent_le_width k n : (tent k n : ℝ) ≤ width k).trans
      (by rw [← width_as_rpow]; exact Real.rpow_le_rpow (by positivity)
           (by exact_mod_cast (mem_Icc.mp hk).1) (by norm_num))
  · rw [bump_zero h]
    positivity

private noncomputable def perturb (n : ℕ) : ℝ := bump n - bump (n-1)

private lemma perturb_bound (n : ℕ) : ‖perturb n‖ ≤ 1 := by
  cases n with
  | zero => simp [perturb]
  | succ n => simpa [perturb] using bump_step n

private lemma partialSum_eq_range (a : ℕ → ℝ) (x : ℝ) :
    partialSum a x = ∑ n ∈ range ⌊x⌋₊, a (n+1) := by
  rw [partialSum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private lemma partialSum_perturb (x : ℝ) : partialSum perturb x = bump ⌊x⌋₊ := by
  rw [partialSum_eq_range]
  simp only [perturb, Nat.add_sub_cancel]
  calc
    _ = -(∑ n ∈ range ⌊x⌋₊, (bump n - bump (n+1))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => (neg_sub _ _).symm)
    _ = _ := by rw [Finset.sum_range_sub', bump_zero_at_zero, zero_sub, neg_neg]

private lemma partialSum_perturb_le {x : ℝ} (hx : 0 ≤ x) :
    ‖partialSum perturb x‖ ≤ x ^ c := by
  rw [partialSum_perturb, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _)]
  exact (bump_le _).trans (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) (by norm_num))

private def peak (k : ℕ) : ℕ := start k + width k

private lemma bump_peak (k : ℕ) : bump (peak k) = width k := by
  have hk : peak k ∈ block k := by
    simp only [block, mem_Icc, peak, finish]
    omega
  rw [bump_eq hk]
  congr 1
  unfold tent peak finish
  omega

private lemma peak_tendsto : Tendsto (fun k : ℕ => (peak k : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ => (64 : ℝ)^k)
  · intro k
    simp only [peak, start, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    exact le_add_of_nonneg_right (by positivity)
  · exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private lemma peak_pos (k : ℕ) : (0 : ℝ) < peak k := by
  exact_mod_cast (start_pos k).trans_le (Nat.le_add_right (start k) (width k))

private lemma perturb_peak_lower (k : ℕ) :
    1/3 ≤ partialSum perturb (peak k : ℝ) / ((1/c)*(peak k : ℝ)^c) := by
  rw [partialSum_perturb, Nat.floor_natCast, bump_peak]
  have hcast : (peak k : ℝ) ≤ 2 * (start k : ℝ) := by
    exact_mod_cast (show peak k ≤ 2 * start k by
      have := width_le_start k
      unfold peak
      omega)
  have hr : (peak k : ℝ)^c ≤ 2 * (width k : ℝ) := calc
    _ ≤ (2 * (start k : ℝ))^c := Real.rpow_le_rpow (peak_pos k).le hcast (by norm_num)
    _ = (2:ℝ)^c * (width k : ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity), width_as_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hden : 0 < (1/c) * (peak k : ℝ)^c :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (peak_pos k) _)
  rw [le_div_iff₀ hden]
  norm_num [c]
  linarith

private noncomputable def weight (n : ℕ) : ℝ :=
  open Classical in
  if h : ∃ k, n ∈ block k then (1/32:ℝ) ^ h.choose else 0

private lemma weight_eq {n k : ℕ} (hk : n ∈ block k) : weight n = (1/32:ℝ) ^ k := by
  classical
  unfold weight
  rw [dif_pos ⟨k, hk⟩]
  congr 1
  exact block_unique (Exists.choose_spec (⟨k, hk⟩ : ∃ k, n ∈ block k)) hk

private lemma weight_zero {n : ℕ} (h : ¬ ∃ k, n ∈ block k) : weight n = 0 := by
  classical
  simp [weight, h]

private lemma summable_weight : Summable weight := by
  classical
  let ι := Σ k : ℕ, {n : ℕ // n ∈ block k}
  let index : ι → ℕ := fun z => z.2.val
  have hinj : Function.Injective index := by
    rintro ⟨i, n⟩ ⟨j, m⟩ h
    change n.val = m.val at h
    have hij := block_unique n.property (h ▸ m.property : n.val ∈ block j)
    subst j
    congr
    exact Subtype.ext h
  apply (hinj.summable_iff ?_).mp
  · change Summable (fun z : ι => weight z.2.val)
    simp_rw [weight_eq (Subtype.property _)]
    apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hg : Summable (fun k : ℕ => 3 * (1/2:ℝ)^k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    apply hg.of_nonneg_of_le (fun _ => by positivity)
    intro k
    have hcard : (#(block k) : ℝ) ≤ 3 * (width k : ℝ) := by
      exact_mod_cast (show #(block k) ≤ 3 * width k by
        have := width_pos k
        simp [block, Nat.card_Icc, finish]
        omega)
    calc
      _ ≤ (3 * (width k : ℝ)) * (1/32:ℝ)^k :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by simp only [width, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← mul_pow]; norm_num
  · intro n hn
    apply weight_zero
    rintro ⟨k, hk⟩
    exact hn ⟨⟨k, ⟨n, hk⟩⟩, rfl⟩

private lemma width_mul_start_rpow (k : ℕ) :
    (width k : ℝ) * (start k : ℝ)^(-(3/2):ℝ) = (1/32:ℝ)^k := by
  have h : (64:ℝ)^(-(3/2):ℝ) = 1/512 := by
    rw [show (64:ℝ) = 8 ^ (2:ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 8)]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  simp only [width, start, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.rpow_natCast (64:ℝ) k, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64),
    mul_comm (k:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64), Real.rpow_natCast, h,
    ← mul_pow]
  norm_num

private noncomputable def kernel (s : ℂ) (n : ℕ) : ℂ := (n : ℂ)^(-s)

-- adapted from `tail` in OeisA218585.conjecture_3.lean.
private lemma kernel_sub_bound {s : ℂ} (hs : 1/2 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖kernel s n - kernel s (n+1)‖ ≤ ‖s‖ * (n:ℝ)^(-(3/2):ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hder (x : ℝ) (hx : (n:ℝ) ≤ x) :
      HasDerivAt (fun y : ℝ => (y:ℂ)^(-s)) ((-s) * (x:ℂ)^(-s-1)) x :=
    hasDerivAt_ofReal_cpow_const (by linarith) hs0
  have hbound (x : ℝ) (hx : x ∈ Set.Ico (n:ℝ) ((n:ℝ)+1)) :
      ‖(-s) * (x:ℂ)^(-s-1)‖ ≤ ‖s‖ * (n:ℝ)^(-(3/2):ℝ) := by
    have hx1 : 1 ≤ x := hnr.trans hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by simp; linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by norm_num))
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x (hx : x ∈ Set.Icc (n:ℝ) ((n:ℝ)+1)) => (hder x hx.1).hasDerivWithinAt)
    hbound ((n:ℝ)+1) (Set.right_mem_Icc.mpr (by linarith))
  simpa [kernel, norm_sub_rev, add_comm] using he

private noncomputable def term (s : ℂ) (n : ℕ) : ℂ :=
  (bump (n+1) : ℂ) * (kernel s (n+1) - kernel s (n+2))

private lemma term_bound {s : ℂ} (hs : 1/2 ≤ s.re) (n : ℕ) :
    ‖term s n‖ ≤ ‖s‖ * weight (n+1) := by
  by_cases h : ∃ k, n+1 ∈ block k
  · obtain ⟨k, hk⟩ := h
    rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (bump_nonneg _), bump_eq hk, weight_eq hk, ← width_mul_start_rpow]
    have hn : (start k : ℝ) ≤ (↑(n+1) : ℝ) := by
      exact_mod_cast (mem_Icc.mp hk).1
    have hp : (0:ℝ) < start k := by exact_mod_cast start_pos k
    calc
      _ ≤ (width k : ℝ) * (‖s‖ * (↑(n+1) : ℝ)^(-(3/2):ℝ)) :=
        mul_le_mul (by exact_mod_cast tent_le_width k (n+1))
          (kernel_sub_bound hs (by omega : 1 ≤ n+1)) (norm_nonneg _) (by positivity)
      _ ≤ (width k : ℝ) * (‖s‖ * (start k : ℝ)^(-(3/2):ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hn (by norm_num))
            (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  · simp [term, bump_zero h, weight_zero h]

private noncomputable def error (s : ℂ) : ℂ := ∑' n, term s n

private lemma analytic_error {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ error s := by
  let U : Set ℂ := {z | 1/2 < z.re} ∩ {z | ‖z‖ < ‖s‖ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨hs, by dsimp; linarith⟩
  have hdiff : DifferentiableOn ℂ error U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (((summable_nat_add_iff 1).mpr summable_weight).mul_left (‖s‖+1)) ?_ hU ?_
    · intro n
      unfold term kernel
      fun_prop
    · intro n z hz
      exact (term_bound (le_of_lt hz.1) n).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hz.2) (by
          by_cases h : ∃ k, n+1 ∈ block k
          · obtain ⟨k,hk⟩ := h
            rw [weight_eq hk]
            positivity
          · rw [weight_zero h]))
  exact hdiff.analyticOnNhd hU s hsU

private lemma kernel_eq_div (s : ℂ) (n : ℕ) : kernel s n = 1 / (n:ℂ)^s := by
  simp [kernel, Complex.cpow_neg, one_div]

private lemma tendsto_boundary (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => kernel s (n+1) * (bump (n+1) : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : Tendsto (fun x : ℝ => x^(c-s.re)) atTop (𝓝 0) := by
    rw [show c-s.re = -(s.re-c) by ring]
    exact tendsto_rpow_neg_atTop (by norm_num [c]; linarith)
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun _ => norm_nonneg _) _ (hr.comp hn)
  intro n
  have hp : 0 < ((n+1:ℕ) : ℝ) := by positivity
  change ‖kernel s (n+1) * (bump (n+1) : ℂ)‖ ≤ ((n+1:ℕ):ℝ)^(c-s.re)
  rw [norm_mul, kernel, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Complex.neg_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg _),
    sub_eq_add_neg, add_comm c, Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (bump_le _) (by positivity)

private lemma hasSum_perturb {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (perturb (n+1) : ℂ) / ((n+1:ℕ):ℂ)^s) (error s) := by
  have hs' : 1/2 ≤ s.re := by linarith
  have hsum : Summable (term s) :=
    (((summable_nat_add_iff 1).mpr summable_weight).mul_left ‖s‖).of_norm_bounded
      (term_bound hs')
  have habs : Summable (fun n : ℕ => (perturb (n+1) : ℂ) / ((n+1:ℕ):ℂ)^s) := by
    have hp := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    apply hp.norm.of_norm_bounded
    intro n
    simp only [norm_div, Complex.norm_real, norm_one]
    exact div_le_div_of_nonneg_right (perturb_bound _) (norm_nonneg _)
  convert habs.hasSum using 1
  apply tendsto_nhds_unique ?_ habs.hasSum.tendsto_sum_nat
  have hparts (m : ℕ) :
      (∑ n ∈ range (m+1), (perturb (n+1) : ℂ) / ((n+1:ℕ):ℂ)^s) =
      (∑ n ∈ range m, term s n) + kernel s (m+1) * (bump (m+1) : ℂ) := by
    simp_rw [show ∀ n : ℕ, (perturb (n + 1) : ℂ) / ((n+1:ℕ):ℂ)^s =
        kernel s (n+1) • (perturb (n+1) : ℂ) by
      intro n
      simp [kernel_eq_div, smul_eq_mul, div_eq_mul_inv, mul_comm]]
    rw [Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel, smul_eq_mul]
    have htel (j : ℕ) :
        ∑ i ∈ range j, (perturb (i+1) : ℂ) = (bump j : ℂ) := by
      rw [← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (by
        have ht := partialSum_eq_range perturb (j:ℝ)
        rw [Nat.floor_natCast, partialSum_perturb, Nat.floor_natCast] at ht
        exact ht.symm)
    simp_rw [htel, term]
    have hneg :
        (∑ x ∈ range m, -((kernel s (x+1+1) - kernel s (x+1)) * (bump (x+1) : ℂ))) =
          ∑ x ∈ range m, (bump (x+1) : ℂ) * (kernel s (x+1) - kernel s (x+2)) := by
      apply Finset.sum_congr rfl
      intro x _
      have : x+1+1=x+2 := by omega
      rw [this]
      ring
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, hneg, add_comm]
  have htail := hsum.hasSum.tendsto_sum_nat.add (tendsto_boundary s hs)
  rw [add_zero] at htail
  rw [← tendsto_add_atTop_iff_nat 1]
  exact htail.congr (fun m => (hparts m).symm)

private noncomputable def base (n : ℕ) : ℝ := (n : ℝ)^(c-1)

private lemma base_bound (n : ℕ) : ‖base n‖ ≤ 1 := by
  cases n with
  | zero => simp [base, Real.zero_rpow (show c-1 ≠ 0 by norm_num)]
  | succ n =>
    rw [base, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    simpa using Real.rpow_le_rpow_of_exponent_le (x := ((n+1:ℕ):ℝ))
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) (show c-1 ≤ 0 by norm_num)

private lemma partialSum_base_nat_le (n : ℕ) :
    (∑ i ∈ range n, base (i+1)) ≤ (1/c) * (n:ℝ)^c := by
  cases n with
  | zero => simp [Real.zero_rpow (show c ≠ 0 by norm_num)]
  | succ m =>
    have ht : AntitoneOn (fun x : ℝ => x^(c-1)) (Set.Icc 1 (1+(m:ℝ))) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy (by norm_num)
    have hle := ht.sum_le_integral
    rw [integral_rpow (Or.inl (show -1 < c-1 by norm_num)),
      sub_add_cancel, Real.one_rpow] at hle
    rw [Finset.sum_range_succ']
    have he : (∑ x ∈ range m, base (x + 1 + 1)) =
        ∑ i ∈ range m, (1 + ((i+1:ℕ):ℝ))^(c-1) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [base, add_comm]
    rw [he]
    have hbase : base 1 = 1 := by simp [base]
    change _ + base 1 ≤ _
    rw [hbase]
    rw [Nat.cast_succ, add_comm (m:ℝ) 1]
    norm_num [c] at hle ⊢
    linarith

private lemma partialSum_base_le {x : ℝ} (hx : 0 ≤ x) :
    ‖partialSum base x‖ ≤ (1/c) * x^c := by
  rw [partialSum_eq_range, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
    (fun n (_ : n ∈ range ⌊x⌋₊) => show 0 ≤ base (n+1) from
      Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  refine (partialSum_base_nat_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) (by norm_num)

private noncomputable def shiftedZeta (s : ℂ) : ℂ := riemannZeta (s - ((c-1:ℝ):ℂ))

private lemma hasSum_base {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (base (n+1) : ℂ) / ((n+1:ℕ):ℂ)^s) (shiftedZeta s) := by
  have hs' : 1 < (s - ((c-1:ℝ):ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    norm_num [c]
    linarith
  rw [shiftedZeta, zeta_eq_tsum_one_div_nat_add_one_cpow hs']
  have h := ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs')).hasSum
  simp only [Nat.cast_add, Nat.cast_one] at h
  have he (n : ℕ) : (base (n+1) : ℂ) / ((n+1:ℕ):ℂ)^s =
      1 / (n+1:ℂ)^(s-((c-1:ℝ):ℂ)) := by
    simp only [base, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add]
    rw [Complex.cpow_sub _ _ (by exact_mod_cast (show n+1 ≠ 0 by omega)), div_div_eq_mul_div]
    simp
  simp_rw [he]
  exact h

private lemma meromorphic_zeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  classical
  rcases eq_or_ne s 1 with rfl | hs
  · let f : ℂ → ℂ := fun z => (z-1) * riemannZeta z
    let F : ℂ → ℂ := Function.update f 1 1
    have hF : AnalyticAt ℂ F 1 := by
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z ≠ 1 := hz
        have he : F =ᶠ[𝓝 z] f := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hz] with t ht
          exact Function.update_of_ne ht 1 f
        apply he.differentiableAt_iff.mpr
        exact (differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta hz')
      · exact continuousAt_update_same.mpr riemannZeta_residue_one
    have hden : AnalyticAt ℂ (fun z : ℂ => z-1) 1 := by fun_prop
    apply (hF.meromorphicAt.div hden.meromorphicAt).congr
    filter_upwards [self_mem_nhdsWithin] with z hz
    change F z / (z-1) = riemannZeta z
    have hz' : z ≠ 1 := hz
    rw [show F z = f z from Function.update_of_ne hz' 1 f]
    simp [f, mul_comm (z-1), sub_ne_zero.mpr hz']
  · exact (analyticOn_riemannZeta s hs).meromorphicAt

private lemma analytic_shifted {s : ℂ} (hs : s ≠ (c:ℂ)) : AnalyticAt ℂ shiftedZeta s := by
  have hn : s - ((c-1:ℝ):ℂ) ∈ ({1} : Set ℂ)ᶜ := by
    intro he
    apply hs
    have he' : s - ((c-1:ℝ):ℂ) = 1 := he
    rw [Complex.ofReal_sub, Complex.ofReal_one] at he'
    linear_combination he'
  exact (analyticOn_riemannZeta _ hn).comp (f := fun z : ℂ => z - ((c-1:ℝ):ℂ))
    (show AnalyticAt ℂ
    (fun z : ℂ => z - ((c-1:ℝ):ℂ)) s by fun_prop)

private lemma meromorphic_shifted (s : ℂ) : MeromorphicAt shiftedZeta s :=
  (meromorphic_zeta (s - ((c-1:ℝ):ℂ))).comp_analyticAt
    (g := fun z : ℂ => z - ((c-1:ℝ):ℂ)) (by fun_prop)

private lemma residue_shifted :
    Tendsto (fun s : ℂ => (s-(c:ℂ)) * shiftedZeta s) (𝓝[≠] (c:ℂ)) (𝓝 1) := by
  let f : ℂ → ℂ := fun s => s - ((c-1:ℝ):ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfc : f (c:ℂ) = 1 := by simp [f]
  have h : Tendsto f (𝓝[≠] (c:ℂ)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hfc]
      exact hf.continuousAt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun he => (show z ≠ (c:ℂ) from hz) (by
        have he' : f z = 1 := he
        rw [← hfc] at he'
        exact sub_left_injective he')
  refine (riemannZeta_residue_one.comp h).congr (fun z => ?_)
  have he : f z - 1 = z - (c:ℂ) := by simp [f]; ring
  change (f z - 1) * riemannZeta (f z) = (z-(c:ℂ))*shiftedZeta z
  rw [he]
  rfl

private noncomputable def coeff (n : ℕ) : ℝ := base n - perturb n
private noncomputable def continuation (s : ℂ) : ℂ := shiftedZeta s - error s

private lemma partialSum_coeff (x : ℝ) :
    partialSum coeff x = partialSum base x - partialSum perturb x := by
  simp only [partialSum, coeff, Finset.sum_sub_distrib]

private lemma coeff_bound (n : ℕ) : ‖coeff n‖ ≤ 2 := by
  calc
    _ ≤ ‖base n‖ + ‖perturb n‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (base_bound n) (perturb_bound n)
    _ = _ := by norm_num

private lemma coeff_no_limit :
    ¬ Tendsto (fun x : ℝ => partialSum coeff x / ((1/c)*x^c)) atTop (𝓝 1) := by
  intro h
  have hlarge : ∀ᶠ k : ℕ in atTop,
      3/4 < partialSum coeff (peak k : ℝ) / ((1/c)*(peak k : ℝ)^c) :=
    (h.comp peak_tendsto).eventually (lt_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hlarge.exists
  have hden : 0 < (1/c) * (peak k : ℝ)^c :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (peak_pos k) _)
  have hbase : partialSum base (peak k : ℝ) / ((1/c)*(peak k : ℝ)^c) ≤ 1 := by
    apply (div_le_one hden).mpr
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using partialSum_base_le (peak_pos k).le)
  have hb := perturb_peak_lower k
  rw [partialSum_coeff, sub_div] at hk
  linarith

private theorem counterexample : type_of% @OMA.S_mo_476403.main := by
  refine ⟨coeff, c, 1, continuation, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    one_ne_zero, ?_, coeff_no_limit⟩
  · exact IsBigO.of_bound 2 (Eventually.of_forall (fun n => by simpa using coeff_bound n))
  · intro ε hε
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he : 1 ≤ (n:ℝ)^ε := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn' hε.le
    rw [Real.norm_eq_abs ((n:ℝ)^ε), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact (coeff_bound n).trans (by linarith)
  · apply IsBigO.of_bound (1/c+1)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [Real.norm_eq_abs (x^c), abs_of_nonneg (Real.rpow_nonneg hx _), partialSum_coeff]
    calc
      _ ≤ ‖partialSum base x‖ + ‖partialSum perturb x‖ := norm_sub_le _ _
      _ ≤ (1/c)*x^c + x^c := add_le_add (partialSum_base_le hx) (partialSum_perturb_le hx)
      _ = _ := by ring
  · intro s hs
    simpa only [continuation, coeff, Complex.ofReal_sub, sub_div] using
      (hasSum_base hs).sub (hasSum_perturb hs)
  · intro s hs
    exact (meromorphic_shifted s).fun_sub
      (analytic_error (by norm_num [c] at hs; linarith)).meromorphicAt
  · intro s hs hne
    exact (analytic_shifted hne).sub (analytic_error (by norm_num [c] at hs; linarith))
  · have hz : Tendsto (fun s : ℂ => (s-(c:ℂ)) * error s)
        (𝓝[≠] (c:ℂ)) (𝓝 0) := by
      have he : AnalyticAt ℂ error (c:ℂ) := analytic_error (by norm_num [c])
      have hh : ContinuousAt (fun s : ℂ => (s-(c:ℂ)) * error s) (c:ℂ) :=
        (continuousAt_id.sub continuousAt_const).mul he.continuousAt
      simpa using hh.mono_left nhdsWithin_le_nhds
    simpa only [continuation, mul_sub, sub_zero, Complex.ofReal_one] using residue_shifted.sub hz

end OMA.S_mo_476403

theorem OMA.solution : type_of% @OMA.S_mo_476403.main :=
  OMA.S_mo_476403.counterexample
