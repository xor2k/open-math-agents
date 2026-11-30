import OMAStatements.S_mo_472616
import Mathlib

namespace OMA.P_mo_472616

open OMA.S_mo_472616 Finset MeasureTheory Set

lemma poch_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < poch q n := ascPochhammer_pos n q hq

lemma poch_succ (q : ℝ) (n : ℕ) : poch q (n + 1) = poch q n * (q + n) :=
  ascPochhammer_succ_eval n q

lemma poch_one (n : ℕ) : poch 1 n = (Nat.factorial n : ℝ) := ascPochhammer_eval_one ℝ n

/-- The ratio of two rising factorials grows slower than any geometric sequence of ratio above 1. -/
lemma pochBound {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 1 < r) :
    ∃ C : ℝ, ∀ N : ℕ, poch a N / poch c N ≤ C * r ^ N := by
  obtain ⟨i0, hi0⟩ := exists_nat_ge (a / (r - 1))
  set q : ℕ → ℝ := fun N => poch a N / poch c N / r ^ N with hqdef
  have hq0 : ∀ N, 0 ≤ q N := fun N =>
    div_nonneg (div_nonneg (poch_pos ha N).le (poch_pos hc N).le) (pow_pos (by linarith) N).le
  set M := ∑ j ∈ range (i0 + 1), q j
  have hle : ∀ j, j ≤ i0 → q j ≤ M := fun j hj =>
    single_le_sum (fun i _ => hq0 i) (mem_range.mpr (by omega))
  have key : ∀ N, q N ≤ M := by
    intro N
    induction N with
    | zero => exact hle 0 (Nat.zero_le _)
    | succ N ih =>
      by_cases hN : N + 1 ≤ i0
      · exact hle _ hN
      · have hN' : (i0 : ℝ) ≤ N := by exact_mod_cast (show i0 ≤ N by omega)
        have hr0 : 0 < r := by linarith
        have haN : a ≤ (r - 1) * N := by
          have := (div_le_iff₀ (by linarith : (0:ℝ) < r - 1)).mp (hi0.trans hN')
          linarith
        have hcN : 0 < c + N := by positivity
        have hpa := poch_pos ha N
        have hpc := poch_pos hc N
        have e : q (N + 1) = q N * ((a + N) / (r * (c + N))) := by
          simp only [hqdef, poch_succ, pow_succ]
          field_simp
        rw [e]
        have hfr : (a + N) / (r * (c + N)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        calc q N * ((a + N) / (r * (c + N))) ≤ q N * 1 :=
              mul_le_mul_of_nonneg_left hfr (hq0 N)
          _ ≤ M := by rw [mul_one]; exact ih
  refine ⟨M, fun N => ?_⟩
  have hrN : 0 < r ^ N := pow_pos (by linarith) N
  have := key N
  simp only [hqdef] at this
  rwa [div_le_iff₀ hrN] at this

/-- The coefficient of `u^m v^n` in the expansion of `1F1(a;c;u+v)`. -/
noncomputable def coefP (a c : ℝ) (p : ℕ × ℕ) : ℝ :=
  poch a (p.1 + p.2) / (poch c (p.1 + p.2) * (Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))

lemma coefP_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (p : ℕ × ℕ) : 0 ≤ coefP a c p := by
  unfold coefP
  have := poch_pos ha (p.1 + p.2)
  have := poch_pos hc (p.1 + p.2)
  positivity

lemma summ_pt {a c u v : ℝ} (ha : 0 < a) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Summable fun p : ℕ × ℕ => coefP a c p * u ^ p.1 * v ^ p.2 := by
  obtain ⟨C, hC⟩ := pochBound ha hc (by norm_num : (1:ℝ) < 2)
  have hs : Summable fun p : ℕ × ℕ =>
      C * ((2 * u) ^ p.1 / (Nat.factorial p.1 : ℝ) * ((2 * v) ^ p.2 / (Nat.factorial p.2 : ℝ))) :=
    ((Real.summable_pow_div_factorial (2 * u)).mul_of_nonneg
      (Real.summable_pow_div_factorial (2 * v)) (fun n => by positivity)
      (fun n => by positivity)).mul_left C
  refine hs.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · have := coefP_nonneg ha hc p
    positivity
  · obtain ⟨m, n⟩ := p
    have h1 := hC (m + n)
    have e1 : coefP a c (m, n) * u ^ m * v ^ n =
        poch a (m + n) / poch c (m + n) * (u ^ m / (Nat.factorial m : ℝ) *
          (v ^ n / (Nat.factorial n : ℝ))) := by
      simp only [coefP]
      field_simp
    have e2 : C * ((2 * u) ^ m / (Nat.factorial m : ℝ) * ((2 * v) ^ n / (Nat.factorial n : ℝ))) =
        C * 2 ^ (m + n) * (u ^ m / (Nat.factorial m : ℝ) * (v ^ n / (Nat.factorial n : ℝ))) := by
      rw [mul_pow, mul_pow, pow_add]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma summ_phi {a b c x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) :
    Summable fun p : ℕ × ℕ => coefP a c p * x ^ p.1 * y ^ p.2 * poch b p.1 := by
  set r : ℝ := 2 / (1 + x) with hrdef
  have hr : 1 < r := by rw [hrdef, lt_div_iff₀ (by linarith)]; linarith
  have hr0 : 0 < r := by linarith
  have hrx : r * r * x < 1 := by
    rw [hrdef]
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith [sq_nonneg (1 - x)]
  obtain ⟨C1, hC1⟩ := pochBound ha hc hr
  obtain ⟨C2, hC2⟩ := pochBound hb (by norm_num : (0:ℝ) < 1) hr
  have hs : Summable fun p : ℕ × ℕ =>
      C1 * C2 * ((r * r * x) ^ p.1 * ((r * y) ^ p.2 / (Nat.factorial p.2 : ℝ))) :=
    ((summable_geometric_of_lt_one (by positivity) hrx).mul_of_nonneg
      (Real.summable_pow_div_factorial (r * y)) (fun n => by positivity)
      (fun n => by positivity)).mul_left (C1 * C2)
  refine hs.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · have := coefP_nonneg ha hc p
    have := poch_pos hb p.1
    positivity
  · obtain ⟨m, n⟩ := p
    have h1 := hC1 (m + n)
    have h2 := hC2 m
    rw [poch_one] at h2
    have hpa := poch_pos ha (m + n)
    have hpc := poch_pos hc (m + n)
    have hpb := poch_pos hb m
    have e1 : coefP a c (m, n) * x ^ m * y ^ n * poch b m =
        poch a (m + n) / poch c (m + n) * (poch b m / (Nat.factorial m : ℝ)) *
          (x ^ m * (y ^ n / (Nat.factorial n : ℝ))) := by
      simp only [coefP]
      field_simp
    have e2 : C1 * C2 * ((r * r * x) ^ m * ((r * y) ^ n / (Nat.factorial n : ℝ))) =
        (C1 * r ^ (m + n)) * (C2 * r ^ m) * (x ^ m * (y ^ n / (Nat.factorial n : ℝ))) := by
      rw [mul_pow, mul_pow, mul_pow, pow_add]
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul h1 h2 (by positivity) ((div_nonneg hpa.le hpc.le).trans h1)

lemma tsum_antidiag (h : ℕ × ℕ → ℝ) (hs : Summable h) :
    ∑' p, h p = ∑' n, ∑ kl ∈ antidiagonal n, h kl := by
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq h]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hs).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

lemma hyp_expand {a c u v : ℝ} (ha : 0 < a) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    hyp1F1 a c (u + v) = ∑' p : ℕ × ℕ, coefP a c p * u ^ p.1 * v ^ p.2 := by
  rw [tsum_antidiag _ (summ_pt ha hc hu hv), hyp1F1]
  congr 1
  ext N
  rw [(Commute.all u v).add_pow', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  obtain ⟨k, l⟩ := kl
  simp only at hkl
  subst hkl
  have hf := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at hf
  have hf' : ((k + l).choose k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial l : ℝ) =
      (Nat.factorial (k + l) : ℝ) := by exact_mod_cast hf
  simp only [coefP, nsmul_eq_mul]
  have := poch_pos hc (k + l)
  have hch : ((k + l).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right k l)).ne'
  rw [← hf']
  field_simp

lemma gamma_add_nat {b : ℝ} (hb : 0 < b) (m : ℕ) : Real.Gamma (b + m) = Real.Gamma b * poch b m := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    rw [poch_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    ring

end OMA.P_mo_472616

open OMA.P_mo_472616 OMA.S_mo_472616 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_472616.main := by
  intro a b c x y ha hb hc hx hx1 hy
  set G : ℕ × ℕ → ℝ → ℝ := fun p s =>
    coefP a c p * x ^ p.1 * y ^ p.2 * (Real.exp (-s) * s ^ ((b + p.1) - 1)) with hG
  have hint : ∀ p, Integrable (G p) (volume.restrict (Ioi 0)) := fun p =>
    (Real.GammaIntegral_convergent (by positivity : 0 < b + p.1)).const_mul _
  have hval : ∀ p, ∫ s in Ioi (0:ℝ), G p s = coefP a c p * x ^ p.1 * y ^ p.2 * Real.Gamma (b + p.1) := by
    intro p
    rw [hG, integral_const_mul, Real.Gamma_eq_integral (by positivity)]
  have hnorm : ∀ p, ∫ s in Ioi (0:ℝ), ‖G p s‖ = ∫ s in Ioi (0:ℝ), G p s := by
    intro p
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0:ℝ) < s := hs
    have := coefP_nonneg ha hc p
    have : 0 ≤ s ^ ((b + p.1) - 1) := Real.rpow_nonneg hs'.le _
    simp only [hG]
    exact Real.norm_of_nonneg (by positivity)
  have hsumΦ := summ_phi ha hb hc hx hx1 hy
  have hsum : Summable fun p => ∫ s in Ioi (0:ℝ), ‖G p s‖ := by
    simp_rw [hnorm, hval, gamma_add_nat hb]
    have := hsumΦ.mul_left (Real.Gamma b)
    refine this.congr fun p => ?_
    ring
  have hpt : EqOn (fun s => s ^ (b - 1) * Real.exp (-s) * hyp1F1 a c (x * s + y))
      (fun s => ∑' p, G p s) (Ioi 0) := by
    intro s hs
    have hs' : (0:ℝ) < s := hs
    simp only
    rw [hyp_expand ha hc (by positivity) hy.le, ← tsum_mul_left]
    congr 1
    ext p
    simp only [hG]
    rw [show b + (p.1 : ℝ) - 1 = (b - 1) + p.1 by ring, Real.rpow_add_natCast hs'.ne', mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval, gamma_add_nat hb]
  rw [humbertPhi1, ← tsum_mul_left]
  have hg : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  congr 1
  ext p
  simp only [coefP]
  field_simp
