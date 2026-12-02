import OMAStatements.S_mo_295376

open Complex Filter Finset Topology
open OMA.S_mo_295376

namespace OMA.Mo295376

/-- Shift the evaluation point by one on the first part of each geometric block. -/
private def inShiftedBlock (n : ℕ) : Prop :=
  ∃ m : ℕ, 4 ^ m ≤ n ∧ n < 2 * 4 ^ m

private noncomputable def shift (n : ℕ) : ℕ := by
  classical
  exact if inShiftedBlock n then 1 else 0

private lemma shift_zero : shift 0 = 0 := by
  have h : ¬ inShiftedBlock 0 := by
    rintro ⟨m, hm, _⟩
    have : 0 < (4 : ℕ) ^ m := by positivity
    omega
  simp [shift, h]

private lemma inShiftedBlock_iff {n m : ℕ} (h₁ : 4 ^ m ≤ n) (h₂ : n < 4 ^ (m + 1)) :
    inShiftedBlock n ↔ n < 2 * 4 ^ m := by
  refine ⟨?_, fun h => ⟨m, h₁, h⟩⟩
  rintro ⟨j, hj₁, hj₂⟩
  rcases lt_trichotomy j m with hj | rfl | hj
  · have hb : 4 ^ (j + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hb
    omega
  · exact hj₂
  · have hb : 4 ^ (m + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma sum_block (a : ℕ → ℂ) (m : ℕ) :
    (∑ n ∈ Ico (4 ^ m) (4 ^ (m + 1)), (a (n + shift n) - a n)) =
      a (2 * 4 ^ m) - a (4 ^ m) := by
  classical
  have hlo : 4 ^ m < 2 * 4 ^ m := by
    have : 0 < (4 : ℕ) ^ m := by positivity
    omega
  have hhi : 2 * 4 ^ m ≤ 4 ^ (m + 1) := by rw [pow_succ]; omega
  rw [← sum_Ico_consecutive _ hlo.le hhi]
  have hshift : ∀ n ∈ Ico (4 ^ m) (2 * 4 ^ m), shift n = 1 := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
    simp [shift, inShiftedBlock_iff hn₁ (hn₂.trans_le hhi), hn₂]
  have hstay : ∀ n ∈ Ico (2 * 4 ^ m) (4 ^ (m + 1)), shift n = 0 := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
    simp [shift, inShiftedBlock_iff (hlo.le.trans hn₁) hn₂, not_lt_of_ge hn₁]
  have hfirst :
      (∑ n ∈ Ico (4 ^ m) (2 * 4 ^ m), (a (n + shift n) - a n)) =
        ∑ n ∈ Ico (4 ^ m) (2 * 4 ^ m), (a (n + 1) - a n) := by
    exact sum_congr rfl (fun n hn => by rw [hshift n hn])
  have hsecond : (∑ n ∈ Ico (2 * 4 ^ m) (4 ^ (m + 1)), (a (n + shift n) - a n)) = 0 := by
    calc
      _ = ∑ _n ∈ Ico (2 * 4 ^ m) (4 ^ (m + 1)), (0 : ℂ) :=
        sum_congr rfl (fun n hn => by simp [hstay n hn])
      _ = 0 := sum_const_zero
  rw [hfirst, hsecond, add_zero, sum_sub_distrib, sum_Ico_add',
    ← sum_Ico_sub_bot a (show 4 ^ m < 2 * 4 ^ m + 1 by omega),
    ← sum_Ico_succ_sub_top a hlo.le]
  abel

private lemma sum_blocks (a : ℕ → ℂ) (M : ℕ) :
    (∑ n ∈ range (4 ^ M), (a (n + shift n) - a n)) =
      ∑ m ∈ range M, (a (2 * 4 ^ m) - a (4 ^ m)) := by
  induction M with
  | zero => simp [shift_zero]
  | succ M ih =>
    have hle : (4 : ℕ) ^ M ≤ 4 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.Ico_zero_eq_range, ← sum_Ico_consecutive _ (Nat.zero_le (4 ^ M)) hle,
      Nat.Ico_zero_eq_range, ih, sum_block, sum_range_succ]

private noncomputable def delta (n : ℕ) (_ : Fin 1) : ℂ := (shift n : ℂ)

private noncomputable def term (s : ℂ) (n : ℕ) : ℂ := 1 / (n : ℂ) ^ s

private noncomputable def q (s : ℂ) : ℂ := exp (-(Real.log 2 : ℂ) * s)

private lemma term_pow_two (s : ℂ) (r : ℕ) : term s (2 ^ r) = q s ^ r := by
  have hpos : 0 < (2 : ℝ) ^ r := by positivity
  have hcast : ((2 ^ r : ℕ) : ℂ) = (((2 : ℝ) ^ r : ℝ) : ℂ) := by norm_num
  rw [term, hcast, one_div, ← cpow_neg, cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'),
    ← ofReal_log hpos.le, Real.log_pow, ofReal_mul, ofReal_natCast, q, ← exp_nat_mul]
  congr 1
  ring

private lemma q_norm_lt_one {s : ℂ} (hs : 1 < s.re) : ‖q s‖ < 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [q, norm_exp, Real.exp_lt_one_iff]
  simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_mul, sub_zero]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hlog) (by linarith)

/-- The block endpoint contributions form a geometric series with ratio `q s ^ 2`. -/
private lemma series_identity {s : ℂ} (hs : 1 < s.re) :
    (1 + q s) * (Z 1 delta s - riemannZeta s) = -1 := by
  classical
  let a := term s
  let b (n : ℕ) := a (n + shift n) - a n
  have ha : Summable a := Complex.summable_one_div_nat_cpow.mpr hs
  have ha' : Summable (fun n => a (n + 1)) := (summable_nat_add_iff 1).mpr ha
  have hb : Summable b := by
    refine ((ha'.sub ha).indicator {n | inShiftedBlock n}).congr ?_
    intro n
    by_cases hn : inShiftedBlock n
    · simp [Set.indicator_of_mem, show n ∈ {n | inShiftedBlock n} from hn, b, shift, hn]
    · simp [Set.indicator_of_notMem, show n ∉ {n | inShiftedBlock n} from hn, b, shift, hn]
  have hb0 : b 0 = 0 := by simp [b, shift_zero]
  have hsum : (∑' n, b n) = Z 1 delta s - riemannZeta s := by
    have hb' : Summable (fun n => b (n + 1)) := (summable_nat_add_iff 1).mpr hb
    have hg : Summable (fun n => a (n + 1 + shift (n + 1))) := by
      refine (hb'.add ha').congr ?_
      intro n
      simp [b]
    rw [hb.tsum_eq_zero_add, hb0, zero_add]
    change (∑' n, (a (n + 1 + shift (n + 1)) - a (n + 1))) = _
    rw [hg.tsum_sub ha', zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp [a, term, Z, Pval, delta, Nat.cast_add]
  have hq : ‖q s ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (q_norm_lt_one hs) (by decide)
  have heq (M : ℕ) :
      (∑ n ∈ range (4 ^ M), b n) = ∑ m ∈ range M, (q s - 1) * (q s ^ 2) ^ m := by
    rw [sum_blocks a M]
    apply sum_congr rfl
    intro m _
    have hl : (4 : ℕ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; rfl
    have hu : 2 * (4 : ℕ) ^ m = 2 ^ (2 * m + 1) := by rw [hl, pow_succ, mul_comm]
    change term s (2 * 4 ^ m) - term s (4 ^ m) = _
    rw [hu, hl, term_pow_two, term_pow_two, pow_succ, pow_mul]
    ring
  have htop : Tendsto (fun M : ℕ => (4 : ℕ) ^ M) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_pow_self (by decide : 1 < 4)).le) tendsto_id
  have hlim := hb.hasSum.tendsto_sum_nat.comp htop
  have hgeom := ((hasSum_geometric_of_norm_lt_one hq).mul_left (q s - 1)).tendsto_sum_nat
  have heval : (∑' n, b n) = (q s - 1) * (1 - q s ^ 2)⁻¹ := by
    apply tendsto_nhds_unique hlim
    exact hgeom.congr (fun M => (heq M).symm)
  have hne : 1 - q s ^ 2 ≠ 0 := by
    intro h
    have h' : q s ^ 2 = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hq
    exact (lt_irrefl _ hq)
  rw [← hsum, heval]
  calc
    (1 + q s) * ((q s - 1) * (1 - q s ^ 2)⁻¹) =
        -(1 - q s ^ 2) * (1 - q s ^ 2)⁻¹ := by ring
    _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hne]

private lemma no_continuation (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (poleSet 1)ᶜ)
    (hagree : ∀ s : ℂ, 1 < s.re → F s = Z 1 delta s) : False := by
  let U : Set ℂ := {s | 0 < s.im}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_im
  have hsub : U ⊆ (poleSet 1)ᶜ := by
    intro s hs
    rintro ⟨j, _, rfl⟩
    change 0 < ((j : ℂ) / (↑(1 : ℕ) : ℂ)).im at hs
    simp at hs
  have hz : DifferentiableOn ℂ riemannZeta U := by
    intro s hs
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    rintro rfl
    simp [U] at hs
  have hq : Differentiable ℂ q := ((differentiable_const _).mul differentiable_id).cexp
  have hden : DifferentiableOn ℂ (fun s => 1 + q s) U :=
    (differentiableOn_const (c := (1 : ℂ))).add hq.differentiableOn
  let G (s : ℂ) := (1 + q s) * (F s - riemannZeta s)
  have hG : AnalyticOnNhd ℂ G U :=
    (hden.mul ((hF.mono hsub).sub hz)).analyticOnNhd hU
  have hanchor : (2 + I : ℂ) ∈ U := by simp [U]
  have hright : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hev : G =ᶠ[𝓝 (2 + I)] fun _ => -1 := by
    filter_upwards [hright.eventually_mem (by norm_num : (2 + I : ℂ) ∈ {s : ℂ | 1 < s.re})]
      with s hs
    change 1 < s.re at hs
    simpa only [G, hagree s hs] using series_identity hs
  have hevery := hG.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected hanchor hev
  let p : ℂ := (↑(Real.pi / Real.log 2) : ℂ) * I
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : p ∈ U := by
    change 0 < ((↑(Real.pi / Real.log 2) : ℂ) * I).im
    simpa only [mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, mul_zero, add_zero]
      using div_pos Real.pi_pos hlog
  have hqp : q p = -1 := by
    have hlogne : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hlog.ne'
    have harg : -(Real.log 2 : ℂ) * p = -((Real.pi : ℂ) * I) := by
      change -(Real.log 2 : ℂ) * ((↑(Real.pi / Real.log 2) : ℂ) * I) = _
      rw [ofReal_div]
      field_simp [hlogne]
    rw [q, harg, exp_neg, exp_pi_mul_I]
    simp
  have hbad := hevery hp
  change (1 + q p) * (F p - riemannZeta p) = -1 at hbad
  rw [hqp, add_neg_cancel, zero_mul] at hbad
  exact (by norm_num : (0 : ℂ) ≠ -1) hbad

end OMA.Mo295376

open OMA.Mo295376 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295376.main) := by
  classical
  intro h
  have hreal (n : ℕ) (i : ℕ) :
      ((∏ j, (Polynomial.X + Polynomial.C (delta n j))).coeff i).im = 0 := by
    rcases i with _ | _ | i
    · simp [delta]
    · simp [delta]
    · simp [delta, Polynomial.coeff_X]
  have hpos (n : ℕ) (j : Fin 1) : -1 < (delta n j).re := by
    simp only [delta, natCast_re]
    exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have hbounded : ∃ M : ℝ, 0 < M ∧ ∀ n j, ‖delta n j‖ < M := by
    refine ⟨2, by norm_num, ?_⟩
    intro n j
    by_cases hn : inShiftedBlock n <;> norm_num [delta, shift, hn]
  obtain ⟨_, F, hF, hagree⟩ := h 1 le_rfl delta hreal hpos hbounded
  exact no_continuation F hF (by simpa using hagree)
