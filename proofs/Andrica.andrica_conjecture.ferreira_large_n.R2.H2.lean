import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R2
import Mathlib

/-!
For each exponent at least two, the interval contains at most one power with that
exponent. The number of possible exponents and the weight of each power are both
bounded by logarithms of the upper endpoint.
-/

open Filter Finset
open ArithmeticFunction
open scoped Asymptotics

private theorem short_interval_lt_pow {p a b e : ℕ}
    (he : 2 ≤ e) (ha : p < a ^ e) (hab : a < b) :
    p + 2 * p.sqrt < b ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = d + 2 := ⟨e - 2, by omega⟩
  have ha₁ : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    subst a
    simp [pow_succ] at ha
  have hsqrt : p.sqrt ≤ a ^ (d + 1) := by
    apply (Nat.sqrt_lt'.mpr ?_).le
    rw [← pow_mul]
    exact ha.trans_le (Nat.pow_le_pow_right ha₁ (by omega))
  have hstep : a ^ (d + 2) + 2 * a ^ (d + 1) ≤ (a + 1) ^ (d + 2) := calc
    _ ≤ a ^ (d + 2) + 2 * a ^ (d + 1) + a ^ d := Nat.le_add_right _ _
    _ = a ^ d * (a + 1) ^ 2 := by rw [pow_add a d 2, pow_succ a d]; ring
    _ ≤ (a + 1) ^ d * (a + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ a) d)
    _ = _ := (pow_add _ _ _).symm
  calc
    p + 2 * p.sqrt < a ^ (d + 2) + 2 * a ^ (d + 1) := by omega
    _ ≤ (a + 1) ^ (d + 2) := hstep
    _ ≤ b ^ (d + 2) := Nat.pow_le_pow_left hab _

private theorem pow_eq_of_mem_short_interval {p a b e : ℕ} (he : 2 ≤ e)
    (ha : a ^ e ∈ Ioc p (p + 2 * p.sqrt)) (hb : b ^ e ∈ Ioc p (p + 2 * p.sqrt)) :
    a ^ e = b ^ e := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact ((short_interval_lt_pow he (mem_Ioc.mp ha).1 hab).not_ge (mem_Ioc.mp hb).2).elim
  · rfl
  · exact ((short_interval_lt_pow he (mem_Ioc.mp hb).1 hba).not_ge (mem_Ioc.mp ha).2).elim

private theorem short_interval_mangoldt_le {p : ℕ} (hp : 0 < p) :
    (∑ k ∈ Ioc p (p + 2 * p.sqrt) with ¬ k.Prime, vonMangoldt k)
      ≤ Real.log (3 * (p : ℝ)) ^ 2 / Real.log 2 := by
  let candidates := (Ioc p (p + 2 * p.sqrt)).filter fun k => ¬ k.Prime
  let powers := candidates.filter IsPrimePow
  let exponents := Ioc 0 (Nat.log 2 (3 * p))
  have hinterval (k : powers) : k.val ∈ Ioc p (p + 2 * p.sqrt) :=
    (mem_filter.mp (mem_filter.mp k.property).1).1
  have hupper (k : powers) : k.val ≤ 3 * p := by
    have := (mem_Ioc.mp (hinterval k)).2
    have := Nat.sqrt_le_self p
    omega
  have hrepr (k : powers) :
      ∃ e ∈ exponents, 2 ≤ e ∧ k.val = k.val.minFac ^ e := by
    have hk := mem_filter.mp k.property
    obtain ⟨e, hlog, hpos, hpow⟩ := (isPrimePow_nat_iff_bounded_log_minFac _).mp hk.2
    refine ⟨e, mem_Ioc.mpr ⟨hpos, hlog.trans (Nat.log_mono_right (hupper k))⟩, ?_, hpow⟩
    by_contra! h
    have he : e = 1 := by omega
    have hbase : k.val = k.val.minFac := by simpa [he] using hpow
    exact (mem_filter.mp hk.1).2 (hbase.symm ▸ Nat.minFac_prime hk.2.ne_one)
  choose e he he₂ hpow using hrepr
  let exponent (k : powers) : exponents := ⟨e k, he k⟩
  have hinj : Function.Injective exponent := by
    intro a b hab
    have heq : e a = e b := congrArg Subtype.val hab
    have ha := hinterval a
    have hb := hinterval b
    rw [hpow a] at ha
    rw [hpow b, ← heq] at hb
    apply Subtype.ext
    calc
      a.val = a.val.minFac ^ e a := hpow a
      _ = b.val.minFac ^ e a := pow_eq_of_mem_short_interval (he₂ a) ha hb
      _ = b.val := by rw [heq, ← hpow b]
  have hcard : powers.card ≤ Nat.log 2 (3 * p) := by
    simpa [exponents] using card_le_card_of_injective hinj
  have hlog_nonneg : 0 ≤ Real.log (3 * (p : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * p by omega))
  have hlog_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_le : (2 : ℝ) ^ Nat.log 2 (3 * p) ≤ 3 * (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 3 * p ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow] at hlog
  change (∑ k ∈ candidates, vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ powers, vonMangoldt k := by
      symm
      refine sum_subset (filter_subset _ _) fun k hk hnot => ?_
      exact vonMangoldt_eq_zero_iff.mpr fun h => hnot (mem_filter.mpr ⟨hk, h⟩)
    _ ≤ ∑ _k ∈ powers, Real.log (3 * (p : ℝ)) := by
      refine sum_le_sum fun k hk => vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast (Nat.zero_le p).trans_lt (mem_Ioc.mp (hinterval ⟨k, hk⟩)).1
      · exact_mod_cast hupper ⟨k, hk⟩
    _ = (powers.card : ℝ) * Real.log (3 * (p : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.log 2 (3 * p) : ℝ) * Real.log (3 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nonneg
    _ ≤ _ := (le_div_iff₀ hlog_two).mpr <| by
      nlinarith only [mul_le_mul_of_nonneg_right hlog hlog_nonneg]

private theorem log_sq_div_log_two_le_sqrt_eventually :
    ∀ᶠ x : ℝ in atTop, Real.log (3 * x) ^ 2 / Real.log 2 ≤ Real.sqrt x / 2 := by
  have hlog_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : (fun x : ℝ => Real.log x ^ 2) =o[atTop] Real.sqrt := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 2 (by norm_num)
  have hscale : 0 < Real.log 2 / 8 := div_pos hlog_two (by norm_num)
  filter_upwards [eventually_ge_atTop (3 : ℝ), Asymptotics.isLittleO_iff.mp hsmall hscale]
    with x hx h
  change ‖Real.log x ^ 2‖ ≤ (Real.log 2 / 8) * ‖Real.sqrt x‖ at h
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  have hxpos : 0 < x := by linarith
  have hlog_le : Real.log (3 * x) ≤ 2 * Real.log x := calc
    _ ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) (by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hx hxpos.le)
    _ = _ := by simp [Real.log_pow]
  have hlog_nonneg : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  apply (div_le_iff₀ hlog_two).mpr
  calc
    Real.log (3 * x) ^ 2 ≤ (2 * Real.log x) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith only [h]

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2 := by
  have ht : Tendsto (fun n : ℕ => (n.nth Nat.Prime : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  unfold OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2.H2
  filter_upwards [ht.eventually log_sq_div_log_two_le_sqrt_eventually] with n hn
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  exact (short_interval_mangoldt_le hp.pos).trans hn
