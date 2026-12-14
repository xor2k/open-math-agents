import OMAStatements.S_mo_391092
import Mathlib.Tactic

namespace OMA.S_mo_391092.Proof

lemma part1 (p m : Nat) (χ : ℤ → ℤ)
    (hmul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hneg : χ (-1) = -1)
    (hm : χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) :
    χ (-((p * m * m : Nat) : ℤ)) = -χ (p : ℤ) := by
  have heq : -((p * m * m : Nat) : ℤ) = (-1 : ℤ) * ((p : ℤ) * ((m : ℤ) * (m : ℤ))) := by
    push_cast
    ring
  rw [heq, hmul, hmul, hmul, hneg]
  rcases hm with hm | hm <;> rw [hm] <;> ring

lemma part2 (p h D : Nat) (a b : ℤ)
    (hp : Nat.Prime p) (hh : 1 ≤ h) (hD : 1 ≤ D)
    (heq : a * a + (D : ℤ) * (b * b) = 4 * ((p ^ h : Nat) : ℤ))
    (hndvd : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    b ≠ 0 ∧ D ≤ 4 * p ^ h ∧
      (4 < D → Real.log ((D : ℝ) / 4) / Real.log (p : ℝ) ≤ (h : ℝ)) := by
  have hb : b ≠ 0 := by
    intro hz
    subst b
    simp only [mul_zero, add_zero] at heq
    have hd : (p : ℤ) ∣ ((p ^ h : Nat) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))
    have ha : (p : ℤ) ∣ a * a := heq.symm ▸ dvd_mul_of_dvd_right hd 4
    exact hndvd ⟨((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ha).elim id id, dvd_zero _⟩
  have hbb : (1 : ℤ) ≤ b * b := by
    have : 0 < b * b := mul_self_pos.mpr hb
    omega
  have hD_z : (D : ℤ) ≤ 4 * ((p ^ h : Nat) : ℤ) := by
    rw [← heq]
    exact le_add_of_nonneg_of_le (mul_self_nonneg a)
      (le_mul_of_one_le_right (Int.natCast_nonneg D) hbb)
  have hle : D ≤ 4 * p ^ h := by exact_mod_cast hD_z
  refine ⟨hb, hle, fun _ => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hd : (D : ℝ) / 4 ≤ (p : ℝ) ^ h := by
    have : (D : ℝ) ≤ 4 * (p : ℝ) ^ h := by exact_mod_cast hle
    linarith
  have hpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  apply (div_le_iff₀ (Real.log_pos hp1)).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hd

lemma threshold {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, Real.exp 1 < B ∧ ∀ D : ℝ, B ≤ D →
      0 < Real.log D ∧ T ≤ Real.log (Real.log D) := by
  refine ⟨Real.exp (Real.exp T), Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr hT), ?_⟩
  intro D hD
  have hl := Real.log_le_log (Real.exp_pos _) hD
  rw [Real.log_exp] at hl
  refine ⟨(Real.exp_pos _).trans_le hl, ?_⟩
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hl

lemma part3 (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ B : ℝ, Real.exp 1 < B ∧ ∀ D : ℝ, B ≤ D → goldfeldBound c 3 2 D < ε := by
  let K := c / ε
  have hk : 0 < K := div_pos hc hε
  obtain ⟨B, hB, h⟩ := threshold (show 0 < K ^ 2 by positivity)
  refine ⟨B, hB, ?_⟩
  intro D hD
  have ht := (h D hD).2
  have hs : K ≤ Real.sqrt (3 * Real.log (Real.log D)) := by
    have h3 : K ^ 2 ≤ 3 * Real.log (Real.log D) := by linarith [sq_nonneg K]
    simpa only [Real.sqrt_sq hk.le] using Real.sqrt_le_sqrt h3
  have he : c / ε < Real.exp (21 * Real.sqrt (3 * Real.log (Real.log D))) := by
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    change K < _
    linarith
  unfold goldfeldBound
  rw [show (3 - 2 - 1 : Nat) = 0 from rfl, pow_zero, mul_one, Nat.cast_ofNat,
    neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  exact (div_lt_iff₀ hε).mp he |>.trans_eq (mul_comm _ _)

lemma part4 (c M : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, Real.exp 1 < B ∧ ∀ D : ℝ, B ≤ D → M < goldfeldBound c 3 1 D := by
  obtain ⟨B, hB, h⟩ := threshold (show 0 < max 5292 (2 * (M / c)) by positivity)
  refine ⟨B, hB, ?_⟩
  intro D hD
  obtain ⟨hl, ht⟩ := h D hD
  let t := Real.log (Real.log D)
  have ht0 : 5292 ≤ t := (le_max_left _ _).trans ht
  have htM : 2 * (M / c) ≤ t := (le_max_right _ _).trans ht
  have hsq : (21 * Real.sqrt (3 * t)) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ 3 * t by linarith)]
    nlinarith
  have hs : 21 * Real.sqrt (3 * t) ≤ t / 2 := by
    have : 0 ≤ t / 2 := by linarith
    nlinarith
  have he : M / c < Real.exp (t - 21 * Real.sqrt (3 * t)) := by
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith
  rw [sub_eq_add_neg, Real.exp_add, show Real.exp t = Real.log D from Real.exp_log hl] at he
  unfold goldfeldBound
  rw [show (3 - 1 - 1 : Nat) = 1 from rfl, pow_one, Nat.cast_ofNat, neg_mul, mul_assoc]
  exact ((div_lt_iff₀ hc).mp he).trans_eq (mul_comm _ _)

end OMA.S_mo_391092.Proof

open OMA.S_mo_391092.Proof

theorem OMA.solution : type_of% @OMA.S_mo_391092.main := by
  refine ⟨part1, part2, part3, part4, ?_⟩
  intro p m n c D_min hp hn hc
  obtain ⟨B, _, hB⟩ := part4 c (n : ℝ) hc
  refine ⟨max (4 * p ^ n) (Nat.ceil (max D_min B)), ?_⟩
  intro D χ hD hmul hneg hm hsign hgold hsplit
  rcases hsign with hp1 | hpm1
  · obtain ⟨a, b, heq, hndvd⟩ := hsplit hp1
    exact (part2 p n D a b hp hn hD heq hndvd).2.1.trans (le_max_left _ _)
  · have hx : χ (-((p * m * m : Nat) : ℤ)) = 1 := by
      rw [part1 p m χ hmul hneg hm, hpm1, neg_neg]
    refine le_trans ?_ (le_max_right _ _)
    by_contra! hlt
    have hr : max D_min B ≤ (D : ℝ) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
    obtain ⟨hmin, hlarge⟩ := max_le_iff.mp hr
    exact (hgold hx hmin).not_ge (hB D hlarge).le
