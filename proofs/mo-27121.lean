import OMAStatements.S_mo_27121

open OMA.S_mo_27121
open PowerSeries

namespace W_mo_27121

variable {A : Type} [CommRing A]

/- coefficient of x^k y in (x + y + beta x y)^n -/
theorem coeff_F_pow (beta : A) (n k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 1)
      ((MvPowerSeries.X 0 + MvPowerSeries.X 1
        + MvPowerSeries.C beta * (MvPowerSeries.X 0 * MvPowerSeries.X 1)
          : MvPowerSeries (Fin 2) A) ^ n)
      = (n : A) * ((if n = k + 1 then 1 else 0) + beta * (if n = k then 1 else 0)) := by
  set X0 : MvPowerSeries (Fin 2) A := MvPowerSeries.X 0 with hX0
  set X1 : MvPowerSeries (Fin 2) A := MvPowerSeries.X 1 with hX1
  set u : MvPowerSeries (Fin 2) A := 1 + MvPowerSeries.C beta * X0 with hu
  have hF : X0 + X1 + MvPowerSeries.C beta * (X0 * X1) = X1 * u + X0 := by
    rw [hu]; ring
  rw [hF, add_pow, map_sum]
  have key : ∀ m ∈ Finset.range (n + 1), m ≠ 1 →
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 1)
        ((X1 * u) ^ m * X0 ^ (n - m) * (n.choose m : MvPowerSeries (Fin 2) A)) = 0 := by
    intro m _ hm
    rcases Nat.lt_or_ge m 1 with h | h
    · have m0 : m = 0 := by omega
      subst m0
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
      rw [hX0, MvPowerSeries.coeff_X_pow, if_neg]
      intro hc
      have := DFunLike.congr_fun hc 1
      simp at this
    · have hd : X1 ^ 2 ∣ (X1 * u) ^ m * X0 ^ (n - m) * (n.choose m : MvPowerSeries (Fin 2) A) := by
        apply Dvd.dvd.mul_right
        apply Dvd.dvd.mul_right
        rw [mul_pow]
        exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
      rw [hX1] at hd
      rw [MvPowerSeries.X_pow_dvd_iff] at hd
      apply hd
      simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.sub_zero, one_mul,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul]
    rw [MvPowerSeries.coeff_one, if_neg]
    intro hc
    have := DFunLike.congr_fun hc 1
    simp at this
  · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega)) key]
    have e1 : (X1 * u) ^ 1 * X0 ^ (n - 1) * (n.choose 1 : MvPowerSeries (Fin 2) A)
        = MvPowerSeries.C (n : A) * (X1 * X0 ^ (n - 1))
          + MvPowerSeries.C ((n : A) * beta) * (X1 * X0 ^ n) := by
      have h2 : X0 ^ n = X0 ^ (n - 1) * X0 := by
        rw [← pow_succ]; congr 1; omega
      rw [Nat.choose_one_right, h2, hu]
      simp only [map_mul, map_natCast, pow_one]
      ring
    have mono : ∀ j : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k + Finsupp.single 1 1)
        (X1 * X0 ^ j) = if j = k then (1 : A) else 0 := by
      intro j
      have : X1 * X0 ^ j
          = MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 j) (1 : A) := by
        rw [hX1, hX0, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def,
          MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [this, MvPowerSeries.coeff_monomial]
      by_cases h : j = k
      · rw [if_pos h, if_pos]
        rw [h, add_comm]
      · rw [if_neg h, if_neg]
        intro hc
        have := DFunLike.congr_fun hc 0
        simp at this
        exact h this.symm
    rw [e1, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, mono, mono]
    have : (n - 1 = k) = (n = k + 1) := by
      apply propext; omega
    simp only [this]
    ring

theorem log_coeff (beta : A) (f : PowerSeries A) (hf : IsLog beta f) :
    ∀ n : ℕ, 1 ≤ n → (n : A) * coeff n f = (-beta) ^ (n - 1) := by
  obtain ⟨h0, h1, heq⟩ := hf
  have hrec : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : A) * coeff (k + 1) f + beta * ((k : A) * coeff k f) = 0 := by
    intro k hk
    set m := Finsupp.single (0 : Fin 2) k + Finsupp.single 1 1 with hm
    have hc := congrArg (MvPowerSeries.coeff m) heq
    have hs : PowerSeries.HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1
        + MvPowerSeries.C beta * (MvPowerSeries.X 0 * MvPowerSeries.X 1)
          : MvPowerSeries (Fin 2) A) := PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    have hX : ∀ i : Fin 2, MvPowerSeries.coeff m
        (f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) A)) = 0 := by
      intro i
      rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      rw [MvPowerSeries.coeff_X_pow, if_neg, smul_zero]
      intro hc
      fin_cases i
      · have := DFunLike.congr_fun hc 1
        simp [hm] at this
      · have := DFunLike.congr_fun hc 0
        simp [hm] at this
        omega
    rw [map_add, hX 0, hX 1, add_zero, PowerSeries.coeff_subst hs] at hc
    have hsum : (∑ᶠ d : ℕ, coeff d f • MvPowerSeries.coeff m
          ((MvPowerSeries.X 0 + MvPowerSeries.X 1
            + MvPowerSeries.C beta * (MvPowerSeries.X 0 * MvPowerSeries.X 1)
              : MvPowerSeries (Fin 2) A) ^ d))
        = ∑ d ∈ ({k + 1, k} : Finset ℕ), coeff d f • ((d : A) *
            ((if d = k + 1 then 1 else 0) + beta * (if d = k then 1 else 0))) := by
      rw [finsum_eq_sum_of_support_subset _ (s := ({k + 1, k} : Finset ℕ))]
      · exact Finset.sum_congr rfl (fun d _ => by rw [hm, coeff_F_pow])
      · intro d hd
        rw [Function.mem_support, hm, coeff_F_pow] at hd
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        by_contra hcon
        rw [not_or] at hcon
        apply hd
        rw [if_neg hcon.1, if_neg hcon.2]
        simp
    rw [hsum, Finset.sum_pair (by omega)] at hc
    have a1 : ¬ (k + 1 = k) := by omega
    have a2 : ¬ (k = k + 1) := by omega
    simp only [if_true, if_neg a1, if_neg a2, mul_zero, add_zero, zero_add, mul_one,
      smul_eq_mul] at hc
    rw [← hc]
    ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [h1]
  | succ k hk ih =>
    have := hrec k hk
    rw [ih] at this
    rw [Nat.add_sub_cancel, eq_neg_of_add_eq_zero_left this]
    have : (-beta) ^ k = (-beta) ^ (k - 1) * (-beta) := by
      rw [← pow_succ]; congr 1; omega
    rw [this]
    ring

theorem no_log (beta : A) (p : ℕ) (hp : 2 ≤ p) (h0 : (p : A) = 0) (hb : beta ^ (p - 1) ≠ 0) :
    ¬ ∃ f : PowerSeries A, IsLog beta f := by
  rintro ⟨f, hf⟩
  have h := log_coeff beta f hf p (by omega)
  rw [h0, zero_mul, neg_pow] at h
  apply hb
  have := congrArg ((-1 : A) ^ (p - 1) * ·) h
  simp only [mul_zero, ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_mul] at this
  exact this.symm

theorem exp_one_zero [Algebra ℚ A] (n : A) (hn : IsNilpotent n) (h : IsNilpotent.exp n = 1) :
    n = 0 := by
  obtain ⟨k, hk⟩ := hn
  have hk' : n ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  rw [IsNilpotent.exp_eq_sum hk'] at h
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
    Nat.factorial_zero] at h
  set w : A := ∑ i ∈ Finset.range k, (((i + 1 + 1).factorial : ℚ)⁻¹) • n ^ (i + 1) with hw
  have hs : (∑ i ∈ Finset.range k, (((i + 1 + 1).factorial : ℚ)⁻¹) • n ^ (i + 1 + 1)) = n * w := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_smul_comm, ← pow_succ']
  have hwn : IsNilpotent w := by
    apply isNilpotent_sum
    intro i _
    exact (IsNilpotent.pow_succ i ⟨k, hk⟩).smul _
  have h2 : n * (1 + w) = 0 := by
    rw [hs] at h
    have : n * w + n = 0 := by
      have := congrArg (· - 1) h
      simpa using this
    rw [mul_add, mul_one, add_comm]
    exact this
  exact (hwn.isUnit_one_add.mul_left_eq_zero).1 h2

theorem chern [Algebra ℚ A] (beta : Aˣ) :
    let e : A → A := fun s => ((beta⁻¹ : Aˣ) : A) * (IsNilpotent.exp ((beta : A) * s) - 1)
    (∀ s t : A, IsNilpotent s → IsNilpotent t → e (s + t) = e s + e t + (beta : A) * (e s * e t)) ∧
    (∀ s : A, IsNilpotent s → IsNilpotent (e s)) ∧
    (∀ s t : A, IsNilpotent s → IsNilpotent t → e s = e t → s = t) := by
  intro e
  have hn : ∀ s : A, IsNilpotent s → IsNilpotent ((beta : A) * s) :=
    fun s hs => (Commute.all _ _).isNilpotent_mul_left hs
  have hadd : ∀ s t : A, IsNilpotent s → IsNilpotent t →
      IsNilpotent.exp ((beta : A) * (s + t))
        = IsNilpotent.exp ((beta : A) * s) * IsNilpotent.exp ((beta : A) * t) := by
    intro s t hs ht
    rw [mul_add, IsNilpotent.exp_add_of_commute (Commute.all _ _) (hn s hs) (hn t ht)]
  refine ⟨fun s t hs ht => ?_, fun s hs => ?_, fun s t hs ht h => ?_⟩
  · have hb : (beta : A) * ((beta⁻¹ : Aˣ) : A) = 1 := beta.mul_inv
    simp only [e]
    rw [hadd s t hs ht]
    linear_combination (-(((beta⁻¹ : Aˣ) : A) * (IsNilpotent.exp ((beta : A) * s) - 1)
      * (IsNilpotent.exp ((beta : A) * t) - 1))) * hb
  · exact (Commute.all _ _).isNilpotent_mul_left
      (IsNilpotent.isNilpotent_exp_sub_one (hn s hs))
  · have h1 : IsNilpotent.exp ((beta : A) * s) = IsNilpotent.exp ((beta : A) * t) := by
      have := (beta⁻¹).isUnit.mul_left_cancel h
      exact sub_left_injective this
    have hst : IsNilpotent (s - t) := (Commute.all _ _).isNilpotent_sub hs ht
    have h2 : IsNilpotent.exp ((beta : A) * (s - t)) = 1 := by
      have h3 := hadd (s - t) t hst ht
      rw [sub_add_cancel, h1] at h3
      exact ((IsNilpotent.isUnit_exp (hn t ht)).mul_right_cancel
        (by rw [one_mul]; exact h3)).symm
    have h4 := exp_one_zero _ (hn _ hst) h2
    rw [beta.isUnit.mul_right_eq_zero, sub_eq_zero] at h4
    exact h4

end W_mo_27121

open W_mo_27121 in
theorem OMA.solution : type_of% @OMA.S_mo_27121.main := by
  refine ⟨fun A _ beta f hf n hn => log_coeff beta f hf n hn,
    fun A _ beta p hp h0 hb => no_log beta p hp h0 hb, ?_, fun A _ _ beta => chern beta⟩
  rintro ⟨f, hf⟩
  have h := log_coeff (1 : ℤ) f hf 2 (by norm_num)
  norm_num at h
  omega
