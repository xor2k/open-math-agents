import OMAStatements.S_mo_268215

/-!
# Motivic Artin symbols for trivial group via formal logarithmic derivative

Source: https://mathoverflow.net/questions/268215
Credit: @Kay0k1

Proof of the Newton-Girard recurrence, uniqueness, additivity under products, geometric factor
formula, and functoriality under ring homomorphisms (motivic measures).
-/

private lemma coeff_mul_mk {R : Type} [CommRing R] (Z : PowerSeries R) (f : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (Z * PowerSeries.mk f) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) Z * f k := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i Z *
      PowerSeries.coeff j (PowerSeries.mk f)) n]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [PowerSeries.coeff_mk, Nat.add_sub_cancel]
  have : n + 1 - 1 - k = n - k := by omega
  rw [this]
  have : n - (n - k) = k := by omega
  rw [this]

private lemma deriv_mul_coeff {R : Type} [CommRing R] (Z1 Z2 : PowerSeries R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) (Z1 * Z2) =
      PowerSeries.coeff n
        (PowerSeries.mk (fun m => ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) Z1) * Z2 +
         Z1 * PowerSeries.mk (fun m => ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) Z2)) := by
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.mul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      ((n + 1 : ℕ) : R) * (PowerSeries.coeff i Z1 * PowerSeries.coeff j Z2)) (n + 1)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk fun m => ((m + 1 : ℕ) : R) *
        PowerSeries.coeff (m + 1) Z1) * PowerSeries.coeff j Z2) n]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i Z1 * PowerSeries.coeff j (PowerSeries.mk fun m =>
        ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) Z2)) n]
  simp only [PowerSeries.coeff_mk]
  have h1 : ∑ i ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : R) * (PowerSeries.coeff i Z1 * PowerSeries.coeff (n + 1 - i) Z2) =
      ∑ i ∈ Finset.range (n + 2),
        ((i : ℕ) : R) * (PowerSeries.coeff i Z1 * PowerSeries.coeff (n + 1 - i) Z2) +
      ∑ i ∈ Finset.range (n + 2),
        ((n + 1 - i : ℕ) : R) * (PowerSeries.coeff i Z1 * PowerSeries.coeff (n + 1 - i) Z2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat : i + (n + 1 - i) = n + 1 := by omega
    rw [← add_mul, ← Nat.cast_add, hnat]
  rw [h1]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
    ring
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < n + 1 := Finset.mem_range.mp hi
    have : n + 1 - i = (n - i) + 1 := by omega
    rw [this]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_268215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ Z N _
    constructor
    · intro h n
      have hc := congrArg (PowerSeries.coeff n) h
      rw [PowerSeries.coeff_mk, coeff_mul_mk] at hc
      exact hc
    · intro h
      ext n
      rw [PowerSeries.coeff_mk, coeff_mul_mk]
      exact h n
  · intro R _ _ Z N M h0 hN hM
    have hmul : Z * PowerSeries.mk (fun n => N (n + 1)) =
        Z * PowerSeries.mk (fun n => M (n + 1)) := hN.symm.trans hM
    have hunit : IsUnit Z := by
      rw [PowerSeries.isUnit_iff_constantCoeff, h0]
      exact isUnit_one
    have heq : PowerSeries.mk (fun n => N (n + 1)) =
        PowerSeries.mk (fun n => M (n + 1)) := hunit.mul_left_cancel hmul
    intro n
    have hc := congrArg (PowerSeries.coeff n) heq
    simpa only [PowerSeries.coeff_mk] using hc
  · intro R _ _ Z1 Z2 N1 N2 h1 h2
    ext n
    rw [PowerSeries.coeff_mk, deriv_mul_coeff, h1, h2]
    have hadd : PowerSeries.mk (fun n => N1 (n + 1) + N2 (n + 1)) =
        PowerSeries.mk (fun n => N1 (n + 1)) + PowerSeries.mk (fun n => N2 (n + 1)) := by
      ext m; simp
    rw [hadd]
    congr 1
    ring
  · intro R _ _ c
    ext n
    rw [PowerSeries.coeff_mk, coeff_mul_mk]
    simp only [PowerSeries.coeff_mk]
    have hsum : ∑ k ∈ Finset.range (n + 1), c ^ (n - k) * c ^ (k + 1) =
        ∑ _k ∈ Finset.range (n + 1), c ^ (n + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← pow_add]
      congr 1
      omega
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro R S _ _ _ _ μ Z N h
    ext n
    have hc := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_mk, coeff_mul_mk] at hc
    rw [PowerSeries.coeff_mk, coeff_mul_mk]
    have hmap := congrArg μ hc
    simp only [map_mul, map_natCast, map_sum, PowerSeries.coeff_map] at hmap ⊢
    exact hmap
