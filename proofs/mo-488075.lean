import OMAStatements.S_mo_488075
import Mathlib

open OMA.S_mo_488075
open scoped BigOperators

namespace WeightedKoszulProof

private theorem differential_add (r : Nat) (f g : KoszulChain r)
    (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun m S => f m S + g m S) m S =
      koszulD r f m S + koszulD r g m S := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp only [koszulD, ih, zero_add] <;> ring

private theorem differential_zero (r : Nat) (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun _ _ => 0) m S = 0 := by
  have h := differential_add r (fun _ _ => 0) (fun _ _ => 0) m S
  simp only [add_zero] at h
  omega

private theorem differential_neg (r : Nat) (f : KoszulChain r)
    (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (fun m S => -f m S) m S = -koszulD r f m S := by
  have h := differential_add r f (fun m S => -f m S) m S
  simp only [add_neg_cancel, differential_zero] at h
  omega

private theorem differential_sq (r : Nat) (f : KoszulChain r)
    (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (koszulD r f) m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b
        · cases a with
          | zero =>
            simpa only [koszulD, zero_add] using ih (fun m S => f (.cons 0 m) (.cons false S)) m S
          | succ a =>
            simp only [koszulD, differential_add, ih, add_zero, neg_add_cancel]
        · simp only [koszulD, differential_neg, ih, neg_zero]

private theorem contraction (r : Nat) (f : KoszulChain r)
    (m : Vec Nat r) (S : Vec Bool r) :
    koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
      if isZeroVec m && isFalseVec S then 0 else f m S := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b
        · cases a with
          | zero =>
            simpa only [koszulD, koszulH, zero_add, isZeroVec, isFalseVec,
              beq_self_eq_true, Bool.not_false, Bool.true_and] using
              ih (fun m S => f (.cons 0 m) (.cons false S)) m S
          | succ a =>
            simp [koszulD, koszulH, isZeroVec, differential_zero]
        · simp [koszulD, koszulH, isFalseVec, isZeroVec]

private theorem zero_test_eq (r : Nat) (m : Vec Nat r) (S : Vec Bool r)
    (h : (isZeroVec m && isFalseVec S) = true) :
    m = zeroVec r ∧ S = falseVec r := by
  induction r with
  | zero => cases m; cases S; exact ⟨rfl, rfl⟩
  | succ r ih =>
    cases m with
    | cons a m =>
      cases S with
      | cons b S =>
        cases b <;> cases a <;> simp [isZeroVec, isFalseVec] at h
        obtain ⟨rfl, rfl⟩ := ih m S (by simpa using h)
        exact ⟨rfl, rfl⟩

private theorem homotopy_zero (r : Nat) :
    ∀ m S, koszulH r (fun _ _ => 0) m S = 0 := by
  induction r with
  | zero => intro m S; cases m; cases S; rfl
  | succ r ih =>
    intro m S
    cases m with
    | cons a m =>
      cases S with
      | cons b S => cases a <;> cases b <;> simp [koszulH, ih]

private theorem exactness (r : Nat) (f : KoszulChain r)
    (hc : ∀ m S, koszulD r f m S = 0) (h0 : f (zeroVec r) (falseVec r) = 0) :
    ∃ g : KoszulChain r, ∀ m S, koszulD r g m S = f m S := by
  have hh : koszulD r f = fun _ _ => 0 := by
    funext m S
    exact hc m S
  refine ⟨koszulH r f, fun m S => ?_⟩
  have h := contraction r f m S
  rw [hh, homotopy_zero, add_zero] at h
  split at h
  · rename_i ht
    obtain ⟨rfl, rfl⟩ := zero_test_eq r m S ht
    exact h.trans h0.symm
  · exact h

private theorem differential_support (r : Nat) (w : Vec Nat r) (f : KoszulChain r)
    (m : Vec Nat r) (S : Vec Bool r)
    (h : ∀ m' S', popcount S' = popcount S + 1 →
      wtDeg w m' S' = wtDeg w m S → f m' S' = 0) :
    koszulD r f m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases w with
    | cons a w =>
      cases m with
      | cons k m =>
        cases S with
        | cons b S =>
          have ht : koszulD r (fun m' S' => f (.cons k m') (.cons b S')) m S = 0 := by
            apply ih w
            intro m' S' hp hw
            apply h
            · simp only [popcount]; omega
            · simp only [wtDeg, dotNat, dotBool] at hw ⊢
              omega
          cases b
          · cases k with
            | zero => simp [koszulD, ht]
            | succ k =>
              rw [koszulD, ht, add_zero]
              apply h
              · simp [popcount, Nat.add_comm]
              · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false, if_true,
                  Nat.mul_succ]
                omega
          · simp [koszulD, ht]

private theorem homotopy_support (r : Nat) (w : Vec Nat r) (f : KoszulChain r)
    (m : Vec Nat r) (S : Vec Bool r)
    (h : ∀ m' S', popcount S = popcount S' + 1 →
      wtDeg w m' S' = wtDeg w m S → f m' S' = 0) :
    koszulH r f m S = 0 := by
  induction r with
  | zero => cases m; cases S; rfl
  | succ r ih =>
    cases w with
    | cons a w =>
      cases m with
      | cons k m =>
        cases S with
        | cons b S =>
          cases b
          · cases k with
            | zero =>
              rw [koszulH]
              apply ih w
              intro m' S' hp hw
              apply h (.cons 0 m') (.cons false S')
              · simpa [popcount] using hp
              · simpa [wtDeg, dotNat, dotBool] using hw
            | succ k => rfl
          · rw [koszulH]
            apply h
            · simp [popcount, Nat.add_comm]
            · simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, if_false, if_true,
                Nat.mul_succ]
              omega

private theorem differential_homogeneous (r : Nat) (w : Vec Nat r) (p q : Nat)
    (f : KoszulChain r) (hf : IsHomog w (p + 1) q f) :
    IsHomog w p q (koszulD r f) := by
  intro m S h
  apply differential_support r w f m S
  intro m' S' hp hw
  apply hf
  rw [hp, hw]
  omega

private theorem homotopy_homogeneous (r : Nat) (w : Vec Nat r) (p q : Nat)
    (f : KoszulChain r) (hf : IsHomog w p q f) :
    IsHomog w (p + 1) q (koszulH r f) := by
  intro m S h
  apply homotopy_support r w f m S
  intro m' S' hp hw
  apply hf
  rw [hw]
  omega

private theorem sum_nat_range (n : Nat) (f : Nat → Nat) :
    sumNat n f = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Finset.sum_range_succ, ih]

private theorem sum_int_range (n : Nat) (f : Nat → Int) :
    sumInt n f = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, Finset.sum_range_succ, ih]

private theorem shift_sum {A : Type*} [AddCommMonoid A]
    (a n : Nat) (f : Nat → A) :
    (∑ k ∈ Finset.range (a + n), if a ≤ k then f (k - a) else 0) =
      ∑ k ∈ Finset.range n, f k := by
  rw [Finset.sum_range_add]
  have hz : (∑ k ∈ Finset.range a, if a ≤ k then f (k - a) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [Nat.not_le_of_lt (Finset.mem_range.mp hk)]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  have h : a ≤ a + k := by omega
  have he : a + k - a = k := by omega
  simp [h, he]

private theorem ext_bound {r : Nat} (w : Vec Nat r) (p q : Nat)
    (h : r < p ∨ sumVec w < q) : extRank w p q = 0 := by
  induction w generalizing p q with
  | nil =>
    simp only [sumVec] at h
    simp only [extRank]
    split <;> omega
  | @cons r a w ih =>
    simp only [sumVec] at h
    rw [extRank, ih p q (by omega), zero_add]
    split
    · rename_i hle
      obtain ⟨hp, hq⟩ := hle
      exact ih _ _ (by omega)
    · rfl

private def paritySign (p : Nat) : Int := if p % 2 = 0 then 1 else -1

private theorem parity_succ (p : Nat) : paritySign (p + 1) = -paritySign p := by
  have h : (p + 1) % 2 = 0 ↔ p % 2 ≠ 0 := by omega
  unfold paritySign
  by_cases hp : p % 2 = 0 <;> simp [hp, h]

private theorem euler_rank {r : Nat} (w : Vec Nat r) (n : Nat) :
    extEuler w n = sumInt r (fun p => paritySign p * (extRank w p n : Int)) := by
  induction w generalizing n with
  | nil =>
    by_cases hn : n = 0 <;> simp [hn, extEuler, extRank, sumInt, paritySign]
  | @cons r a w ih =>
    rw [extEuler, ih n, sum_int_range, sum_int_range]
    simp only [extRank, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    have hz : extRank w (r + 1) n = 0 := ext_bound w _ _ (Or.inl (by omega))
    rw [Finset.sum_range_succ (n := r + 1), hz, Nat.cast_zero, mul_zero, add_zero]
    by_cases ha : a ≤ n
    · rw [if_pos ha, ih, sum_int_range, Finset.sum_range_succ' (n := r + 1)]
      simp [ha, parity_succ, Finset.sum_neg_distrib, sub_eq_add_neg]
    · simp [ha]

private theorem diagonal (r p q : Nat) (h : p ≠ q) :
    extRank (onesVec r) p q = 0 := by
  induction r generalizing p q with
  | zero =>
    simp only [onesVec, extRank]
    split <;> omega
  | succ r ih =>
    rw [onesVec, extRank, ih p q h, zero_add]
    split
    · rename_i he
      obtain ⟨hp, hq⟩ := he
      exact ih _ _ (by omega)
    · rfl

private theorem no_degree_one {r : Nat} (w : Vec Nat r) (h : AllGeTwo w) :
    polyRank w 1 = 0 ∧ extRank w 1 1 = 0 := by
  induction w with
  | nil => decide
  | @cons r a w ih =>
    obtain ⟨ha, hw⟩ := h
    obtain ⟨hp, he⟩ := ih hw
    have hd : 1 / a = 0 := Nat.div_eq_of_lt (by omega)
    simp [polyRank, extRank, hd, sumNat, hp, he, show a ≠ 0 by omega, show ¬a ≤ 1 by omega]

private theorem total_rank {r : Nat} (w : Vec Nat r) :
    sumNat r (fun p => sumNat (sumVec w) (fun q => extRank w p q)) = 2 ^ r := by
  simp only [sum_nat_range]
  induction w with
  | nil =>
    simp only [sumVec, Nat.zero_add, Finset.range_one, Finset.sum_singleton, extRank]
    decide
  | @cons r a w ih =>
    simp only [extRank, sumVec, Finset.sum_add_distrib]
    have hfirst :
        (∑ p ∈ Finset.range (r + 1 + 1), ∑ q ∈ Finset.range (a + sumVec w + 1),
          extRank w p q) = 2 ^ r := by
      rw [Finset.sum_range_succ]
      simp only [ext_bound w (r + 1) _ (Or.inl (by omega)), Finset.sum_const_zero, add_zero]
      rw [← ih]
      apply Finset.sum_congr rfl
      intro p _
      symm
      apply Finset.sum_subset
      · intro q hq
        simp only [Finset.mem_range] at hq ⊢
        omega
      · intro q _ hq
        simp only [Finset.mem_range] at hq
        exact ext_bound w _ _ (Or.inr (by omega))
    have hsecond :
        (∑ p ∈ Finset.range (r + 1 + 1), ∑ q ∈ Finset.range (a + sumVec w + 1),
          if 1 ≤ p ∧ a ≤ q then extRank w (p - 1) (q - a) else 0) = 2 ^ r := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ 1 ≤ (0 : Nat) by decide, false_and, if_false, Finset.sum_const_zero,
        add_zero, Nat.le_add_left, true_and, Nat.add_sub_cancel]
      rw [← ih]
      apply Finset.sum_congr rfl
      intro p _
      exact shift_sum a (sumVec w + 1) (extRank w p)
    rw [hfirst, hsecond, pow_succ]
    omega

private theorem poly_recurrence {r : Nat} (a : Nat) (w : Vec Nat r)
    (ha : 0 < a) (n : Nat) :
    polyRank (.cons a w) n =
      polyRank w n + (if a ≤ n then polyRank (.cons a w) (n - a) else 0) := by
  simp only [polyRank, if_neg (Nat.ne_of_gt ha)]
  by_cases hn : a ≤ n
  · rw [if_pos hn]
    have he : n - a + a = n := by omega
    have hd : n / a = (n - a) / a + 1 := by
      conv_lhs => rw [← he]
      rw [Nat.add_div_of_dvd_left (dvd_refl a), Nat.div_self ha]
    rw [sum_nat_range, sum_nat_range, hd, Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_mul, one_mul]
    congr 1
    omega
  · rw [if_neg hn, Nat.div_eq_of_lt (by omega), sumNat, zero_mul, Nat.sub_zero, add_zero]

private def polySeries {r : Nat} (w : Vec Nat r) : PowerSeries Int :=
  PowerSeries.mk (fun n => (polyRank w n : Int))

private def eulerSeries {r : Nat} (w : Vec Nat r) : PowerSeries Int :=
  PowerSeries.mk (extEuler w)

private theorem series_identity {r : Nat} (w : Vec Nat r) (hw : AllPos w) :
    polySeries w * eulerSeries w = 1 := by
  induction w with
  | nil =>
    have hp : polySeries Vec.nil = 1 := by
      apply PowerSeries.ext
      intro n
      simp only [polySeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, polyRank]
      split <;> rfl
    have he : eulerSeries Vec.nil = 1 := by
      apply PowerSeries.ext
      intro n
      simp [eulerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, extEuler]
    rw [hp, he, mul_one]
  | @cons r a w ih =>
    obtain ⟨ha, hw⟩ := hw
    have hp : (1 - PowerSeries.X ^ a) * polySeries (.cons a w) = polySeries w := by
      apply PowerSeries.ext
      intro n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
      simp only [polySeries, PowerSeries.coeff_mk]
      rw [poly_recurrence a w ha n, Nat.cast_add]
      split <;> simp_all
    have he : eulerSeries (.cons a w) = (1 - PowerSeries.X ^ a) * eulerSeries w := by
      apply PowerSeries.ext
      intro n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
      simp [eulerSeries, PowerSeries.coeff_mk, extEuler]
    rw [he, ← mul_assoc, mul_comm (polySeries (.cons a w)), hp, ih hw]

private theorem hilbert_identity {r : Nat} (w : Vec Nat r) (hw : AllPos w) (n : Nat) :
    sumInt n (fun k => (polyRank w k : Int) * extEuler w (n - k)) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (series_identity w hw)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one] at h
  simpa only [sum_int_range, polySeries, eulerSeries, PowerSeries.coeff_mk] using h

end WeightedKoszulProof

open WeightedKoszulProof in
theorem OMA.solution : type_of% @OMA.S_mo_488075.main := by
  refine ⟨⟨differential_sq, contraction, exactness,
    differential_homogeneous, homotopy_homogeneous⟩,
    ⟨fun _ w n => euler_rank w n, diagonal, fun _ w => no_degree_one w,
      fun _ w => total_rank w⟩,
    fun _ w => hilbert_identity w, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · norm_num [gl2Weights, AllPos]
  · norm_num [gl2Weights, AllGeTwo]
  · decide
