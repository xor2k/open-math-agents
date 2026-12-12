import OMAStatements.S_mo_230242
import Mathlib.RingTheory.PowerSeries.Inverse

namespace OMA.S_mo_230242.Helpers

private lemma coeff_mk_mul_mk {R : Type} [CommRing R] (f g : ℕ → R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk f * PowerSeries.mk g) =
      ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) k

private lemma mk_mul_mk_eq_one_iff {R : Type} [CommRing R] (w wbar : ℕ → R) (hw : w 0 = 1) :
    PowerSeries.mk w * PowerSeries.mk wbar = 1 ↔
      wbar 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0 := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · have h0 := h 0
      simpa [coeff_mk_mul_mk, hw] using h0
    · have hk' := h k
      rw [coeff_mk_mul_mk, PowerSeries.coeff_one, if_neg (by omega)] at hk'
      exact hk'
  · rintro ⟨hwbar, hsum⟩ k
    rw [coeff_mk_mul_mk, PowerSeries.coeff_one]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hw, hwbar]
    · rw [if_neg hk]
      exact hsum k (Nat.pos_of_ne_zero hk)

private lemma part1 {R : Type} [CommRing R] (w : ℕ → R) (hw : w 0 = 1) :
    ∃! wbar : ℕ → R, wbar 0 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0 := by
  have hu : IsUnit (PowerSeries.mk w) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [PowerSeries.constantCoeff_mk, hw] using isUnit_one)
  rcases hu with ⟨u, hu⟩
  let v : ℕ → R := fun k => PowerSeries.coeff k (↑u⁻¹ : PowerSeries R)
  refine ⟨v, (mk_mul_mk_eq_one_iff w v hw).mp ?_, ?_⟩
  · have hmk : PowerSeries.mk v = ↑u⁻¹ := by
      ext k
      simp [v, PowerSeries.coeff_mk]
    rw [hmk, ← hu, Units.mul_inv]
  · intro wbar' hwbar'
    have h1 : PowerSeries.mk w * PowerSeries.mk wbar' = 1 :=
      (mk_mul_mk_eq_one_iff w wbar' hw).mpr hwbar'
    have h2 : PowerSeries.mk wbar' = (↑u⁻¹ : PowerSeries R) := by
      calc
        PowerSeries.mk wbar' = ↑u⁻¹ * (↑u * PowerSeries.mk wbar') := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u⁻¹ * 1 := by rw [hu, h1]
        _ = ↑u⁻¹ := mul_one _
    ext k
    have hk := congrArg (PowerSeries.coeff k) h2
    simpa [v, PowerSeries.coeff_mk] using hk

private lemma sum_swap_eq_zero {R : Type} [CommRing R] (w wbar : ℕ → R)
    (hsum : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), wbar i * w (k - i) = 0 := by
  intro k hk
  have h := hsum k hk
  rw [← Finset.sum_range_reflect (fun i => w i * wbar (k - i)) (k + 1)] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hki : k - (k + 1 - 1 - i) = i := by omega
  have hki2 : k + 1 - 1 - i = k - i := by omega
  rw [hki, hki2, mul_comm]

private lemma wbar_mem_closure {R : Type} [CommRing R] (w wbar : ℕ → R)
    (hw : w 0 = 1) (hwbar : wbar 0 = 1)
    (hsum : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    ∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i} := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · rw [hwbar]
      exact Subring.one_mem _
    · have hk := hsum (k + 1) (Nat.succ_pos k)
      rw [Finset.sum_range_succ', Nat.sub_zero, hw, one_mul] at hk
      rw [eq_neg_of_add_eq_zero_right hk]
      refine Subring.neg_mem _ (Subring.sum_mem _ fun i hi => ?_)
      rw [Finset.mem_range] at hi
      refine Subring.mul_mem _ ?_ ?_
      · exact Subring.subset_closure ⟨i + 1, Nat.succ_pos i, by omega, rfl⟩
      · have hsub : Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 1 - (i + 1) ∧ x = w j} ≤
            Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 1 ∧ x = w j} := by
          refine Subring.closure_mono ?_
          rintro x ⟨j, hj1, hj2, rfl⟩
          exact ⟨j, hj1, by omega, rfl⟩
        exact hsub (ih (k + 1 - (i + 1)) (by omega))

private lemma closure_wbar_le_w {R : Type} [CommRing R] (w wbar : ℕ → R)
    (hw : w 0 = 1) (hwbar : wbar 0 = 1)
    (hsum : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0)
    (n m : ℕ) (hn : ∀ i : ℕ, n < i → w i = 0) :
    Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} ≤
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} := by
  refine Subring.closure_le.mpr ?_
  rintro x ⟨j, _, _, rfl⟩
  have hmem := wbar_mem_closure w wbar hw hwbar hsum j
  have hle : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ x = w i} ≤
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} := by
    refine Subring.closure_le.mpr ?_
    rintro y ⟨i, hi1, _, rfl⟩
    by_cases hin : i ≤ n
    · exact Subring.subset_closure ⟨i, hi1, hin, rfl⟩
    · rw [hn i (by omega)]
      exact Subring.zero_mem _
  exact hle hmem

private lemma part2 {R : Type} [CommRing R] (w wbar : ℕ → R)
    (hw : w 0 = 1) (hwbar : wbar 0 = 1)
    (hsum : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    (∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i}) ∧
    (∀ k : ℕ, w k ∈ Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ x = wbar j}) ∧
    (∀ n m : ℕ, (∀ i : ℕ, n < i → w i = 0) → (∀ j : ℕ, m < j → wbar j = 0) →
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} ∧
      Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure ({x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} ∪
          {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j})) := by
  have hswap := sum_swap_eq_zero w wbar hsum
  refine ⟨wbar_mem_closure w wbar hw hwbar hsum, wbar_mem_closure wbar w hwbar hw hswap, ?_⟩
  intro n m hn hm
  have heq : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
      Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} :=
    le_antisymm (closure_wbar_le_w wbar w hwbar hw hswap m n hm)
      (closure_wbar_le_w w wbar hw hwbar hsum n m hn)
  refine ⟨heq, le_antisymm (Subring.closure_mono Set.subset_union_left) (Subring.closure_le.mpr ?_)⟩
  refine Set.union_subset Subring.subset_closure ?_
  rw [heq]
  exact Subring.subset_closure

private lemma part3 {R : Type} [CommRing R] (n m : ℕ) (w wbar : ℕ → R)
    (hw : w 0 = 1) (_hwbar : wbar 0 = 1)
    (hn : ∀ i : ℕ, n < i → w i = 0)
    (hsum : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    (∀ j : ℕ, m < j → wbar j = 0) ↔
      (∀ j : ℕ, m + 1 ≤ j → j ≤ m + n → wbar j = 0) := by
  constructor
  · intro h j hj1 _
    exact h j (by omega)
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hjm : j ≤ m + n
      · exact h j (by omega) hjm
      · have hk := hsum j (by omega)
        rw [Finset.sum_range_succ', Nat.sub_zero, hw, one_mul] at hk
        have hzero : ∑ i ∈ Finset.range j, w (i + 1) * wbar (j - (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          by_cases hin : n < i + 1
          · rw [hn (i + 1) hin, zero_mul]
          · rw [ih (j - (i + 1)) (by omega) (by omega), mul_zero]
        rw [hzero, zero_add] at hk
        exact hk

private lemma part4 {R : Type} [CommRing R] (w₁ wbar₁ w₂ wbar₂ : ℕ → R)
    (hw₁ : w₁ 0 = 1) (hwbar₁ : wbar₁ 0 = 1) (hw₂ : w₂ 0 = 1) (hwbar₂ : wbar₂ 0 = 1)
    (h₁ : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w₁ i * wbar₁ (k - i) = 0)
    (h₂ : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w₂ i * wbar₂ (k - i) = 0) :
    ∑ i ∈ Finset.range 1, w₁ i * w₂ (0 - i) = 1 ∧
    ∑ i ∈ Finset.range 1, wbar₁ i * wbar₂ (0 - i) = 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.range (k + 1),
        (∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a)) *
        (∑ b ∈ Finset.range (k - i + 1), wbar₁ b * wbar₂ (k - i - b)) = 0 := by
  refine ⟨by simp [hw₁, hw₂], by simp [hwbar₁, hwbar₂], fun k hk => ?_⟩
  have hm₁ : PowerSeries.mk w₁ * PowerSeries.mk wbar₁ = 1 :=
    (mk_mul_mk_eq_one_iff w₁ wbar₁ hw₁).mpr ⟨hwbar₁, h₁⟩
  have hm₂ : PowerSeries.mk w₂ * PowerSeries.mk wbar₂ = 1 :=
    (mk_mul_mk_eq_one_iff w₂ wbar₂ hw₂).mpr ⟨hwbar₂, h₂⟩
  have hprod : (PowerSeries.mk w₁ * PowerSeries.mk w₂) *
      (PowerSeries.mk wbar₁ * PowerSeries.mk wbar₂) = 1 := by
    calc
      (PowerSeries.mk w₁ * PowerSeries.mk w₂) * (PowerSeries.mk wbar₁ * PowerSeries.mk wbar₂)
          = (PowerSeries.mk w₁ * PowerSeries.mk wbar₁) * (PowerSeries.mk w₂ * PowerSeries.mk wbar₂) := by
            ring
      _ = 1 * 1 := by rw [hm₁, hm₂]
      _ = 1 := one_mul 1
  have hc := congrArg (PowerSeries.coeff k) hprod
  rw [PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk w₁ * PowerSeries.mk w₂) *
        PowerSeries.coeff j (PowerSeries.mk wbar₁ * PowerSeries.mk wbar₂)) k] at hc
  simpa only [coeff_mk_mul_mk] using hc

private lemma part5 {R : Type} [CommRing R] (x : R) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (match i with | 0 => (1 : R) | 1 => x | _ + 2 => 0) * (-x) ^ (k - i) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range k',
      (match i + 2 with | 0 => (1 : R) | 1 => x | _ + 2 => 0) * (-x) ^ (k' + 1 - (i + 2)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  simp only [Nat.sub_zero, one_mul]
  rw [hzero, zero_add]
  change x * (-x) ^ k' + (-x) ^ (k' + 1) = 0
  rw [pow_succ', neg_mul, add_neg_cancel]

end OMA.S_mo_230242.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_230242.main :=
  ⟨fun w hw => OMA.S_mo_230242.Helpers.part1 w hw,
   fun w wbar hw hwbar hsum => OMA.S_mo_230242.Helpers.part2 w wbar hw hwbar hsum,
   fun n m w wbar hw hwbar hn hsum => OMA.S_mo_230242.Helpers.part3 n m w wbar hw hwbar hn hsum,
   fun w₁ wbar₁ w₂ wbar₂ hw₁ hwbar₁ hw₂ hwbar₂ h₁ h₂ =>
     OMA.S_mo_230242.Helpers.part4 w₁ wbar₁ w₂ wbar₂ hw₁ hwbar₁ hw₂ hwbar₂ h₁ h₂,
   fun x k hk => OMA.S_mo_230242.Helpers.part5 x k hk⟩
