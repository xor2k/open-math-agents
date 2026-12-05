import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H2_R1

namespace Erdos1052ExponentFiniteness

lemma extend_lt {M N t x y : ℕ} (hMN : M < N) (ht : M + N ≤ t)
    (hxy : (2 * M) * x < (M + N) * y) :
    ((1 + t) * M) * x < (t * N) * y := by
  have hfactor : (1 + t) * (M + N) ≤ t * (2 * N) := calc
    (1 + t) * (M + N) = (M + N) + t * (M + N) := by ring
    _ ≤ t + t * (M + N) := Nat.add_le_add_right ht _
    _ = t * (M + N + 1) := by ring
    _ ≤ t * (2 * N) := Nat.mul_le_mul_left t (by omega)
  have hscaled : 2 * (((1 + t) * M) * x) < 2 * ((t * N) * y) := calc
    2 * (((1 + t) * M) * x) = (1 + t) * ((2 * M) * x) := by ac_rfl
    _ < (1 + t) * ((M + N) * y) := Nat.mul_lt_mul_of_pos_left hxy (by omega)
    _ = ((1 + t) * (M + N)) * y := by ac_rfl
    _ ≤ (t * (2 * N)) * y := Nat.mul_le_mul_right y hfactor
    _ = 2 * ((t * N) * y) := by ac_rfl
  omega

lemma product_bound (K : ℕ) :
    ∀ M N : ℕ, M < N →
      ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ K →
        (∀ p ∈ S, B ≤ p) →
        M * (∏ p ∈ S, (1 + p)) < N * (∏ p ∈ S, p) := by
  induction K with
  | zero =>
    intro M N hMN
    refine ⟨0, ?_⟩
    intro S hcard _
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simpa only [hEmpty, Finset.prod_empty, mul_one] using hMN
  | succ K ih =>
    intro M N hMN
    obtain ⟨B, hB⟩ := ih (2 * M) (M + N) (by omega)
    refine ⟨max B (M + N), ?_⟩
    intro S hcard hS
    rcases S.eq_empty_or_nonempty with hEmpty | ⟨p, hp⟩
    · simpa only [hEmpty, Finset.prod_empty, mul_one] using hMN
    have hcardErase : (S.erase p).card ≤ K :=
      Nat.lt_succ_iff.mp ((Finset.card_erase_lt_of_mem hp).trans_le hcard)
    have hlarge : ∀ q ∈ S.erase p, B ≤ q := fun q hq =>
      (le_max_left B (M + N)).trans (hS q (Finset.mem_of_mem_erase hq))
    have hlt := extend_lt hMN ((le_max_right B (M + N)).trans (hS p hp))
      (hB (S.erase p) hcardErase hlarge)
    rw [← Finset.mul_prod_erase S (fun q : ℕ => 1 + q) hp,
      ← Finset.mul_prod_erase S (fun q : ℕ => q) hp]
    calc
      M * ((1 + p) * (∏ q ∈ S.erase p, (1 + q))) =
          ((1 + p) * M) * (∏ q ∈ S.erase p, (1 + q)) := by ac_rfl
      _ < (p * N) * (∏ q ∈ S.erase p, q) := hlt
      _ = N * (p * (∏ q ∈ S.erase p, q)) := by ac_rfl

lemma small_exponent_or_factor (K M N : ℕ) (hM : 0 < M) :
    ∃ B : ℕ, ∀ {a : ℕ} {S : Finset ℕ}, S.card ≤ K →
      (∀ p ∈ S, 0 < p) →
      ((2 ^ a + 1) * M) * (∏ p ∈ S, (1 + p)) =
        (2 ^ a * N) * (∏ p ∈ S, p) →
      a < B ∨ ∃ p ∈ S, p < B := by
  by_cases hMN : M < N
  · obtain ⟨B, hB⟩ := product_bound K (2 * M) (M + N) (by omega)
    refine ⟨max B (M + N), ?_⟩
    intro a S hcard _ heq
    by_cases ha : a < max B (M + N)
    · exact Or.inl ha
    right
    by_contra hn
    have hlarge : ∀ p ∈ S, B ≤ p := by
      intro p hp
      exact (le_max_left B (M + N)).trans
        (le_of_not_gt (fun h => hn ⟨p, hp, h⟩))
    have hpow : a ≤ (2 : ℕ) ^ a := Nat.le_of_lt Nat.lt_two_pow_self
    have ht : M + N ≤ (2 : ℕ) ^ a :=
      (le_max_right B (M + N)).trans ((le_of_not_gt ha).trans hpow)
    have hlt := extend_lt hMN ht (hB S hcard hlarge)
    rw [Nat.add_comm 1 ((2 : ℕ) ^ a)] at hlt
    exact hlt.ne heq
  · refine ⟨0, ?_⟩
    intro a S _ hpos heq
    have hcoeff : (2 : ℕ) ^ a * N < ((2 : ℕ) ^ a + 1) * M := calc
      (2 : ℕ) ^ a * N ≤ (2 : ℕ) ^ a * M :=
        Nat.mul_le_mul_left _ (le_of_not_gt hMN)
      _ < ((2 : ℕ) ^ a + 1) * M := Nat.mul_lt_mul_of_pos_right (by omega) hM
    have hprodPos : 0 < (∏ p ∈ S, p) := Finset.prod_pos hpos
    have hprodLe : (∏ p ∈ S, p) ≤ (∏ p ∈ S, (1 + p)) :=
      Finset.prod_le_prod' (fun p _ => by omega)
    have hlt : (2 ^ a * N) * (∏ p ∈ S, p) <
        ((2 ^ a + 1) * M) * (∏ p ∈ S, (1 + p)) := calc
      (2 ^ a * N) * (∏ p ∈ S, p) <
          ((2 ^ a + 1) * M) * (∏ p ∈ S, p) :=
        Nat.mul_lt_mul_of_pos_right hcoeff hprodPos
      _ ≤ ((2 ^ a + 1) * M) * (∏ p ∈ S, (1 + p)) :=
        Nat.mul_le_mul_left _ hprodLe
    exact (hlt.ne heq.symm).elim

abbrev exponents (M N K : ℕ) : Set ℕ :=
  {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
    ((2 ^ a + 1) * M) * (∏ p ∈ S, (1 + p)) =
      (2 ^ a * N) * (∏ p ∈ S, p)}

lemma finite_exponents (K : ℕ) :
    ∀ M N : ℕ, 0 < M → (exponents M N K).Finite := by
  induction K with
  | zero =>
    intro M N hM
    obtain ⟨B, hB⟩ := small_exponent_or_factor 0 M N hM
    refine (Set.finite_Iio B).subset ?_
    intro a ha
    rcases ha with ⟨S, hcard, hpos, heq⟩
    rcases hB hcard hpos heq with haSmall | ⟨p, hp, _⟩
    · exact haSmall
    · have hEmpty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simp [hEmpty] at hp
  | succ K ih =>
    intro M N hM
    obtain ⟨B, hB⟩ := small_exponent_or_factor K.succ M N hM
    let F : ℕ → Set ℕ := fun p => exponents (M * (1 + p)) (N * p) K
    have hI : (Set.Iio B).Finite := Set.finite_Iio B
    have hUnion : (⋃ p ∈ Set.Iio B, F p).Finite :=
      hI.biUnion (fun p _ => ih (M * (1 + p)) (N * p) (Nat.mul_pos hM (by omega)))
    refine (hI.union hUnion).subset ?_
    intro a ha
    rcases ha with ⟨S, hcard, hpos, heq⟩
    rcases hB hcard hpos heq with haSmall | ⟨p, hp, hpB⟩
    · exact Set.mem_union_left _ haSmall
    · apply Set.mem_union_right (Set.Iio B)
      refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpB, ?_⟩⟩
      change a ∈ exponents (M * (1 + p)) (N * p) K
      refine ⟨S.erase p,
        Nat.lt_succ_iff.mp ((Finset.card_erase_lt_of_mem hp).trans_le hcard),
        fun q hq => hpos q (Finset.mem_of_mem_erase hq), ?_⟩
      rw [← Finset.mul_prod_erase S (fun q : ℕ => 1 + q) hp,
        ← Finset.mul_prod_erase S (fun q : ℕ => q) hp] at heq
      simpa only [mul_assoc] using heq

end Erdos1052ExponentFiniteness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H2_R1.H2
  intro M N K hM _
  exact Erdos1052ExponentFiniteness.finite_exponents K M N hM
