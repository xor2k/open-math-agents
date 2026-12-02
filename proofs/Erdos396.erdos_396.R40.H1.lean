import OMAReductions.R_Erdos396_erdos_396_R40
import Mathlib

/-!
# Remainder drops and carries in binomial coefficients
-/

open Finset

private theorem add_mod_lt_iff_carry {a b q : ℕ} (hq : 0 < q) :
    (a + b) % q < a % q ↔ q ≤ a % q + b % q := by
  have hb := Nat.mod_lt b hq
  rw [Nat.add_mod_eq_ite]
  split <;> omega

private theorem choose_factorization_eq_card_remainder_drop {n m p b : ℕ}
    (hm : m ≤ n) (hp : p.Prime) (hb : Nat.log p n < b) :
    (n.choose m).factorization p =
      ((Ico 1 b).filter (fun j => n % p ^ j < m % p ^ j)).card := by
  rw [Nat.factorization_choose hp hm hb]
  congr 1
  apply Finset.filter_congr
  intro j _
  simpa only [Nat.add_comm m, Nat.sub_add_cancel hm] using
    (add_mod_lt_iff_carry (a := m) (b := n - m) (pow_pos hp.pos j)).symm

-- The central binomial specialization of Kummer's formula is also used in
-- `proofs/Erdos396.erdos_396.R33.H1.lean`.
private theorem centralBinom_factorization_eq_card_carries {n p b : ℕ}
    (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    n.centralBinom.factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) hb,
    show 2 * n - n = n by omega]
  simp only [two_mul]

private theorem le_base_pow_of_one_le {p j : ℕ} (hj : 1 ≤ j) :
    p ≤ p ^ j := Nat.le_self_pow (by omega) p

private theorem descFactorial_factorization_eq_card_remainder_drop {n m p b : ℕ}
    (hm : m ≤ n) (hp : p.Prime) (hb : Nat.log p n < b) (hmp : m < p) :
    (n.descFactorial m).factorization p =
      ((Ico 1 b).filter (fun j => n % p ^ j < m)).card := by
  have hzero : m.factorial.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => hmp.not_ge (hp.dvd_factorial.mp h))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.choose_pos hm).ne']
  simp only [Finsupp.coe_add, Pi.add_apply, hzero, zero_add]
  rw [choose_factorization_eq_card_remainder_drop hm hp hb]
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Nat.mod_eq_of_lt (hmp.trans_le (le_base_pow_of_one_le (mem_Ico.mp hj).1))]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n p hkn hp
    exact choose_factorization_eq_card_remainder_drop (Nat.succ_le_of_lt hkn) hp
      (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
  · intro k n p hkn hp hpLarge
    let s := Ico 1 (Nat.log p (2 * n) + 1)
    let drops := s.filter (fun j => n % p ^ j < k + 1)
    let carries := s.filter (fun j => p ^ j ≤ 2 * (n % p ^ j))
    have hdesc : (n.descFactorial (k + 1)).factorization p = drops.card :=
      descFactorial_factorization_eq_card_remainder_drop (Nat.succ_le_of_lt hkn) hp
        (Nat.lt_succ_of_le (Nat.log_mono_right (by omega))) (by omega)
    have hcentral : n.centralBinom.factorization p = carries.card :=
      centralBinom_factorization_eq_card_carries hp (Nat.lt_succ_self _)
    have hdisjoint : Disjoint drops carries := by
      apply Finset.disjoint_left.mpr
      intro j hjDrop hjCarry
      obtain ⟨hj, hdrop⟩ := mem_filter.mp hjDrop
      have hcarry := (mem_filter.mp hjCarry).2
      have hpow : p ≤ p ^ j := le_base_pow_of_one_le (mem_Ico.mp hj).1
      omega
    have hbound : (n.descFactorial (k + 1)).factorization p +
        n.centralBinom.factorization p ≤ Nat.log p (2 * n) := by
      rw [hdesc, hcentral, ← card_union_eq_card_add_card.mpr hdisjoint]
      have hsub : drops ∪ carries ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
      simpa [s] using card_le_card hsub
    exact ⟨hbound, fun hle => Nat.pow_le_of_le_log (by omega) (by omega)⟩
  · intro k n hkn
    have hm := Nat.succ_le_of_lt hkn
    have hdesc : n.descFactorial (k + 1) ≠ 0 :=
      fun h => (Nat.descFactorial_eq_zero_iff_lt.mp h).not_ge hm
    rw [← Nat.factorization_prime_le_iff_dvd hdesc (Nat.centralBinom_ne_zero _)]
    have high (p : ℕ) (hp : p.Prime) (hpLarge : 2 * (k + 1) ≤ p) :=
      descFactorial_factorization_eq_card_remainder_drop hm hp
        (Nat.lt_succ_of_le (Nat.log_mono_right (show n ≤ 2 * n by omega)))
        (show k + 1 < p by omega)
    constructor
    · intro h
      refine ⟨fun p hp _ => h p hp, fun p hp hpLarge => ?_⟩
      rw [← high p hp hpLarge, ← centralBinom_factorization_eq_card_carries hp (Nat.lt_succ_self _)]
      exact h p hp
    · rintro ⟨hlow, hhigh⟩ p hp
      rcases lt_or_ge p (2 * (k + 1)) with hpSmall | hpLarge
      · exact hlow p hp hpSmall
      · rw [high p hp hpLarge, centralBinom_factorization_eq_card_carries hp (Nat.lt_succ_self _)]
        exact hhigh p hp hpLarge
