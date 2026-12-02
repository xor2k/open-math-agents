import OMAStatements.S_mo_432649
import Mathlib
namespace T
open ArithmeticFunction

lemma lam_mul (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    (-1 : ℤ) ^ (ArithmeticFunction.cardFactors (p*m)) = -((-1 : ℤ) ^ (ArithmeticFunction.cardFactors m)) := by
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hm, ArithmeticFunction.cardFactors_apply_prime hp, pow_add]
  ring

lemma key (n : ℕ) :
    ∑ v ∈ Finset.Icc 1 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
        (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) = 0 := by
  set lam : ℕ → ℤ := fun v => (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) with hlam
  have h1 : ∀ v ∈ Finset.Icc 1 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) * lam v
      = ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
          ((if p * v ≤ n then lam v else 0) + (if p ∣ v then lam v else 0)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvn : v ≤ n := (Finset.mem_Icc.1 hv).2
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_comm (_ : ℤ) (lam v)]
    rw [mul_add]
    congr 2
    · congr 1
      have : (Finset.filter (fun p => p * v ≤ n) (Finset.filter Nat.Prime (Finset.range (n + 1)))) = (Finset.range (n / v + 1)).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range]
        have : p * v ≤ n ↔ p ≤ n / v := by rw [Nat.le_div_iff_mul_le (by omega)]
        constructor
        · rintro ⟨⟨_, hp⟩, h⟩; exact ⟨by have := this.1 h; omega, hp⟩
        · rintro ⟨h, hp⟩; have := this.2 (by omega); refine ⟨⟨?_, hp⟩, this⟩
          have := hp.one_lt; nlinarith
      rw [this, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    · congr 1
      have : (Finset.filter (fun p => p ∣ v) (Finset.filter Nat.Prime (Finset.range (n + 1)))) = v.primeFactors := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨_, hp⟩, h⟩; exact ⟨hp, h, by omega⟩
        · rintro ⟨hp, h, _⟩; exact ⟨⟨by have := Nat.le_of_dvd (by omega) h; omega, hp⟩, h⟩
      rw [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hB : ∑ v ∈ (Finset.Icc 1 n).filter (fun v => p ∣ v), lam v
      = ∑ m ∈ (Finset.Icc 1 n).filter (fun m => p * m ≤ n), -lam m := by
    refine Finset.sum_nbij' (fun v => v / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hv
      have := hpp.pos
      have hk : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> simp_all
      rw [Nat.mul_div_cancel_left _ hpp.pos]
      refine ⟨⟨hk, ?_⟩, h2⟩
      nlinarith [hpp.two_le]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨⟨?_, hm.2⟩, dvd_mul_right _ _⟩
      have := hpp.pos; nlinarith [hm.1.1]
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact Nat.mul_div_cancel' hv.2
    · intro m hm
      exact Nat.mul_div_cancel_left _ hpp.pos
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_Icc] at hv
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hv
      have hk : k ≠ 0 := by rintro rfl; simp at h1
      rw [Nat.mul_div_cancel_left _ hpp.pos]
      simp only [hlam]
      rw [lam_mul p k hpp hk]
  rw [hB, Finset.sum_neg_distrib]
  ring

theorem X_aux : ∀ n : ℕ, (Nat.primeCounting n : ℤ) =
    - ∑ v ∈ Finset.Icc 2 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
        (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := key n
  have h2 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp; omega
  rw [h2, Finset.sum_insert (by simp)] at this
  simp at this
  linarith
end T

theorem OMA.solution : type_of% @OMA.S_mo_432649.main := by
  intro n
  exact T.X_aux n
