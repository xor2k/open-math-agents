import OMAReductions.R_Erdos396_erdos_396_R41
import Mathlib

/-! Valuations of falling factorials along residue classes modulo prime powers.

* If `0 < u < p^L` then `p^L q + u` and `u` have the same `p`-adic valuation, which is below `L`.
* A falling factorial of `m` with `k < m < p^L` factors into terms `m - i`, all in that range,
  so the valuation of `(p^L q + m)` falling factorial `(k+1)` does not depend on `q`.
* `n.descFactorial (k+1) = (k+1)! * n.choose (k+1)`, giving the lower bound, and equality at
  `n % p^L = k + 1` follows from periodicity with `m = k + 1`.
* Divisibility into the central binomial coefficient is checked prime by prime. -/

namespace E396R41

lemma part1 (p L q u : ℕ) (hp : p.Prime) (hu : 0 < u) (hL : u < p ^ L) :
    u.factorization p < L ∧ (p ^ L * q + u).factorization p = u.factorization p := by
  have hp1 := hp.one_lt
  have hv : u.factorization p < L := by
    by_contra h
    push_neg at h
    have h1 : p ^ L ≤ p ^ (u.factorization p) := Nat.pow_le_pow_right hp.pos h
    have h2 : p ^ (u.factorization p) ≤ u :=
      Nat.le_of_dvd hu (Nat.ordProj_dvd u p)
    omega
  refine ⟨hv, ?_⟩
  set v := u.factorization p with hvdef
  obtain ⟨w, hw⟩ := Nat.ordProj_dvd u p
  have hwp : ¬ p ∣ w := by
    intro hd
    have : p ^ (v + 1) ∣ u := by
      rw [hw, pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    have h3 := (hp.pow_dvd_iff_le_factorization hu.ne').mp this
    omega
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    omega
  have hLv : p ^ L = p ^ v * p ^ (L - v) := by
    rw [← pow_add]; congr 1; omega
  have hsum : p ^ L * q + u = p ^ v * (p ^ (L - v) * q + w) := by
    rw [hLv, hw]; ring
  have hnd : ¬ p ∣ p ^ (L - v) * q + w := by
    intro hd
    have h1 : p ∣ p ^ (L - v) * q :=
      Dvd.dvd.mul_right (dvd_pow_self p (by omega)) q
    exact hwp ((Nat.dvd_add_right h1).mp hd)
  have hne : p ^ (L - v) * q + w ≠ 0 := by
    intro h
    have : w = 0 := by omega
    exact hw0 this
  rw [hsum, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hne]
  simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]

lemma part2 (p k L q m : ℕ) (hp : p.Prime) (hkm : k < m) (hm : m < p ^ L) :
    ((p ^ L * q + m).descFactorial (k + 1)).factorization p =
      (m.descFactorial (k + 1)).factorization p := by
  have hle : k + 1 ≤ m := hkm
  have hle' : k + 1 ≤ p ^ L * q + m := by omega
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod, Nat.factorization_prod]
  · simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have : p ^ L * q + m - i = p ^ L * q + (m - i) := by omega
    rw [this]
    exact (part1 p L q (m - i) hp (by omega) (by omega)).2
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    omega

lemma part3 (k n : ℕ) (hkn : k < n) :
    (∀ p : ℕ, ((k + 1).factorial).factorization p ≤ (n.descFactorial (k + 1)).factorization p) ∧
    (∀ p L : ℕ, p.Prime → k + 1 < p ^ L → n % p ^ L = k + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p) ∧
    ((∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (∃ L : ℕ, k + 1 < p ^ L ∧ n % p ^ L = k + 1 ∧
          ((k + 1).factorial).factorization p ≤ (n.centralBinom).factorization p) ∨
        (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) →
      n.descFactorial (k + 1) ∣ n.centralBinom) := by
  have hch : n.choose (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  have hfa : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hdf : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hlow : ∀ p : ℕ, ((k + 1).factorial).factorization p ≤
      (n.descFactorial (k + 1)).factorization p := by
    intro p
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul hfa hch]
    simp
  have heq : ∀ p L : ℕ, p.Prime → k + 1 < p ^ L → n % p ^ L = k + 1 →
      (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
    intro p L hp hL hn
    have hn' : n = p ^ L * (n / p ^ L) + (k + 1) := by
      have := Nat.div_add_mod n (p ^ L)
      rw [hn] at this; omega
    have h := part2 p k L (n / p ^ L) (k + 1) hp (by omega) hL
    rw [← hn'] at h
    rw [h, Nat.descFactorial_self]
  refine ⟨hlow, heq, ?_⟩
  intro H
  have hcb : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_prime_le_iff_dvd hdf hcb]
  intro p hp
  by_cases hd : p ∣ n.descFactorial (k + 1)
  · rcases H p hp hd with ⟨L, h1, h2, h3⟩ | h
    · rw [heq p L hp h1 h2]; exact h3
    · exact h
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

end E396R41

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R41.H1
  exact ⟨fun p L q u hp hu hL => E396R41.part1 p L q u hp hu hL,
    fun p k L q m hp hkm hm => E396R41.part2 p k L q m hp hkm hm,
    fun k n hkn => E396R41.part3 k n hkn⟩
