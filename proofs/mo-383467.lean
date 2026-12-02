import OMAStatements.S_mo_383467
import Mathlib

namespace OMA.H383467

lemma L2 {x y : ℕ} (hx : 0 < x) (hxy : x < y) : x * y ∣ y.factorial := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  rw [Nat.factorial_succ, mul_comm x]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hx (by omega))

lemma L3 {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    x * y * z ∣ z.factorial := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  rw [Nat.factorial_succ, mul_comm (x*y)]
  exact Nat.mul_dvd_mul_left _ (by
    have := L2 hx hxy
    exact this.trans (Nat.factorial_dvd_factorial (by omega)))

lemma key (n : ℕ) (h : 5 < n) (hp : ¬ n.Prime) : 2 * n ∣ (n - 1).factorial := by
  have hn1 : n ≠ 1 := by omega
  obtain ⟨a, ha, hmin⟩ : ∃ a, a = n.minFac ∧ a = n.minFac := ⟨_, rfl, rfl⟩
  have hapr : a.Prime := by rw [ha]; exact Nat.minFac_prime hn1
  have hadv : a ∣ n := by rw [ha]; exact Nat.minFac_dvd n
  obtain ⟨b, hb⟩ := hadv
  have ha2 := hapr.two_le
  have hab : a ≤ b := by
    have : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
    rw [← ha] at this; nlinarith
  by_cases hev : 2 ∣ n
  · obtain ⟨m, hm⟩ := hev
    by_cases h8 : m = 4
    · subst h8; have : n = 8 := by omega
      subst this; decide
    · have hm3 : 3 ≤ m := by omega
      rcases lt_or_gt_of_ne h8 with h | h
      · have := L2 (x := 3) (y := 4) (by norm_num) (by norm_num)
        have h3 : m = 3 := by omega
        subst h3
        have : n = 6 := by omega
        subst this; decide
      · have := L2 (x := 4) (y := m) (by norm_num) h
        have h2 : 2 * n = 4 * m := by omega
        rw [h2]
        exact this.trans (Nat.factorial_dvd_factorial (by omega))
  · have ha3 : 3 ≤ a := by
      rcases Nat.lt_or_ge a 3 with h | h
      · have : a = 2 := by omega
        exact absurd ⟨b, by rw [hb, this]⟩ hev
      · exact h
    have hb3 : a ≤ b := hab
    rcases lt_or_eq_of_le hab with h | h
    · have := L3 (x := 2) (y := a) (z := b) (by norm_num) (by omega) h
      have h2 : 2 * n = 2 * a * b := by rw [hb]; ring
      rw [h2]
      refine this.trans (Nat.factorial_dvd_factorial ?_)
      have : 3 * b ≤ n := by rw [hb]; exact Nat.mul_le_mul_right _ ha3
      omega
    · subst h
      have := L2 (x := a) (y := 2 * a) (by omega) (by omega)
      have h2 : 2 * n = a * (2 * a) := by rw [hb]; ring
      rw [h2]
      refine this.trans (Nat.factorial_dvd_factorial ?_)
      have : 3 * a ≤ n := by rw [hb]; exact Nat.mul_le_mul_right _ ha3
      omega

end OMA.H383467

theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n hn hp
  obtain ⟨k, hk⟩ := OMA.H383467.key n hn hp
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hG : Real.Gamma n = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using Real.Gamma_nat_eq_factorial m
  have : Real.pi * Real.Gamma n / (2 * n) = (k : ℝ) * Real.pi := by
    rw [hG, hk]; push_cast
    field_simp
  rw [this, Real.sin_nat_mul_pi]; norm_num
