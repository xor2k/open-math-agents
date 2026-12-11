import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1

namespace A7E366

lemma full_of (m o D z : ℕ) (hmo : m * o = D * z ^ 6) (hcop : Nat.Coprime m o)
    (h2 : 2 ∣ m → 8 ∣ m) (hloc : ∀ p ∈ D.primeFactors, p ≠ 2 → p ^ 3 ∣ D ∨ p ∣ z)
    (hD : 0 < D) : Nat.Full 3 m := by
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · subst hp2
    norm_num
    exact h2 hpm
  have hcp : ∀ k, Nat.Coprime (p ^ k) o := fun k =>
    Nat.Coprime.pow_left k (Nat.Coprime.coprime_dvd_left hpm hcop)
  by_cases hz : p ∣ z
  · have h6 : p ^ 6 ∣ m * o := by
      rw [hmo]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz 6) D
    have h6' : p ^ 6 ∣ m := (hcp 6).dvd_of_dvd_mul_right h6
    exact (pow_dvd_pow p (by norm_num)).trans h6'
  · have hpD : p ∣ D := by
      have h1 : p ∣ D * z ^ 6 := by
        rw [← hmo]
        exact Dvd.dvd.mul_right hpm o
      rcases (Nat.Prime.dvd_mul pp).mp h1 with h | h
      · exact h
      · exact absurd (pp.dvd_of_dvd_pow h) hz
    have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, hpD, hD.ne'⟩
    rcases hloc p hmem hp2 with h | h
    · have h3 : p ^ 3 ∣ m * o := by
        rw [hmo]
        exact Dvd.dvd.mul_right h _
      exact (hcp 3).dvd_of_dvd_mul_right h3
    · exact absurd h hz

theorem step : OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1.H1 := by
  intro D z w hD hz hw hmod heq hloc
  have hw' : w = 2 * (w / 2) + 1 := by omega
  set n := w / 2 with hn
  have hprod : n * (n + 1) = D * z ^ 6 := by
    have h4 : 4 * (n * (n + 1)) + 1 = 4 * (D * z ^ 6) + 1 := by
      calc 4 * (n * (n + 1)) + 1 = (2 * n + 1) ^ 2 := by ring
        _ = w ^ 2 := by rw [← hw']
        _ = 4 * D * z ^ 6 + 1 := heq
        _ = 4 * (D * z ^ 6) + 1 := by ring
    omega
  have hcop : Nat.Coprime n (n + 1) :=
    (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right n)
  refine ⟨n, by omega, hw', ?_, ?_⟩
  · refine full_of n (n + 1) D z hprod hcop (fun h => ?_) hloc hD
    rcases hmod with h1 | h1
    · omega
    · omega
  · refine full_of (n + 1) n D z (by rw [mul_comm]; exact hprod) hcop.symm (fun h => ?_) hloc hD
    rcases hmod with h1 | h1
    · omega
    · omega

end A7E366

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1.H1 := A7E366.step
