import OMAReductions.R_oeis_a071621_R1
import Mathlib

namespace OMA.P_oeis_a071621_H2

lemma four_le_mul {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : 4 ≤ x * y := by nlinarith

lemma double_le_mul {x y : ℕ} (hy : 2 ≤ y) : 2 * x ≤ x * y := by nlinarith

lemma prime_le6 {x : ℕ} (hp : x.Prime) (h : x ≤ 6) : x = 2 ∨ x = 3 ∨ x = 5 := by
  have h2 := hp.two_le
  interval_cases x <;> revert hp <;> norm_num

lemma prime_lt18 {r : ℕ} (hp : r.Prime) (h : r < 18) :
    r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 := by
  have h2 := hp.two_le
  interval_cases r <;> revert hp <;> norm_num

/-- The six listed primes are not of the form a * b + c * d with all four factors prime. -/
lemma not_rep {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 17) :
    ¬ _root_.OMA.S_oeis_a071621.IsRepresentable r := by
  rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hd2 := hd.two_le
  have hr17 : r ≤ 17 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hba : b * a = a * b := Nat.mul_comm b a
  have hdc : d * c = c * d := Nat.mul_comm d c
  obtain ⟨s, t, hs4, ht4, hsa, hsb, htc, htd, hst⟩ :
      ∃ s t : ℕ, 4 ≤ s ∧ 4 ≤ t ∧ 2 * a ≤ s ∧ 2 * b ≤ s ∧ 2 * c ≤ t ∧ 2 * d ≤ t ∧ s + t = r :=
    ⟨a * b, c * d, four_le_mul ha2 hb2, four_le_mul hc2 hd2, double_le_mul hb2,
      hba ▸ double_le_mul ha2, double_le_mul hd2, hdc ▸ double_le_mul hc2, h⟩
  have hA : a = 2 ∨ a = 3 ∨ a = 5 := prime_le6 ha (by omega)
  have hB : b = 2 ∨ b = 3 ∨ b = 5 := prime_le6 hb (by omega)
  have hC : c = 2 ∨ c = 3 ∨ c = 5 := prime_le6 hc (by omega)
  have hD : d = 2 ∨ d = 3 ∨ d = 5 := prime_le6 hd (by omega)
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl <;> omega

end OMA.P_oeis_a071621_H2

open OMA.P_oeis_a071621_H2 in
theorem OMA.solution : OMA.R_oeis_a071621_R1.H2 := by
  unfold OMA.R_oeis_a071621_R1.H2
  intro r hp hlt
  constructor
  · intro hnr
    rcases prime_lt18 hp hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd ⟨2, 2, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ hnr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact not_rep
