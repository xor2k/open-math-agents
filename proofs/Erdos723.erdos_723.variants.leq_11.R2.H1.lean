import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1
  intro n h1 h2
  interval_cases n
  · exact Or.inl (Nat.prime_two.isPrimePow)
  · exact Or.inl (Nat.prime_three.isPrimePow)
  · exact Or.inl ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · exact Or.inl (Nat.prime_five.isPrimePow)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by norm_num : Nat.Prime 7).isPrimePow
  · exact Or.inl ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩
  · exact Or.inl ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (by norm_num : Nat.Prime 11).isPrimePow
