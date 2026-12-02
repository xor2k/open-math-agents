import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1
import Mathlib

/-! A bound on `c` gives a finite box of solutions for each hyperbolic signature. -/

theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H1_R1.H1 := by
  intro heightBound m n k hm hn hk hrecip
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hclear : n * k + m * k + m * n < m * n * k := by
    have hprod : 0 < (m : ℝ) * n * k := mul_pos (mul_pos hmR hnR) hkR
    have h : (n : ℝ) * k + (m : ℝ) * k + (m : ℝ) * n < (m : ℝ) * n * k := by
      calc
        _ = (1 / (m : ℝ) + 1 / n + 1 / k) * ((m : ℝ) * n * k) := by
          field_simp [hmR.ne', hnR.ne', hkR.ne']
        _ < _ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hrecip hprod
    exact_mod_cast h
  have bound : ∃ B : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ m + b ^ n = c ^ k →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → c ≤ B := by
    rcases le_total m n with hmn | hnm
    · exact heightBound m n k hm hmn hk hclear
    · have hswap : m * k + n * k + n * m < n * m * k := by
        simpa only [Nat.add_comm (m * k) (n * k), Nat.mul_comm n m] using hclear
      obtain ⟨B, hB⟩ := heightBound n m k hn hnm hk hswap
      refine ⟨B, fun a b c ha hb hc heq hcop => hB b a c hb ha hc ?_ ?_⟩
      · simpa only [Nat.add_comm] using heq
      · simpa only [Set.insert_comm a b] using hcop
  obtain ⟨B, hB⟩ := bound
  refine ((Set.finite_Iic (B ^ k)).prod ((Set.finite_Iic (B ^ k)).prod
    (Set.finite_Iic B))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, heq, hcop⟩
  have hcB := hB a b c ha hb hc heq hcop
  have hpow : c ^ k ≤ B ^ k := Nat.pow_le_pow_left hcB k
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨(Nat.le_self_pow hm.ne' a).trans ((by omega : a ^ m ≤ c ^ k).trans hpow),
    (Nat.le_self_pow hn.ne' b).trans ((by omega : b ^ n ≤ c ^ k).trans hpow), hcB⟩
