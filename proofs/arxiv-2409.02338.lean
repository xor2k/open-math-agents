import OMAStatements.S_arxiv_2409_02338
import Mathlib

namespace OMA.P_arxiv_2409_02338

theorem red {ρ : ℂ} {N : ℕ} (h : ρ ^ N = 1) (n : ℕ) : ρ ^ n = ρ ^ (n % N) := by
  conv_lhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, h, one_pow, one_mul]

theorem ne {ρ ρ' s : ℂ} (c : ℂ) (h1 : ρ + ρ' = s) (h2 : ρ * ρ' = 1) (hs : s ^ 2 = c)
    (hc : c ≠ 4) : ρ - ρ' ≠ 0 := by
  intro h
  apply hc
  have : (ρ - ρ') ^ 2 = s ^ 2 - 4 := by linear_combination (ρ + ρ' + s) * h1 - 4 * h2
  rw [h] at this
  linear_combination -this - hs

end OMA.P_arxiv_2409_02338

open OMA.P_arxiv_2409_02338 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk he s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
    have hne := ne 1 h1 h2 hs2 (by norm_num)
    have h6 : ρ ^ 6 = 1 := by grind
    have h6' : ρ' ^ 6 = 1 := by grind
    rw [red h6 (k - 1), red h6' (k - 1), div_eq_iff hne]
    obtain ⟨r, rfl⟩ := he
    have : (r + r) % 6 = 0 ∨ (r + r) % 6 = 2 ∨ (r + r) % 6 = 4 := by omega
    rcases this with h | h | h
    · have e : (r + r - 1) % 6 = 5 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 6 = 1 := by omega
      simp only [h, e]; norm_num
    · have e : (r + r - 1) % 6 = 3 := by omega
      simp only [h, e]; norm_num; grind
  · intro k hk he s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl <;> simp [← Complex.ofReal_pow]
    have hne := ne 2 h1 h2 hs2 (by norm_num)
    have h8 : ρ ^ 8 = 1 := by grind
    have h8' : ρ' ^ 8 = 1 := by grind
    rw [red h8 (k - 1), red h8' (k - 1), div_eq_iff hne]
    obtain ⟨r, rfl⟩ := he
    have : (r + r) % 8 = 0 ∨ (r + r) % 8 = 2 ∨ (r + r) % 8 = 4 ∨ (r + r) % 8 = 6 := by omega
    rcases this with h | h | h | h
    · have e : (r + r - 1) % 8 = 7 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 8 = 1 := by omega
      simp only [h, e]; norm_num
    · have e : (r + r - 1) % 8 = 3 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 8 = 5 := by omega
      simp only [h, e]; norm_num; grind
  · intro k hk he s hs ρ ρ' h1 h2
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl <;> simp [← Complex.ofReal_pow]
    have hne := ne 3 h1 h2 hs2 (by norm_num)
    have h12 : ρ ^ 12 = 1 := by grind
    have h12' : ρ' ^ 12 = 1 := by grind
    rw [red h12 (k - 1), red h12' (k - 1), div_eq_iff hne]
    obtain ⟨r, rfl⟩ := he
    have : (r + r) % 12 = 0 ∨ (r + r) % 12 = 2 ∨ (r + r) % 12 = 4 ∨ (r + r) % 12 = 6 ∨
      (r + r) % 12 = 8 ∨ (r + r) % 12 = 10 := by omega
    rcases this with h | h | h | h | h | h
    · have e : (r + r - 1) % 12 = 11 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 12 = 1 := by omega
      simp only [h, e]; norm_num
    · have e : (r + r - 1) % 12 = 3 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 12 = 5 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 12 = 7 := by omega
      simp only [h, e]; norm_num; grind
    · have e : (r + r - 1) % 12 = 9 := by omega
      simp only [h, e]; norm_num; grind
