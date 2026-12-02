import OMAStatements.S_arxiv_2311_17106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  unfold OMA.S_arxiv_2311_17106.qme OMA.S_arxiv_2311_17106.rme
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hdiv := Int.mul_ediv_add_emod a m
  have hr0 := Int.emod_nonneg a hmz.ne'
  have hr1 := Int.emod_lt_of_pos a hmz
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    linear_combination (-(e:ℤ)) * hdiv
  · intro hc heq
    set q := a / m
    set r := a % m
    have h1 : (m:ℤ) ∣ (e:ℤ) * (r - d) := ⟨c - e*q - b, by linear_combination heq + (e:ℤ) * hdiv⟩
    have hcop : IsCoprime (m:ℤ) (e:ℤ) := by
      rw [Nat.isCoprime_iff_coprime]; exact hc.symm
    have h2 : (m:ℤ) ∣ r - d := hcop.dvd_of_dvd_mul_left h1
    have h3 : r - d = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> linarith)
    have h4 : r = d := by linarith
    refine ⟨?_, h4⟩
    have : (m:ℤ) * (e*q + b - c) = 0 := by
      subst h4; linear_combination heq + (e:ℤ) * hdiv
    rcases mul_eq_zero.1 this with h | h
    · omega
    · linarith
