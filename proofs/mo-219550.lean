import OMAStatements.S_mo_219550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro d hd hp5 hp7
  have h2 : 2 ∣ d := even_iff_two_dvd.mp hd
  have h3 : 3 ∣ d := by
    by_contra hnd
    have hmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h1 | h2'
    · have hdvd : 3 ∣ 5 + d := by omega
      have heq := (Nat.dvd_prime hp5).mp hdvd
      omega
    · have hdvd : 3 ∣ 7 + d := by omega
      have heq := (Nat.dvd_prime hp7).mp hdvd
      omega
  omega
