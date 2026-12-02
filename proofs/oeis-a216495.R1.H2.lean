import OMAReductions.R_oeis_a216495_R1
import Mathlib

namespace MyAux
lemma prime_lt38 {p : ℕ} (hp : p.Prime) (h : p < 38) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
      p = 31 ∨ p = 37 := by
  have h2 := hp.two_le
  interval_cases p <;> revert hp <;> norm_num

/-- None of 2, 3, 5, 13, 37 heads such a progression. -/
lemma not_term {p : ℕ} (hr : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 37) :
    ¬ OMA.S_oeis_a216495.IsTerm p := by
  rintro ⟨hp, d, hd, h1, h2⟩
  have hb1 := h1.two_le
  have hb2 := h2.two_le
  have hple : p ≤ 37 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hdle : d ≤ 17 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> interval_cases d <;> revert h1 h2 <;> norm_num

lemma h2_true : OMA.R_oeis_a216495_R1.H2 := by
  unfold OMA.R_oeis_a216495_R1.H2
  intro p hp hlt
  constructor
  · intro hnt
    rcases prime_lt38 hp hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 4, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 12, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact not_term

end MyAux

theorem OMA.solution : OMA.R_oeis_a216495_R1.H2 := MyAux.h2_true
