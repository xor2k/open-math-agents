import OMAStatements.S_mo_331545

namespace OMA.Helper331545

theorem key (A B C x : ℝ) :
    A*x*x + B*x + C = 0 ↔ x ∈ OMA.S_mo_331545.slopes A B C := by
  unfold OMA.S_mo_331545.slopes
  by_cases hA : A = 0
  · rw [if_pos hA]
    subst hA
    by_cases hB : B = 0
    · rw [if_pos hB]
      subst hB
      by_cases hC : C = 0
      · rw [if_pos hC]
        subst hC
        simp
      · rw [if_neg hC]
        simp [hC]
    · rw [if_neg hB]
      rw [Set.mem_singleton_iff, eq_div_iff hB]
      constructor <;> intro H <;> linear_combination H
  · rw [if_neg hA]
    by_cases hD : 0 ≤ discrim A B C
    · rw [if_pos hD]
      have key2 := quadratic_eq_zero_iff hA (Real.mul_self_sqrt hD).symm x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro H
        exact key2.1 (by linear_combination H)
      · intro H
        linear_combination key2.2 H
    · rw [if_neg hD]
      simp only [Set.mem_empty_iff_false, iff_false]
      intro H
      apply hD
      have hd : discrim A B C = (2*A*x+B)^2 := by
        unfold discrim
        linear_combination (-4*A)*H
      rw [hd]
      exact sq_nonneg _

end OMA.Helper331545

theorem OMA.solution : type_of% @OMA.S_mo_331545.main := by
  intro a b c d e f h prev u next hh v w
  have hv : v = (next-prev)/(2*h) := rfl
  have hw : w = (next-2*u+prev)/h^2 := rfl
  clear_value v w
  have hh0 : h ≠ 0 := hh.ne'
  have h2 : (2*h) ≠ 0 := by positivity
  have hn : next = prev + 2*h*v := by
    rw [eq_div_iff h2] at hv
    linear_combination -hv
  have hw2 : w = 2*(prev-u)/h^2 + 2*v/h := by
    rw [hw, hn]
    field_simp
    try ring
  rw [hw2]
  have hiff : (∃ s ∈ OMA.S_mo_331545.slopes (a+2*b/h) (d+2*b*(prev-u)/h^2) (c*u+e*u^2+f),
      next = prev+2*h*s) ↔
      v ∈ OMA.S_mo_331545.slopes (a+2*b/h) (d+2*b*(prev-u)/h^2) (c*u+e*u^2+f) := by
    constructor
    · rintro ⟨s, hs, hns⟩
      have hsv : 2*h*(s - v) = 0 := by linear_combination hn - hns
      rcases mul_eq_zero.1 hsv with h1 | h1
      · exact absurd h1 h2
      · rwa [show v = s by linear_combination -h1]
    · intro hv'
      exact ⟨v, hv', hn⟩
  rw [hiff, ← OMA.Helper331545.key]
  constructor <;> intro H <;> linear_combination H
