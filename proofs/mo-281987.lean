import OMAStatements.S_mo_281987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  refine ⟨?_, ?_⟩
  · intro H V _ _ y x u v hu hv
    obtain ⟨i0⟩ := ‹Nonempty H›
    obtain ⟨j0⟩ := ‹Nonempty V›
    constructor
    · rintro ⟨a, b, h⟩ i i' j j'
      have h1 := h i j; have h2 := h i j'; have h3 := h i' j; have h4 := h i' j'
      simp only [div_eq_mul_inv] at h1 h2 h3 h4
      linear_combination h1 - h2 - h3 + h4
    · intro hc
      refine ⟨fun i => y i / v j0 - x j0 / u i,
        fun j => (y i0 / v j0 - x j0 / u i0) + x j / u i0 - y i0 / v j, fun i j => ?_⟩
      have := hc i i0 j j0
      simp only [div_eq_mul_inv] at *
      linear_combination this
  · refine ⟨![0, 1], ![0, 1], ![1, Real.sqrt 2], ![1, Real.sqrt 2], ![0, 1], ![0, 1],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · simpa using irrational_sqrt_two
