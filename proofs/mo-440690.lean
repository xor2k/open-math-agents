import OMAStatements.S_mo_440690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440690.main := by
  intro R _ φ p Nyg
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Ideal.eq_top_iff_one _).2 ?_
    change p ^ 0 ∣ φ 1
    simp
  · intro r s h x hx
    change p ^ s ∣ φ x at hx
    change p ^ r ∣ φ x
    exact (pow_dvd_pow p h).trans hx
  · intro r s x y hx hy
    change p ^ r ∣ φ x at hx
    change p ^ s ∣ φ y at hy
    change p ^ (r + s) ∣ φ (x * y)
    rw [map_mul, pow_add]
    exact mul_dvd_mul hx hy
  · intro h r
    refine (Ideal.span_singleton_le_iff_mem _).2 ?_
    change p ^ r ∣ φ (p ^ r)
    rw [map_pow]
    exact pow_dvd_pow_of_dvd h r
