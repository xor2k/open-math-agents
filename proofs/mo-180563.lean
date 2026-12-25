import OMAStatements.S_mo_180563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180563.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e01 e02 e03 e12 e13 e23
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      funext i
      fin_cases i <;> simp [OMA.S_mo_180563.plane] <;> linarith
    · intro h
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      have h5 := congrFun h 5
      simp [OMA.S_mo_180563.plane] at h2 h3 h4 h5
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro a b
    have ha : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
    have hb : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
    have h1 : (a : ℝ) = ((a.den : ℝ) * b.den)⁻¹ * ((a.num * b.den : ℤ) : ℝ) := by
      rw [Rat.cast_def a]
      push_cast
      field_simp
    have h2 : (b : ℝ) = ((a.den : ℝ) * b.den)⁻¹ * ((b.num * a.den : ℤ) : ℝ) := by
      rw [Rat.cast_def b]
      push_cast
      field_simp
    refine ⟨((a.den : ℝ) * b.den)⁻¹, by positivity, a.num * b.den, b.num * a.den, ?_⟩
    generalize ((a.den : ℝ) * b.den)⁻¹ = t at *
    generalize a.num * (b.den : ℤ) = m at *
    generalize b.num * (a.den : ℤ) = n at *
    funext i
    fin_cases i <;> simp [OMA.S_mo_180563.plane] <;> linarith
  · intro a b ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + ε / 2 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show b < b + ε / 2 by linarith)
    refine ⟨q, r, fun i => ?_⟩
    rw [abs_lt]
    fin_cases i <;> simp [OMA.S_mo_180563.plane] <;> constructor <;> linarith
  · intro a b _ hirr t w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [OMA.S_mo_180563.plane] at h0 h1
    apply hirr
    have ht : t ≠ 0 := by
      rintro rfl
      simp_all
    refine ⟨w 1 / w 0, ?_⟩
    rw [h0, h1, mul_div_mul_left _ _ ht]
    push_cast
    rfl
  · rw [div_one]
    exact irrational_sqrt_two
