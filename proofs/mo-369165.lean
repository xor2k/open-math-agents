import OMAStatements.S_mo_369165
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  rintro ⟨g, hg⟩
  have h1 := hg 0 (fun _ => 1) (by simpa using (MeasureTheory.MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume)) (fun x => rfl)
    (by
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := ⟨by simp⟩
      exact memLp_const 1)
  have hint : Integrable g volume := by simpa using h1.1
  have h1v : ∫ x, g x = 1 := by simpa using h1.2
  have key : ∀ n : ℕ, ∫ x in (-(n:ℝ))..n, g x = 0 := by
    intro n
    have hm : MemLp (Set.indicator (Set.Icc (-(n:ℝ)) n) (fun _ => (1:ℝ))) 2 volume := by
      apply memLp_indicator_const 2 measurableSet_Icc
      right; simp
    have := hg _ (fun _ => 0) hm (fun x => rfl) (by simpa using (MeasureTheory.MemLp.zero : MemLp (0 : ℝ → ℝ) 2 (volume.restrict (Set.Ioc (0:ℝ) 1))))
    have h2 := this.2
    simp only [add_zero, mul_zero, integral_zero] at h2
    have : ∫ x, g x * Set.indicator (Set.Icc (-(n:ℝ)) n) (fun _ => (1:ℝ)) x = ∫ x in Set.Icc (-(n:ℝ)) n, g x := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext x
      by_cases hx : x ∈ Set.Icc (-(n:ℝ)) n <;> simp [hx]
    rw [this] at h2
    rw [intervalIntegral.integral_of_le (by have := n.cast_nonneg (α := ℝ); linarith), ← integral_Icc_eq_integral_Ioc]
    exact h2
  have ht := intervalIntegral_tendsto_integral hint (l := Filter.atTop) (a := fun n : ℕ => -(n:ℝ)) (b := fun n : ℕ => (n:ℝ))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  simp only [key] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  rw [h1v] at this
  norm_num at this
