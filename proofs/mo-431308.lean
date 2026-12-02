import OMAStatements.S_mo_431308
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_431308.Aux

noncomputable def kk (n : ℕ) (t : ℝ) : ℂ := if t < 1 / ((n : ℝ) + 1) then ((n : ℂ) + 1) else 0

lemma kk_eq (n : ℕ) : kk n = (Iio (1 / ((n : ℝ) + 1))).indicator (fun _ => ((n : ℂ) + 1)) := by
  funext t; simp [kk, Set.indicator]

lemma kk_norm (n : ℕ) : (fun t => ‖kk n t‖) =
    (Iio (1 / ((n : ℝ) + 1))).indicator (fun _ => ((n : ℝ) + 1)) := by
  funext t; simp only [kk, Set.indicator, mem_Iio]
  split_ifs
  · have : (0:ℝ) ≤ n + 1 := by positivity
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, this]
  · simp

lemma tail_zero (n : ℕ) (δ : ℝ) (h : 1 / ((n : ℝ) + 1) ≤ δ) :
    OMA.S_mo_431308.tail kk n δ = 0 := by
  unfold OMA.S_mo_431308.tail
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have h1 : δ < |t| := ht.2.1
  have h0 : 0 ≤ t := ht.1.1
  rw [abs_of_nonneg h0] at h1
  rw [one_div] at h
  simp [kk]
  intro h2
  linarith

lemma int_one (n : ℕ) : ∫ t in Ico (0 : ℝ) 1, ‖kk n t‖ = 1 := by
  rw [kk_norm, setIntegral_indicator measurableSet_Iio]
  have hp : (0:ℝ) < n + 1 := by positivity
  have hs : Ico (0:ℝ) 1 ∩ Iio (1 / ((n : ℝ) + 1)) = Ico 0 (1 / ((n : ℝ) + 1)) := by
    ext t; simp only [mem_inter_iff, mem_Ico, mem_Iio]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hp]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by linarith⟩, b⟩
  rw [hs, setIntegral_const]
  simp [Measure.real]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

end OMA.S_mo_431308.Aux

open OMA.S_mo_431308 OMA.S_mo_431308.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨kk, 1/2, ⟨?_, ?_, ⟨1, ?_⟩, ?_⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro n
    rw [kk_eq]
    exact (integrableOn_const (by simp)).indicator measurableSet_Iio
  · intro n
    rw [kk_eq, setIntegral_indicator measurableSet_Iio]
    have hp : (0:ℝ) < n + 1 := by positivity
    have hs : Ico (0:ℝ) 1 ∩ Iio (1 / ((n : ℝ) + 1)) = Ico 0 (1 / ((n : ℝ) + 1)) := by
      ext t; simp only [mem_inter_iff, mem_Ico, mem_Iio]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hp]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, by linarith⟩, b⟩
    rw [hs, setIntegral_const]
    simp [Measure.real]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
  · intro n; exact (int_one n).le
  · intro δ hδ
    have hδ0 : 0 < δ := hδ.1
    have ev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ge_mem_nhds hδ0)
      exact this
    exact tendsto_const_nhds.congr' (ev.mono fun n hn => (tail_zero n δ hn).symm)
  · intro δ hδ
    have ev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ δ n := by
      filter_upwards [hδ, eventually_ge_atTop 1] with n hn h1
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
      have hs : ((n : ℝ) ^ ((1:ℝ)/2)) ≤ n + 1 := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n), Real.sqrt_nonneg (n:ℝ)]
      have hp : (0:ℝ) < (n : ℝ) ^ ((1:ℝ)/2) := by positivity
      have : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) ^ ((1:ℝ)/2) := one_div_le_one_div_of_le hp hs
      exact this.trans hn.1.le
    exact tendsto_const_nhds.congr' (ev.mono fun n hn => (tail_zero n (δ n) hn).symm)
