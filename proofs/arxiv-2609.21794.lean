import OMAStatements.S_arxiv_2609_21794
import Mathlib

open OMA.S_arxiv_2609_21794
open MeasureTheory intervalIntegral Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hc ht0 ht1 hf0 hf1
  have hgap : 0 < 1 - t := sub_pos.mpr ht1
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hmid : t ∈ Icc 0 1 := ⟨ht0.le, ht1.le⟩
  have hleft : ∀ x ∈ Icc 0 t, x * (f t / t) ≤ f x := by
    intro x hx
    have hb : 0 ≤ x / t := div_nonneg hx.1 ht0.le
    have ha : 0 ≤ 1 - x / t := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ ht0).2 (by simpa only [one_mul] using hx.2)
    have hab : (1 - x / t) + x / t = 1 := by ring
    have hpoint : (1 - x / t) * 0 + (x / t) * t = x := by
      simp only [mul_zero, zero_add, div_mul_cancel₀ x ht0.ne']
    have h := hc.2 hzero hmid ha hb hab
    simp only [smul_eq_mul, hpoint] at h
    calc
      x * (f t / t) = (x / t) * f t := by ring
      _ ≤ (1 - x / t) * f 0 + (x / t) * f t :=
        le_add_of_nonneg_left (mul_nonneg ha hf0)
      _ ≤ f x := h
  have hright : ∀ x ∈ Icc t 1, (1 - x) * (f t / (1 - t)) ≤ f x := by
    intro x hx
    have ha : 0 ≤ (1 - x) / (1 - t) :=
      div_nonneg (sub_nonneg.mpr hx.2) hgap.le
    have hb : 0 ≤ 1 - (1 - x) / (1 - t) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hgap).2
      simpa only [one_mul] using sub_le_sub_left hx.1 (1 : ℝ)
    have hab : (1 - x) / (1 - t) + (1 - (1 - x) / (1 - t)) = 1 := by
      ring
    have hpoint :
        ((1 - x) / (1 - t)) * t + (1 - (1 - x) / (1 - t)) * 1 = x := by
      calc
        _ = 1 - ((1 - x) / (1 - t)) * (1 - t) := by ring
        _ = x := by rw [div_mul_cancel₀ (1 - x) hgap.ne'] <;> ring
    have h := hc.2 hmid hone ha hb hab
    simp only [smul_eq_mul, hpoint] at h
    calc
      (1 - x) * (f t / (1 - t)) = ((1 - x) / (1 - t)) * f t := by ring
      _ ≤ ((1 - x) / (1 - t)) * f t + (1 - (1 - x) / (1 - t)) * f 1 :=
        le_add_of_nonneg_right (mul_nonneg hb hf1)
      _ ≤ f x := h
  have hfleft : IntervalIntegrable f volume 0 t := hf.intervalIntegrable 0 t
  have hfright : IntervalIntegrable f volume t 1 := hf.intervalIntegrable t 1
  have hcleft : Continuous (fun x : ℝ => x * (f t / t)) :=
    continuous_id.mul continuous_const
  have hcbase : Continuous (fun x : ℝ => 1 - x) :=
    continuous_const.sub continuous_id
  have hcright : Continuous (fun x : ℝ => (1 - x) * (f t / (1 - t))) :=
    hcbase.mul continuous_const
  have harea (w : ℝ) (hw : w ≠ 0) : (w ^ 2 / 2) * (f t / w) = w * f t / 2 := by
    calc
      _ = (w / 2) * ((f t / w) * w) := by ring
      _ = _ := by rw [div_mul_cancel₀ (f t) hw] <;> ring
  have hleft_base : (∫ x in (0 : ℝ)..t, x) = t ^ 2 / 2 := by
    rw [integral_id] <;> ring
  have hright_base : (∫ x in t..(1 : ℝ), 1 - x) = (1 - t) ^ 2 / 2 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume t 1 :=
      continuous_const.intervalIntegrable t 1
    have hid : IntervalIntegrable (fun x : ℝ => x) volume t 1 :=
      continuous_id.intervalIntegrable t 1
    calc
      (∫ x in t..(1 : ℝ), 1 - x) =
          (∫ _ in t..(1 : ℝ), (1 : ℝ)) - (∫ x in t..(1 : ℝ), x) :=
        intervalIntegral.integral_sub hconst hid
      _ = (1 - t) ^ 2 / 2 := by rw [integral_one, integral_id] <;> ring
  have hleft_area : (∫ x in (0 : ℝ)..t, x * (f t / t)) = t * f t / 2 := by
    calc
      _ = (∫ x in (0 : ℝ)..t, x) * (f t / t) :=
        intervalIntegral.integral_mul_const (f t / t) (fun x : ℝ => x)
      _ = _ := by rw [hleft_base, harea t ht0.ne']
  have hright_area :
      (∫ x in t..(1 : ℝ), (1 - x) * (f t / (1 - t))) = (1 - t) * f t / 2 := by
    calc
      _ = (∫ x in t..(1 : ℝ), 1 - x) * (f t / (1 - t)) :=
        intervalIntegral.integral_mul_const (f t / (1 - t)) (fun x : ℝ => 1 - x)
      _ = _ := by rw [hright_base, harea (1 - t) hgap.ne']
  have hleft_int : t * f t / 2 ≤ ∫ x in (0 : ℝ)..t, f x := by
    rw [← hleft_area]
    exact intervalIntegral.integral_mono_on ht0.le (hcleft.intervalIntegrable 0 t) hfleft hleft
  have hright_int : (1 - t) * f t / 2 ≤ ∫ x in t..(1 : ℝ), f x := by
    rw [← hright_area]
    exact intervalIntegral.integral_mono_on ht1.le (hcright.intervalIntegrable t 1) hfright hright
  calc
    f t / 2 = t * f t / 2 + (1 - t) * f t / 2 := by ring
    _ ≤ (∫ x in (0 : ℝ)..t, f x) + (∫ x in t..(1 : ℝ), f x) :=
      add_le_add hleft_int hright_int
    _ = ∫ x in (0 : ℝ)..1, f x :=
      intervalIntegral.integral_add_adjacent_intervals hfleft hfright
