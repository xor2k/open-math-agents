import OMAStatements.S_mo_470143
import Mathlib

namespace H
open MeasureTheory Set Filter OMA.S_mo_470143
open scoped ENNReal Topology
noncomputable def c : ℝ := Real.sqrt 2 / 2
noncomputable def μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))
lemma c2 : c ^ 2 = 1/2 := by unfold c; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma cpos : 0 < c := by unfold c; positivity
instance : IsProbabilityMeasure μ := ⟨by
  simp [μ]; exact ENNReal.inv_two_add_inv_two⟩
lemma hmap : Measure.map (fun x : ℝ => -x) μ = μ := by
  simp only [μ, Measure.map_smul, Measure.map_add _ _ measurable_neg]
  rw [Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
lemma bad : μ {x | x ≠ c ∧ x ≠ -c} = 0 := by
  simp [μ, Measure.dirac_apply' _ (by measurability : MeasurableSet {x : ℝ | x ≠ c ∧ x ≠ -c})]
lemma hint1 : (∫ x, x ∂μ) = 0 := by
  simp only [μ, smul_add]
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp)) ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp [integral_smul_measure]
lemma hint2 : (∫ x, x^2 ∂μ) = 1/2 := by
  simp only [μ, smul_add]
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp)) ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp [integral_smul_measure, c2]; norm_num
lemma hbd : ∀ᵐ x ∂μ, |x| ≤ 1 := by
  rw [ae_iff]
  refine measure_mono_null ?_ bad
  intro x hx
  simp only [mem_setOf_eq, not_le] at hx ⊢
  have : |c| ≤ 1 := by
    rw [abs_of_pos cpos]; nlinarith [c2, cpos]
  constructor
  · rintro rfl; linarith
  · rintro rfl; rw [abs_neg] at hx; linarith
lemma latt {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i = c ∨ w i = -c) (j : ℕ) :
    ∃ k : ℤ, position w j = k * c := by
  induction j with
  | zero => exact ⟨0, by simp [position]⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    unfold position at hk ⊢
    rw [Finset.sum_range_succ, hk]
    by_cases h : j < n
    · rw [dif_pos h]
      rcases hw ⟨j, h⟩ with e | e <;> rw [e]
      · exact ⟨k + 1, by push_cast; ring⟩
      · exact ⟨k - 1, by push_cast; ring⟩
    · rw [dif_neg h]; exact ⟨k, by ring⟩
lemma step (t : ℕ) (ht : 1 ≤ t) (w : Fin (2*t^2) → ℝ) (hw : ∀ i, w i = c ∨ w i = -c)
    (hs : w ∈ survives (2*t^2 - 1)) : w ∈ survives (2*t^2) := by
  intro j hj hjn
  rcases Nat.lt_or_ge j (2*t^2) with h | h
  · exact hs j hj (by omega)
  have hj' : j = 2*t^2 := by omega
  subst hj'
  have h1 : 1 ≤ 2*t^2 := by have : 1 ≤ t^2 := Nat.one_le_pow _ _ ht; omega
  have h2 : 1 < 2*t^2 := by have : 1 ≤ t^2 := Nat.one_le_pow _ _ ht; omega
  have hp := hs (2*t^2-1) (by omega) le_rfl
  obtain ⟨k, hk⟩ := latt w hw (2*t^2-1)
  have hsucc : position w (2*t^2) = position w (2*t^2-1) + w ⟨2*t^2-1, by omega⟩ := by
    have := Finset.sum_range_succ (fun i => if h : i < 2*t^2 then w ⟨i,h⟩ else 0) (2*t^2-1)
    rw [Nat.sub_add_cancel h1, dif_pos (by omega)] at this
    exact this
  have hcast : ((2*t^2-1 : ℕ) : ℝ) = 2*(t:ℝ)^2 - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [hcast] at hp
  have hsq : (k*c)^2 ≤ 2*(t:ℝ)^2 - 1 := by
    rw [← hk]; have := sq_abs (position w (2*t^2-1)); rw [← this]
    calc |position w (2*t^2-1)|^2 ≤ (Real.sqrt (2*(t:ℝ)^2 - 1))^2 := by
          gcongr
      _ = _ := Real.sq_sqrt (by have : (1:ℝ) ≤ t := by exact_mod_cast ht
                                nlinarith)
  rw [mul_pow, c2] at hsq
  have hkI : k^2 ≤ 4*(t:ℤ)^2 - 2 := by
    have : ((k^2 : ℤ) : ℝ) ≤ ((4*(t:ℤ)^2 - 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hka : |k| ≤ 2*(t:ℤ) - 1 := by
    by_contra hc
    push_neg at hc
    have : (2*(t:ℤ))^2 ≤ |k|^2 := by
      have : 0 ≤ 2*(t:ℤ) := by positivity
      nlinarith
    rw [sq_abs] at this; nlinarith
  rw [abs_le] at hka
  apply Real.abs_le_sqrt
  rw [hsucc, hk]
  push_cast
  rcases hw ⟨2*t^2-1, by omega⟩ with e | e <;> rw [e]
  · have : ((k:ℝ)*c + c)^2 = ((k:ℝ)+1)^2 * c^2 := by ring
    rw [this, c2]
    have h1 : ((k:ℝ)+1)^2 ≤ (2*(t:ℝ))^2 := by
      have a1 : ((-(2*(t:ℤ)-1) : ℤ) : ℝ) ≤ k := by exact_mod_cast hka.1
      have a2 : (k:ℝ) ≤ ((2*(t:ℤ)-1 : ℤ) : ℝ) := by exact_mod_cast hka.2
      push_cast at a1 a2
      nlinarith
    nlinarith
  · have : ((k:ℝ)*c + -c)^2 = ((k:ℝ)-1)^2 * c^2 := by ring
    rw [this, c2]
    have h1 : ((k:ℝ)-1)^2 ≤ (2*(t:ℝ))^2 := by
      have a1 : ((-(2*(t:ℤ)-1) : ℤ) : ℝ) ≤ k := by exact_mod_cast hka.1
      have a2 : (k:ℝ) ≤ ((2*(t:ℤ)-1 : ℤ) : ℝ) := by exact_mod_cast hka.2
      push_cast at a1 a2
      nlinarith
    nlinarith
lemma mono {n : ℕ} (a b : ℕ) (h : a ≤ b) : (survives b : Set (Fin n → ℝ)) ⊆ survives a :=
  fun w hw j hj hja => hw j hj (le_trans hja h)
lemma loss0 (t : ℕ) (ht : 1 ≤ t) : loss μ (2*t^2) = 0 := by
  unfold loss
  rw [sub_eq_zero]
  simp only [Measure.real]
  congr 1
  apply le_antisymm
  · let B : Set (Fin (2*t^2) → ℝ) := ⋃ i, (fun w => w i) ⁻¹' {x | x ≠ c ∧ x ≠ -c}
    have hB : Measure.pi (fun _ : Fin (2*t^2) => μ) B = 0 :=
      measure_iUnion_null (fun i => Measure.pi_eval_preimage_null _ bad)
    calc _ ≤ Measure.pi (fun _ : Fin (2*t^2) => μ) (survives (2*t^2) ∪ B) := by
          apply measure_mono
          intro w hw
          by_cases hg : ∀ i, w i = c ∨ w i = -c
          · exact Or.inl (step t ht w hg hw)
          · push_neg at hg
            obtain ⟨i, hi⟩ := hg
            exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
      _ ≤ Measure.pi (fun _ : Fin (2*t^2) => μ) (survives (2*t^2)) := by
          refine (measure_union_le _ _).trans ?_
          rw [hB, add_zero]
  · exact measure_mono (mono _ _ (Nat.sub_le _ _))
end H
open MeasureTheory Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470143.main) := by
  intro hm
  obtain ⟨g, n₀, -, hg⟩ := hm H.μ inferInstance H.hmap H.hbd H.hint1 H.hint2
  have hn : 2 * (n₀+1)^2 ≥ n₀ := by nlinarith
  have := hg _ hn
  rw [H.loss0 (n₀+1) (by omega)] at this
  linarith [this.1, this.2]
