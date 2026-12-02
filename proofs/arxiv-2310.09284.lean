import OMAStatements.S_arxiv_2310_09284
import Mathlib

namespace H2310
open OMA.S_arxiv_2310_09284 MeasureTheory
noncomputable def g (u : ℝ) (b : Bool) : ℝ := if b then u else 1 - u
instance berFin (u : ℝ) : IsFiniteMeasure (ber u) := ⟨by simp [ber]⟩
lemma ber_single (u : ℝ) (b : Bool) : ber u {b} = ENNReal.ofReal (g u b) := by
  cases b <;> simp [ber, g]
lemma P_single (m : ℕ) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (x : Fin m → Bool) :
    P m u {x} = ENNReal.ofReal (∏ i, g u (x i)) := by
  rw [P, ← Set.univ_pi_singleton, Measure.pi_pi]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · simp [ber_single]
  · intro i _; unfold g; split_ifs <;> linarith
lemma factor (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1) (b : Bool) :
    g w b = (1 - w) / (1 - u) * Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if b then (1:ℝ) else 0)) * g u b := by
  have h1 : (0:ℝ) < 1 - u := by linarith
  have h2 : (0:ℝ) < 1 - w := by linarith
  cases b
  · simp [g]; field_simp
  · simp only [g, if_true, mul_one]
    rw [Real.exp_sub, Real.exp_log (div_pos hw0 h2), Real.exp_log (div_pos hu0 h1)]
    field_simp
lemma dens_eq (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1) (x : Fin m → Bool) :
    ∏ i, g w (x i) = dens m u w x * ∏ i, g u (x i) := by
  rw [dens, Finset.mul_sum, Real.exp_sum]
  have : ((1 - w) / (1 - u)) ^ m = ∏ _i : Fin m, (1 - w) / (1 - u) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => factor u w hu0 hu1 hw0 hw1 (x i))
lemma wd (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  rw [Measure.ext_iff_singleton]
  intro x
  rw [withDensity_apply _ (MeasurableSet.singleton x), Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac, P_single m w hw0 hw1, P_single m u hu0 hu1, dens_eq m u w hu0 hu1 hw0 hw1,
    ENNReal.ofReal_mul]
  · rw [smul_eq_mul, mul_comm]
  · unfold dens; positivity
end H2310
open H2310 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu0 hu1 hw0 hw1
  refine ⟨wd m u w hu0 hu1 hw0 hw1, ?_, ?_⟩
  · rw [wd m u w hu0 hu1 hw0 hw1]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
  · rw [wd m w u hw0 hw1 hu0 hu1]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
