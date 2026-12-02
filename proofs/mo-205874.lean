import OMAStatements.S_mo_205874
import Mathlib

namespace OMA.S_mo_205874.Aux
open MeasureTheory Metric Filter Topology

/-- algebraic core -/
lemma alg (n : ℕ) (p c r : ℝ) (hp : 1 ≤ p) (hc : 0 < c) (hr : 0 < r) :
    (2 * r) ^ (-((n : ℝ) / p)) * (c * r ^ n / 2) ^ (1 / p) = (c / 2) ^ (1 / p) * 2 ^ (-((n : ℝ) / p)) := by
  have hp0 : 0 < p := by linarith
  have e1 : (2 * r) ^ (-((n : ℝ) / p)) = 2 ^ (-((n : ℝ) / p)) * r ^ (-((n : ℝ) / p)) :=
    Real.mul_rpow (by norm_num) hr.le
  have e2 : (c * r ^ n / 2) = (c / 2) * r ^ n := by ring
  have e3 : (c / 2 * r ^ n) ^ (1 / p) = (c / 2) ^ (1 / p) * (r ^ n) ^ (1 / p) :=
    Real.mul_rpow (by positivity) (by positivity)
  have e4 : (r ^ n) ^ (1 / p) = r ^ ((n : ℝ) / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; ring
  have e5 : r ^ (-((n : ℝ) / p)) * r ^ ((n : ℝ) / p) = 1 := by
    rw [← Real.rpow_add hr]; simp
  rw [e1, e2, e3, e4]
  calc _ = (c / 2) ^ (1 / p) * 2 ^ (-((n : ℝ) / p)) * (r ^ (-((n : ℝ) / p)) * r ^ ((n : ℝ) / p)) := by ring
    _ = _ := by rw [e5, mul_one]


lemma half (a b : ENNReal) (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (h : (1 / 2 : ENNReal) < a / b) :
    b.toReal / 2 < a.toReal ∨ a = ⊤ := by
  by_cases hat : a = ⊤
  · exact Or.inr hat
  left
  have h2 : (1 / 2 : ENNReal) * b < a := by
    exact ENNReal.mul_lt_of_lt_div h
  have := ENNReal.toReal_strict_mono hat h2
  rw [ENNReal.toReal_mul] at this
  simpa [div_eq_inv_mul, ENNReal.toReal_inv, mul_comm] using this


lemma core (n : ℕ) (p : ℝ) (hp : 1 ≤ p) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ (x : EuclideanSpace ℝ (Fin n)) (r t : ℝ), 0 < r → 0 < t →
      r ^ (-((n : ℝ) / p)) *
        (t * (MeasureTheory.volume (Metric.ball x r ∩ {y | t < |f y|})).toReal ^ (1 / p)) ≤ C) :
    ∃ M : ℝ, ∀ᵐ y ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
      |f y| ≤ M := by
  have hp0 : 0 < p := by linarith
  set c : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hc
  have hcpos : 0 < c := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set K : ℝ := (c / 2) ^ (1 / p) * 2 ^ (-((n : ℝ) / p)) with hK
  have hKpos : 0 < K := by positivity
  set T : ℝ := max 1 (C / K + 1) with hT
  have hT0 : 0 < T := lt_max_of_lt_left one_pos
  have hTK : C / K < T := lt_max_of_lt_right (by linarith)
  refine ⟨T, ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin n)) := {y | T < |f y|} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hf.abs
  have h0 : volume S = 0 := by
    by_contra hne
    have hne' : (volume.restrict S) ≠ 0 := by
      rwa [Ne, Measure.restrict_eq_zero]
    have := ae_neBot.2 hne'
    obtain ⟨x, hx⟩ := (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure (EuclideanSpace ℝ (Fin n))) S).exists
    have hev := hx.eventually (lt_mem_nhds (show (1 / 2 : ENNReal) < 1 by
      rw [one_div]; exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two))
    obtain ⟨r, hr1, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hr : 0 < r := hr0
    have hcb : volume (closedBall x r) = ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin]
    have hb0 : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr).ne'
    have hbt : volume (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
    rcases half _ _ hb0 hbt hr1 with h1 | h1
    · have hsub : S ∩ closedBall x r ⊆ ball x (2 * r) ∩ {y | T < |f y|} := by
        intro y hy
        refine ⟨?_, hy.1⟩
        have := hy.2
        rw [mem_closedBall] at this
        rw [mem_ball]; linarith
      have hmono := ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (x := x) (r := 2 * r)).ne (measure_mono Set.inter_subset_left)) (measure_mono hsub)
      have hvol : (volume (closedBall x r)).toReal = c * r ^ n := by
        rw [hcb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
      have hlow : c * r ^ n / 2 ≤ (volume (ball x (2 * r) ∩ {y | T < |f y|})).toReal := by
        rw [hvol] at h1; linarith
      have hh := hC x (2 * r) T (by linarith) hT0
      have hpow : (c * r ^ n / 2) ^ (1 / p) ≤
          (volume (ball x (2 * r) ∩ {y | T < |f y|})).toReal ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hlow (by positivity)
      have h2r : 0 < (2 * r) ^ (-((n : ℝ) / p)) := by positivity
      have : (2 * r) ^ (-((n : ℝ) / p)) * (T * (c * r ^ n / 2) ^ (1 / p)) ≤ C := by
        refine le_trans ?_ hh
        apply mul_le_mul_of_nonneg_left _ h2r.le
        exact mul_le_mul_of_nonneg_left hpow hT0.le
      have e := alg n p c r hp hcpos hr
      have : T * K ≤ C := by
        calc T * K = (2 * r) ^ (-((n : ℝ) / p)) * (T * (c * r ^ n / 2) ^ (1 / p)) := by
              rw [hK, ← e]; ring
          _ ≤ C := this
      have : T ≤ C / K := by rw [le_div_iff₀ hKpos]; exact this
      linarith
    · exact absurd h1 (ne_top_of_le_ne_top hbt (measure_mono Set.inter_subset_right))
  rw [ae_iff]
  convert h0 using 2
  ext y; simp [hS]

end OMA.S_mo_205874.Aux

theorem OMA.solution : type_of% @OMA.S_mo_205874.main := by
  intro n p hp f hf ⟨C, hC⟩
  exact OMA.S_mo_205874.Aux.core n p hp f hf C hC
