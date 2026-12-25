import OMAStatements.S_mo_123022
import Mathlib

open OMA.S_mo_123022

theorem OMA.solution : type_of% @OMA.S_mo_123022.main := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · -- (1) Binomial count and 25/12 < 11/4
    refine ⟨by decide, fun n hn => ?_⟩
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    linarith
  · -- (2) Exact 3D unit-ball kissing number volume bound k <= 26 via Lebesgue measure
    intro k x hnorm hsep
    let c : Fin (k + 1) → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 x
    let B : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin 3)) := fun i => Metric.ball (c i) 1
    have hdisj : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      refine Metric.ball_disjoint_ball ?_
      change 1 + 1 ≤ dist (c i) (c j)
      rw [dist_eq_norm]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => simp only [c, Fin.cons_zero, Fin.cons_succ, zero_sub, norm_neg, hnorm j']; norm_num
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp only [c, Fin.cons_zero, Fin.cons_succ, sub_zero, hnorm i']; norm_num
        | succ j' =>
          have hne : i' ≠ j' := fun h => hij (congr_arg Fin.succ h)
          simp only [c, Fin.cons_succ]
          linarith [hsep i' j' hne]
    have hsub : (⋃ i : Fin (k + 1), B i) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
      intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      rw [Metric.mem_ball, dist_eq_norm] at hi ⊢
      have hci : ‖c i‖ ≤ 2 := by
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [c]
        · simp [c, hnorm i']
      have htri : ‖y - 0‖ ≤ ‖y - c i‖ + ‖c i‖ := by
        simpa [sub_zero] using norm_add_le (y - c i) (c i)
      linarith
    have hmeas : ∀ i : Fin (k + 1), MeasurableSet (B i) := fun i =>
      Metric.isOpen_ball.measurableSet
    have hvol_le : (∑ i : Fin (k + 1), MeasureTheory.volume (B i)) ≤
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) := by
      calc (∑ i : Fin (k + 1), MeasureTheory.volume (B i))
          = ∑' i : Fin (k + 1), MeasureTheory.volume (B i) := (tsum_fintype _).symm
        _ = MeasureTheory.volume (⋃ i : Fin (k + 1), B i) :=
            (MeasureTheory.measure_iUnion hdisj hmeas).symm
        _ ≤ MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) :=
            MeasureTheory.measure_mono hsub
    have hvol_scale : ∀ (a : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 ≤ r →
        MeasureTheory.volume (Metric.ball a r) =
          ENNReal.ofReal (r ^ 3) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      intro a r hr
      have h := MeasureTheory.Measure.addHaar_ball MeasureTheory.volume a hr
      rwa [finrank_euclideanSpace_fin] at h
    have hsum_eq : (∑ i : Fin (k + 1), MeasureTheory.volume (B i)) =
        ((k + 1 : ℕ) : ENNReal) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have heach : ∀ i : Fin (k + 1), MeasureTheory.volume (B i) =
          MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun i => by
        have := hvol_scale (c i) 1 zero_le_one
        simp [B] at this ⊢
      simp_rw [heach]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hvol3 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) =
        ((27 : ℕ) : ENNReal) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have := hvol_scale 0 3 (by norm_num)
      rw [this]; norm_num
    rw [hsum_eq, hvol3] at hvol_le
    have hpos : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 :=
      (Metric.measure_ball_pos MeasureTheory.volume 0 one_pos).ne'
    have htop : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ ⊤ :=
      (Metric.isBounded_ball.measure_lt_top).ne
    have hle_enn : ((k + 1 : ℕ) : ENNReal) ≤ ((27 : ℕ) : ENNReal) := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hvol_le (ENNReal.mul_lt_mul_left hpos htop hlt)
    have hle_nat : k + 1 ≤ 27 := by exact_mod_cast hle_enn
    omega
  · -- (3) H^2 x R fibered volume formula
    intro g L hg hL
    have hpi : 0 < Real.pi := Real.pi_pos
    have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    exact ⟨by ring, mul_pos (mul_pos (by positivity) (by linarith)) hL⟩
