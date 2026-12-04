import OMAStatements.S_mo_105910

open OMA.S_mo_105910

namespace OMA.S_mo_105910

lemma residual_nonneg (p a v : Point3) (t : ℝ) :
    0 ≤ originalResidualSq p a v t := by
  unfold originalResidualSq normSq
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma residual_identity (p a v : Point3) (t : ℝ) :
    normSq v * originalResidualSq p a v t =
      perpSq p a v + (dot3 (p - a) v - t * normSq v) ^ 2 := by
  simp [normSq, originalResidualSq, perpSq, cross, dot3, Fin.sum_univ_three,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end OMA.S_mo_105910

theorem OMA.solution : type_of% @OMA.S_mo_105910.main := by
  intro n model anchor direction budget hv
  constructor
  · rintro ⟨pose, g, t, hc, hg, hb⟩
    refine ⟨pose, g, (fun i => Real.sqrt
      (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i))),
      hc, hg, ?_, hb⟩
    intro i
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (residual_nonneg _ _ _ _), residual_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro ⟨pose, g, s, hc, hg, hs, hb⟩
    let t : Fin n → ℝ := fun i =>
      dot3 (pose (g i) - anchor i) (direction i) / normSq (direction i)
    refine ⟨pose, g, t, hc, hg, le_trans ?_ hb⟩
    apply Finset.sum_le_sum
    intro i _
    have heq : normSq (direction i) *
        originalResidualSq (pose (g i)) (anchor i) (direction i) (t i) =
        perpSq (pose (g i)) (anchor i) (direction i) := by
      rw [residual_identity]
      simp [t, div_mul_cancel₀ _ (ne_of_gt (hv i))]
    have hmul := (hs i).2
    rw [← heq] at hmul
    have hle : originalResidualSq (pose (g i)) (anchor i) (direction i) (t i) ≤ s i ^ 2 := by
      by_contra! h
      exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left h (hv i))
    calc
      Real.sqrt (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i)) ≤
          Real.sqrt (s i ^ 2) := Real.sqrt_le_sqrt hle
      _ = s i := Real.sqrt_sq (hs i).1
