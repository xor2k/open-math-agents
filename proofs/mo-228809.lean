import OMAStatements.S_mo_228809
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_228809.main := by
  intro F E _ _ _ _ fk φk lam C₁ C₂ hf hφ hl
  let t (x : F) (y : E) (k : ℕ) := lam k * fk k x * φk k y
  have bound (x : F) (y : E) (k : ℕ) :
      ‖t x y k‖ ≤ |lam k| * C₁ * C₂ * (‖x‖ * ‖y‖) := by
    have hx := (fk k).le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right (hf k) (norm_nonneg x))
    have hy := (φk k).le_opNorm y |>.trans
      (mul_le_mul_of_nonneg_right (hφ k) (norm_nonneg y))
    unfold t
    rw [norm_mul, norm_mul, Real.norm_eq_abs (lam k)]
    calc
      _ ≤ |lam k| * (C₁ * ‖x‖) * (C₂ * ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hx))
      _ = _ := by ring
  have major (x : F) (y : E) :=
    ((hl.hasSum.mul_right C₁).mul_right C₂).mul_right (‖x‖ * ‖y‖)
  have hs (x : F) (y : E) : Summable (t x y) :=
    Summable.of_norm_bounded (major x y).summable (bound x y)
  let B : F →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ∑' k, t x y k)
    (by
      intro x z y
      rw [← (hs x y).tsum_add (hs z y)]
      apply tsum_congr
      intro k
      simp only [t, map_add, mul_add, add_mul])
    (by
      intro c x y
      rw [smul_eq_mul, ← (hs x y).tsum_mul_left c]
      apply tsum_congr
      intro k
      simp only [t, map_smul, smul_eq_mul]
      ring)
    (by
      intro x y z
      rw [← (hs x y).tsum_add (hs x z)]
      apply tsum_congr
      intro k
      simp only [t, map_add, mul_add])
    (by
      intro c x y
      rw [smul_eq_mul, ← (hs x y).tsum_mul_left c]
      apply tsum_congr
      intro k
      simp only [t, map_smul, smul_eq_mul]
      ring)
  refine ⟨TensorProduct.lift B, fun x y => ⟨hs x y, ?_⟩, ?_⟩
  · rw [TensorProduct.lift.tmul]
    rfl
  · intro n f φ
    rw [map_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [TensorProduct.lift.tmul, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (major (f i) (φ i)) (bound (f i) (φ i))
