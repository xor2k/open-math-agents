import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H3 := by
  classical
  intro I _ _ V U v a hUV ha hzero
  let includeSample : (I → ↥U) → (I → ↥V) :=
    fun q i => ⟨(q i).val, hUV (q i).property⟩
  have hinj : Function.Injective includeSample := by
    intro q r h
    funext i
    apply Subtype.ext
    exact congrArg (fun s : I → ↥V => (s i).val) h
  have hdet (q : I → ↥U) :
      Matrix.det (fun i => v (includeSample q i).val) = 0 := by
    let M : Matrix I I ℝ := fun i => v (includeSample q i).val
    have hkernel : M.mulVec a = 0 := by
      funext i
      rw [Matrix.mulVec_apply_eq_sum]
      change (∑ k : I, v (q i).val k * a k) = 0
      simpa only [mul_comm] using hzero (q i).val (q i).property
    change M.det = 0
    by_contra h
    exact ha (Matrix.eq_zero_of_mulVec_eq_zero (M := M) h hkernel)
  calc
    U.card ^ Fintype.card I = (Finset.univ : Finset (I → ↥U)).card := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn includeSample ?_ ?_
      · intro q _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet q⟩
      · intro q _ r _ h
        exact hinj h
