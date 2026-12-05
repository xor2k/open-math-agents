import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1.H3 := by
  classical
  unfold H3
  intro I X _ _ v W B hBW a ha hker
  let T : Finset (I → ↥W) :=
    Finset.univ.filter fun t => Matrix.det (fun i j : I => v (t i).val j) = 0
  let liftTuple (t : I → ↥B) : I → ↥W :=
    fun i => ⟨(t i).val, hBW (t i).property⟩
  let includeTuple (t : I → ↥B) : ↥T := by
    refine ⟨liftTuple t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    let M : Matrix I I ℝ := fun i j => v (t i).val j
    change M.det = 0
    have hmul : M.mulVec a = 0 := by
      funext i
      change (∑ j, v (t i).val j * a j) = 0
      exact hker (t i).val (t i).property
    by_contra hdet
    exact ha (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  have hinj : Function.Injective includeTuple := by
    intro t u h
    funext i
    apply Subtype.ext
    exact congrArg (fun s : ↥T => (s.val i).val) h
  have hcard := Fintype.card_le_of_injective includeTuple hinj
  simp only [Fintype.card_fun, Fintype.card_coe] at hcard
  change (B.card : ℝ) ^ Fintype.card I ≤ (T.card : ℝ)
  exact_mod_cast hcard
