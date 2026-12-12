import OMAStatements.S_mo_507092
import Mathlib.Logic.Denumerable

theorem OMA.solution : type_of% @OMA.S_mo_507092.main := by
  classical
  intro H _ _ _ _ V hV hinf
  have : CompleteSpace V := hV.completeSpace_coe
  refine ⟨inferInstance, ?_⟩
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ V
  have : Infinite w := by
    refine ⟨fun h => hinf ?_⟩
    let := Fintype.ofFinite w
    exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  have : DiscreteTopology w := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun i => ?_
    have hc : Continuous (b : w → V) := by
      rw [hb]
      exact continuous_subtype_val
    have he : ({i} : Set w) = {j | inner ℝ (b i) (b j) ≠ 0} := by
      ext j
      by_cases h : i = j
      · subst j
        change i = i ↔ inner ℝ (b i) (b i) ≠ 0
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
        simp
      · change j = i ↔ inner ℝ (b i) (b j) ≠ 0
        rw [b.orthonormal.inner_eq_zero h]
        simp [Ne.symm h]
    rw [he]
    exact isOpen_ne_fun (continuous_const.inner hc) continuous_const
  have : Countable w := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let e : ℕ ≃ w := Classical.choice (inferInstance : Nonempty (ℕ ≃ w))
  refine ⟨(HilbertBasis.mk (b.orthonormal.comp e e.injective) ?_).repr⟩
  rw [e.surjective.range_comp, b.dense_span]
