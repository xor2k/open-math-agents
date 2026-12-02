import OMAStatements.S_mo_89496
import Mathlib

open scoped lp InnerProductSpace

namespace OMA.S_mo_89496

private theorem positive_span {E ι : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hT : IsSelfAdjoint T) (hb : ∀ i, T (b i) = a i • b i) :
    (Submodule.span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  unfold positiveSpace
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    let μ : {a : ℝ // 0 < a} := ⟨a i, hi⟩
    have hmem : b i ∈ Module.End.eigenspace T.toLinearMap (μ : ℝ) :=
      Module.End.mem_eigenspace_iff.mpr (hb i)
    rw [Module.End.eigenspace_def] at hmem
    exact Submodule.mem_iSup_of_mem μ hmem
  · refine Submodule.topologicalClosure_minimal _ (iSup_le ?_)
      (Submodule.isClosed_topologicalClosure _)
    intro μ x hx
    have hμ : x ∈ Module.End.eigenspace T.toLinearMap (μ : ℝ) := by
      rwa [Module.End.eigenspace_def]
    -- The positive spectral projection keeps the coordinates with positive eigenvalues.
    refine mem_closure_of_tendsto (b.hasSum_repr x) (Filter.Eventually.of_forall ?_)
    intro s
    apply Submodule.sum_mem
    intro i _
    by_cases hi : 0 < a i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hbi : b i ∈ Module.End.eigenspace T.toLinearMap (a i) :=
        Module.End.mem_eigenspace_iff.mpr (hb i)
      have hc : b.repr x i = 0 := by
        rw [b.repr_apply_apply]
        exact hT.isSymmetric.orthogonalFamily_eigenspaces
          (ne_of_lt (lt_of_le_of_lt (le_of_not_gt hi) μ.property)) ⟨b i, hbi⟩ ⟨x, hμ⟩
      simp [hc]

private theorem distinct_algebraic_spans :
    ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      Submodule.span ℝ (Set.range b) ≠ Submodule.span ℝ (Set.range b') := by
  classical
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  -- The coordinate basis consists of singletons (adapted from `C_hs` in proofs/mo-180419.lean).
  have hb (i : ℕ) : b i = lp.single 2 i (1 : ℝ) := by
    rw [← b.repr_symm_single]
    rfl
  have hfinite (x : ℓ²(ℕ, ℝ)) (hx : x ∈ Submodule.span ℝ (Set.range b)) :
      ∃ N : ℕ, ∀ n ≥ N, x n = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i + 1, fun n hn => by rw [hb]; exact lp.single_apply_ne _ _ _ (by omega)⟩
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      refine ⟨max N M, fun n hn => ?_⟩
      change x n + y n = 0
      rw [hN n ((le_max_left N M).trans hn), hM n ((le_max_right N M).trans hn), add_zero]
    | smul c x _ hx =>
      obtain ⟨N, hN⟩ := hx
      refine ⟨N, fun n hn => ?_⟩
      change c * x n = 0
      rw [hN n hn, mul_zero]
  let x : ℓ²(ℕ, ℝ) := ⟨fun n => (1 / 2 : ℝ) ^ n, by
    apply memℓp_gen
    have hg := summable_geometric_of_norm_lt_one
      (show ‖‖(1 / 2 : ℝ)‖ ^ 2‖ < 1 by norm_num)
    have hpow : (fun n : ℕ => ‖(1 / 2 : ℝ) ^ n‖ ^ ENNReal.toReal 2) =
        (fun n : ℕ => (‖(1 / 2 : ℝ)‖ ^ 2) ^ n) := by
      funext n
      rw [norm_pow, show ENNReal.toReal 2 = 2 by norm_num, Real.rpow_two,
        ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hpow]
    exact hg⟩
  have hx (n : ℕ) : x n ≠ 0 := pow_ne_zero n (by norm_num)
  have hx₀ : x ≠ 0 := by
    intro h
    apply hx 0
    rw [h]
    rfl
  let u : ℓ²(ℕ, ℝ) := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  have hun (n : ℕ) : u n ≠ 0 :=
    mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx₀)) (hx n)
  have ho : Orthonormal ℝ ((↑) : ({u} : Set ℓ²(ℕ, ℝ)) → ℓ²(ℕ, ℝ)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    obtain rfl := Set.mem_singleton_iff.mp hv
    obtain rfl := Set.mem_singleton_iff.mp hw
    simp [hu]
  obtain ⟨s, b', hs, hb'⟩ := ho.exists_hilbertBasis_extension
  refine ⟨ℕ, s, b, b', fun heq => ?_⟩
  have hu' : u ∈ Submodule.span ℝ (Set.range b') := by
    apply Submodule.subset_span
    exact ⟨⟨u, hs (Set.mem_singleton u)⟩, congrFun hb' _⟩
  rw [← heq] at hu'
  obtain ⟨N, hN⟩ := hfinite u hu'
  exact hun N (hN N le_rfl)

end OMA.S_mo_89496

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  constructor
  · intro E ι _ _ _ T b a
    exact OMA.S_mo_89496.positive_span T b a
  · exact OMA.S_mo_89496.distinct_algebraic_spans
