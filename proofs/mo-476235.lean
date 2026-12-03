import OMAStatements.S_mo_476235
import Mathlib

open OMA.S_mo_476235
open Filter Topology
open scoped BigOperators InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma schauderTrace_finset_eq {L : SummationFilter ℕ}
    (b : GeneralSchauderBasis ℕ ℂ H L) (T : H →L[ℂ] H) (x y : ℕ → H)
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    (s : Finset ℕ) :
    (∑' k, ⟪y k, GeneralSchauderBasis.proj b s (x k)⟫_ℂ) =
      ∑ n ∈ s, b.coord n (T (b n)) := by
  have hsum : HasSum
      (fun k => ∑ n ∈ s, ⟪y k, b n⟫_ℂ * b.coord n (x k))
      (∑ n ∈ s, b.coord n (T (b n))) := by
    apply hasSum_sum
    intro n _
    simpa only [map_smul, smul_eq_mul] using
      (ContinuousLinearMap.hasSum (b.coord n) (hT (b n)))
  calc
    (∑' k, ⟪y k, GeneralSchauderBasis.proj b s (x k)⟫_ℂ) =
        ∑' k, ∑ n ∈ s, ⟪y k, b n⟫_ℂ * b.coord n (x k) := by
      apply tsum_congr
      intro k
      rw [GeneralSchauderBasis.proj_apply, inner_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [inner_smul_right, mul_comm]
    _ = _ := hsum.tsum_eq

lemma schauderTrace_tendsto {L : SummationFilter ℕ} {ι : Type*}
    (b : GeneralSchauderBasis ℕ ℂ H L) (T : H →L[ℂ] H) (x y : ℕ → H)
    (hs : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    (s : ι → Finset ℕ) (l : Filter ι) (C : ℝ)
    (hC : ∀ a, ‖GeneralSchauderBasis.proj b (s a)‖ ≤ C)
    (hproj : ∀ v : H,
      Tendsto (fun a => GeneralSchauderBasis.proj b (s a) v) l (𝓝 v)) :
    Tendsto (fun a => ∑ n ∈ s a, b.coord n (T (b n))) l
      (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  have hlim : Tendsto
      (fun a => ∑' k, ⟪y k, GeneralSchauderBasis.proj b (s a) (x k)⟫_ℂ)
      l (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun a k => ⟪y k, GeneralSchauderBasis.proj b (s a) (x k)⟫_ℂ)
      (g := fun k => ⟪y k, x k⟫_ℂ) (hs.mul_left C) ?_ ?_
    · intro k
      have hcont : Continuous (fun v : H => ⟪y k, v⟫_ℂ) :=
        (innerSL ℂ (y k)).continuous
      exact hcont.continuousAt.tendsto.comp (hproj (x k))
    · apply Eventually.of_forall
      intro a k
      let P := GeneralSchauderBasis.proj b (s a)
      change ‖⟪y k, P (x k)⟫_ℂ‖ ≤ C * (‖x k‖ * ‖y k‖)
      calc
        ‖⟪y k, P (x k)⟫_ℂ‖ ≤ ‖y k‖ * ‖P (x k)‖ :=
          norm_inner_le_norm (y k) (P (x k))
        _ ≤ ‖y k‖ * (‖P‖ * ‖x k‖) :=
          mul_le_mul_of_nonneg_left (P.le_opNorm (x k)) (norm_nonneg _)
        _ ≤ ‖y k‖ * (C * ‖x k‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _)) (norm_nonneg _)
        _ = C * (‖x k‖ * ‖y k‖) := by ring
  simpa only [schauderTrace_finset_eq b T x y hT] using hlim

end

theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T hT
  unfold IsTraceClass at hT
  obtain ⟨x, y, hs, hT⟩ := hT
  have hUnconditional (b : UnconditionalSchauderBasis ℕ ℂ H) :
      HasSum (fun n => b.coord n (T (b n))) (∑' k, ⟪y k, x k⟫_ℂ) := by
    obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, b.coord n (T (b n))) atTop
      (𝓝 (∑' k, ⟪y k, x k⟫_ℂ))
    exact schauderTrace_tendsto b T x y hs hT (fun s : Finset ℕ => s) atTop C hC
      (GeneralSchauderBasis.tendsto_proj b)
  have htrace : hilbertTrace e T = ∑' k, ⟪y k, x k⟫_ℂ := by
    simpa only [hilbertTrace, HilbertBasis.toUnconditionalSchauderBasis_coord,
      HilbertBasis.toUnconditionalSchauderBasis_basis, innerSL_apply_apply] using
      (hUnconditional e.toUnconditionalSchauderBasis).tsum_eq
  rw [htrace]
  refine ⟨?_, hUnconditional⟩
  intro b
  obtain ⟨C, hC⟩ := SchauderBasis.exists_norm_proj_le b
  exact schauderTrace_tendsto b T x y hs hT Finset.range atTop C hC
    (SchauderBasis.tendsto_proj b)
