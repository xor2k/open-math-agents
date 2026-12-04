import OMAStatements.S_mo_275291

open OMA.S_mo_275291
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_275291.main := by
  intro X H _ _ _ t₀ A B hB D hD T hdense hbound
  obtain ⟨M, hM, hbound⟩ := hbound
  let F : X → H →L[ℂ] H := fun t => B t - B t₀
  have hleft (t : X) (u : D) : B t (T t u) = (u : H) :=
    hB t ⟨(u : H), hD t u.property⟩
  have hdiff (t : X) (u : D) : F t (T t₀ u) = B t (T t₀ u - T t u) := by
    change B t (T t₀ u) - B t₀ (T t₀ u) = _
    rw [map_sub, hleft t₀ u, hleft t u]
  constructor
  · intro hcont y
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    let C : ℝ := 2 * M + ‖B t₀‖ + 1
    have hC : 0 < C := by dsimp [C]; positivity
    let δ : ℝ := ε / C
    have hδ : 0 < δ := div_pos hε hC
    have hδε : δ * C = ε := div_mul_cancel₀ ε hC.ne'
    have hy := Metric.mem_closure_iff.mp (hdense y) δ hδ
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hy
    have hyu : ‖y - T t₀ u‖ ≤ δ := by
      exact le_of_lt (by simpa only [dist_eq_norm] using hu)
    have htcont := Metric.tendsto_nhds.1 (hcont u) δ hδ
    filter_upwards [hbound, htcont] with t ht ht'
    have htu : ‖T t₀ u - T t u‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact ht'.le
    have hFt : ‖F t‖ ≤ M + ‖B t₀‖ :=
      (norm_sub_le _ _).trans (add_le_add ht le_rfl)
    have hnear : ‖F t (y - T t₀ u)‖ ≤ (M + ‖B t₀‖) * δ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hFt hyu (norm_nonneg _) (by positivity))
    have hrange : ‖F t (T t₀ u)‖ ≤ M * δ := by
      rw [hdiff]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ht htu (norm_nonneg _) hM.le)
    rw [dist_eq_norm]
    change ‖F t y‖ < ε
    calc
      ‖F t y‖ = ‖F t (y - T t₀ u) + F t (T t₀ u)‖ := by
        rw [← map_add, sub_add_cancel]
      _ ≤ ‖F t (y - T t₀ u)‖ + ‖F t (T t₀ u)‖ := norm_add_le _ _
      _ ≤ (M + ‖B t₀‖) * δ + M * δ := add_le_add hnear hrange
      _ < ε := by
        dsimp [C] at hδε
        nlinarith
  · intro hrel
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    let η : ℝ := ε / (M + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    have hηε : η * (M + 1) = ε := div_mul_cancel₀ ε (by positivity)
    filter_upwards [hbound, hrel η hη] with t ht ht'
    have hrange (u : D) : ‖F t (T t₀ u)‖ ≤ (M * η) * ‖T t₀ u‖ := by
      have hu : ‖T t₀ u - T t u‖ ≤ η * ‖T t₀ u‖ := by
        rw [norm_sub_rev]
        exact ht' u
      rw [hdiff]
      calc
        ‖B t (T t₀ u - T t u)‖ ≤ ‖B t‖ * ‖T t₀ u - T t u‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (η * ‖T t₀ u‖) := mul_le_mul ht hu (norm_nonneg _) hM.le
        _ = (M * η) * ‖T t₀ u‖ := (mul_assoc _ _ _).symm
    have hclosed : IsClosed {z : H | ‖F t z‖ ≤ (M * η) * ‖z‖} :=
      isClosed_le (F t).continuous.norm (continuous_const.mul continuous_norm)
    have hsub : Set.range (T t₀) ⊆ {z : H | ‖F t z‖ ≤ (M * η) * ‖z‖} := by
      rintro _ ⟨u, rfl⟩
      exact hrange u
    have hop : ‖F t‖ ≤ M * η :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        (fun z => closure_minimal hsub hclosed (hdense z))
    rw [dist_eq_norm]
    change ‖F t‖ < ε
    exact hop.trans_lt (by nlinarith)
