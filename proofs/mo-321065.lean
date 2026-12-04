import OMAStatements.S_mo_321065
open OMA.S_mo_321065
open Set Filter Topology

lemma oma_line_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) [FiniteDimensional ℂ W] (hW : Module.finrank ℂ W = 1)
    {w : H} (hw : w ∈ W) (hn : w ≠ 0) : W = Submodule.span ℂ {w} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
  · rw [hW]
    first
    | rw [finrank_span_singleton hn]
    | rw [Module.finrank_span_singleton hn]
    | rw [Submodule.finrank_span_singleton hn]
    | exact?

lemma oma_small {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (f : E → H) (C : ℝ) (hd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (h0 : f 0 = 0) (hb : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ C)
    (z : E) (hz : z ∈ Metric.ball 0 (1/16 : ℝ)) : ‖f z‖ ≤ C / 8 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 (Metric.mem_ball_self zero_lt_one))
  by_cases hn : z = 0
  · rw [hn, h0, norm_zero]
    positivity
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have hz' : ‖z‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let R : ℝ := 1 / ‖z‖
  let g : ℂ → H := fun t => f (t • z)
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hmap : MapsTo (fun t : ℂ => t • z) (Metric.ball 0 R) (Metric.ball 0 1) := by
    intro t ht
    have ht' : ‖t‖ < 1 / ‖z‖ := by simpa [R, Metric.mem_ball, dist_zero_right] using ht
    simpa [Metric.mem_ball, dist_zero_right, norm_smul] using (lt_div_iff₀ hpos).mp ht'
  have hg : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    hd.comp ((differentiable_id.smul_const z).differentiableOn) hmap
  have hgb : MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) C) := by
    intro t ht
    simpa [g, hg0, h0, Metric.mem_closedBall, dist_zero_right] using hb (t • z) (hmap ht)
  have h1 : (1 : ℂ) ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right, norm_one, R]
    rw [lt_div_iff₀ hpos, one_mul]
    linarith
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hgb h1
  have hnorm : ‖f z‖ ≤ C * ‖z‖ := by
    simpa [g, hg0, h0, dist_zero_right, R, div_div_eq_mul_div] using hh
  exact hnorm.trans (by nlinarith)

theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  classical
  intro H _ _ _ M _ _ n L hL hcharts
  choose p v hp hN hd hv using hcharts
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => p x '' Metric.ball 0 (1/16 : ℝ)) (fun x _ => hN x)
  let V : Submodule ℂ H := Submodule.span ℂ ((fun x => v x 0) '' (↑s : Set M))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  let W : Submodule ℂ H := Vᗮ
  let P : H →L[ℂ] W := W.orthogonalProjectionOnto
  have hP : ∀ w : H, P w = 0 ↔ w ∈ V := by
    intro w
    change W.orthogonalProjectionOnto w = 0 ↔ w ∈ V
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    change w ∈ (Vᗮ : Submodule ℂ H)ᗮ ↔ w ∈ V
    rw [Submodule.orthogonal_orthogonal]
  let A : Set ℝ := {r | ∃ (x : M) (w : H), w ∈ L x ∧ ‖w‖ ≤ 1 ∧ ‖P w‖ = r}
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hAz : 0 ∈ A := ⟨x₀, 0, (L x₀).zero_mem, by simp, by simp⟩
    have hAb : BddAbove A := by
      refine ⟨‖P‖, ?_⟩
      rintro r ⟨x, w, hw, hn, rfl⟩
      exact (P.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg P) hn)
    let S : ℝ := sSup A
    have hS : 0 ≤ S := le_csSup hAb hAz
    have hbound : ∀ (x : M) (w : H), w ∈ L x → ‖P w‖ ≤ S * ‖w‖ := by
      intro x w hw
      by_cases hwz : w = 0
      · simp [hwz]
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hwz
      let c : ℂ := (↑‖w‖)⁻¹
      have hc : ‖c‖ = ‖w‖⁻¹ := by simp [c]
      have hcw : ‖c • w‖ ≤ 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hpos.ne']
      have hmem : ‖P (c • w)‖ ∈ A := ⟨x, c • w, (L x).smul_mem c hw, hcw, rfl⟩
      have hh : ‖P (c • w)‖ ≤ S := le_csSup hAb hmem
      rwa [map_smul, norm_smul, hc, ← div_eq_inv_mul, div_le_iff₀ hpos] at hh
    have hsmall : ∀ x ∈ s, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) (1/16 : ℝ),
        ‖P (v x z)‖ ≤ S / 4 := by
      intro x hx z hz
      have hcenter : P (v x 0) = 0 :=
        (hP _).mpr (Submodule.subset_span ⟨x, hx, rfl⟩)
      have hd' : DifferentiableOn ℂ (fun z => P (v x z)) (Metric.ball 0 1) :=
        P.differentiable.comp_differentiableOn (hd x)
      have hb : ∀ y ∈ Metric.ball 0 1, ‖P (v x y)‖ ≤ 2 * S := by
        intro y hy
        exact (hbound _ _ (hv x y hy).1).trans (by nlinarith [(hv x y hy).2.2])
      have h := oma_small (fun z => P (v x z)) (2 * S) hd' hcenter hb z hz
      linarith
    have hhalf : ∀ r ∈ A, r ≤ S / 2 := by
      rintro r ⟨x, w, hw, hn, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
      obtain ⟨his, z, hz, rfl⟩ := Set.mem_iUnion.mp hi
      have hz' : z ∈ Metric.ball (0 : Fin n → ℂ) 1 :=
        Metric.ball_subset_ball (by norm_num) hz
      obtain ⟨hvL, hlo, hhi⟩ := hv i z hz'
      have hnz : v i z ≠ 0 := by
        intro he
        rw [he, norm_zero] at hlo
        norm_num at hlo
      have : FiniteDimensional ℂ (L (p i z)) := (hL _).2
      rw [oma_line_span _ (hL _).1 hvL hnz, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [norm_smul] at hn
      have hc : ‖c‖ ≤ 2 := by nlinarith [norm_nonneg c]
      rw [map_smul, norm_smul]
      calc
        ‖c‖ * ‖P (v i z)‖ ≤ ‖c‖ * (S / 4) :=
          mul_le_mul_of_nonneg_left (hsmall i his z hz) (norm_nonneg c)
        _ ≤ S / 2 := by nlinarith
    have hzero : S = 0 := by
      have : S ≤ S / 2 := csSup_le ⟨0, hAz⟩ hhalf
      linarith
    refine ⟨V, inferInstance, ?_⟩
    intro x w hw
    apply (hP w).mp
    have hh := hbound x w hw
    rw [hzero, zero_mul] at hh
    exact norm_le_zero_iff.mp hh
  · refine ⟨V, inferInstance, ?_⟩
    intro x
    exact (hM ⟨x⟩).elim
