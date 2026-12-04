import OMAStatements.S_mo_163563
open OMA.S_mo_163563
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K _ _ _ _ _
  have hsummable (f : G → K) (hf : Vanishes f) : Summable f :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f).mpr hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    exact (hsummable f hf).hasSum
  · intro f h hf hh
    exact (hsummable f hf).tsum_add (hsummable h hh)
  · intro a f hf
    exact (hsummable f hf).tsum_mul_left a
  · intro g f hf
    exact (Equiv.mulLeft g).tsum_eq f
  · intro g
    unfold counting
    rw [tsum_eq_single g]
    · simp
    · intro x hx
      simp [hx]
  · intro f r hf hr
    have hr₀ : 0 ≤ r := (norm_nonneg (f 1)).trans (hr 1)
    have hsum : ∀ s : Finset G, ‖∑ x ∈ s, f x‖ ≤ r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hr₀
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hr x) ih)
    have ht := (hsummable f hf).hasSum
    exact le_of_tendsto ht.norm (Eventually.of_forall hsum)
  · constructor
    · intro hfin
      refine ⟨fun _ => 1, ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
      unfold Vanishes
      rw [Filter.tendsto_def]
      intro s hs
      exact Filter.mem_cofinite.mpr (Set.toFinite _)
    · rintro ⟨w, hw, ⟨x, hx⟩, hinv⟩
      have heq : w = fun _ => w x := by
        funext y
        simpa [mul_assoc] using hinv (y * x⁻¹) x
      rw [heq] at hw
      unfold Vanishes at hw
      have hm : (fun _ : G => w x) ⁻¹' Metric.ball (0 : K) ‖w x‖ ∈ cofinite :=
        hw (Metric.ball_mem_nhds _ (norm_pos_iff.mpr hx))
      have he : (fun _ : G => w x) ⁻¹' Metric.ball (0 : K) ‖w x‖ = ∅ := by
        ext y
        simp [Metric.mem_ball, dist_zero_right]
      rw [Filter.mem_cofinite, he, Set.compl_empty] at hm
      exact Set.finite_univ_iff.mp hm
