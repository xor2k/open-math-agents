import OMAStatements.S_mo_116830
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_116830.main := by
  intro X Y V W _ _ _ _ _ _ _ _ f A hf hA
  haveI : ProperSpace W := FiniteDimensional.proper ℝ W
  have hAc : Continuous (fun p : X × W => A p.1 p.2) :=
    (hA.comp continuous_fst).clm_apply continuous_snd
  refine ⟨?_, ?_⟩
  · intro C hC hcone
    constructor
    · intro hp x w hw hAw
      by_contra hne
      have hK := hp.isCompact_preimage (isCompact_singleton (x := (x, (0 : V))))
      have hn : Continuous (fun p : C => ‖p.1.2‖) :=
        (continuous_snd.comp continuous_subtype_val).norm
      obtain ⟨M, hM⟩ := (hK.image hn).bddAbove
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hne
      have ht : 0 ≤ (|M| + 1) / ‖w‖ := by positivity
      have h1 := hM ⟨⟨(x, ((|M| + 1) / ‖w‖) • w), hcone x w hw _ ht⟩, by simp [hAw], rfl⟩
      simp only [norm_smul, Real.norm_of_nonneg ht] at h1
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      linarith [le_abs_self M]
    · intro hinj
      rw [isProperMap_iff_ultrafilter]
      refine ⟨(continuous_fst.comp continuous_subtype_val).prodMk
        (hAc.comp continuous_subtype_val), ?_⟩
      rintro U ⟨x0, v0⟩ hU
      have hx : Tendsto (fun p : C => p.1.1) U (𝓝 x0) := (continuous_fst.tendsto _).comp hU
      have hv : Tendsto (fun p : C => A p.1.1 p.1.2) U (𝓝 v0) :=
        (continuous_snd.tendsto _).comp hU
      by_cases hb : ∃ R : ℝ, ∀ᶠ p : C in (U : Filter C), ‖p.1.2‖ ≤ R
      · obtain ⟨R, hR⟩ := hb
        obtain ⟨w0, -, hw0⟩ := (isCompact_closedBall (0 : W) R).ultrafilter_le_nhds'
          (U.map (fun p : C => p.1.2)) (by
            change ∀ᶠ p : C in (U : Filter C), p.1.2 ∈ Metric.closedBall (0 : W) R
            simpa using hR)
        have hw : Tendsto (fun p : C => p.1.2) U (𝓝 w0) := hw0
        have hxw : Tendsto (fun p : C => p.1) U (𝓝 (x0, w0)) := hx.prodMk_nhds hw
        have hmem : (x0, w0) ∈ C :=
          hC.mem_of_tendsto hxw (Eventually.of_forall fun p => p.2)
        refine ⟨⟨(x0, w0), hmem⟩, ?_, ?_⟩
        · have := tendsto_nhds_unique ((hAc.tendsto (x0, w0)).comp hxw) hv
          exact Prod.ext rfl this
        · exact (tendsto_subtype_rng (f := fun p : C => p)).2 hxw
      · exfalso
        have hinf : Tendsto (fun p : C => ‖p.1.2‖) U atTop := by
          rw [tendsto_atTop]
          intro R
          have h : ¬ ∀ᶠ p : C in (U : Filter C), ‖p.1.2‖ ≤ R := fun h => hb ⟨R, h⟩
          have h2 := Ultrafilter.eventually_not.2 h
          filter_upwards [h2] with p hp using (not_le.1 hp).le
        obtain ⟨u, -, hu0⟩ := (isCompact_closedBall (0 : W) 1).ultrafilter_le_nhds'
          (U.map (fun p : C => ‖p.1.2‖⁻¹ • p.1.2)) (by
            change ∀ᶠ p : C in (U : Filter C),
              ‖p.1.2‖⁻¹ • p.1.2 ∈ Metric.closedBall (0 : W) 1
            refine Eventually.of_forall fun p => ?_
            simp only [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
            exact inv_mul_le_one)
        have hu : Tendsto (fun p : C => ‖p.1.2‖⁻¹ • p.1.2) U (𝓝 u) := hu0
        have hxu := hx.prodMk_nhds hu
        have hmem : (x0, u) ∈ C := hC.mem_of_tendsto hxu
          (Eventually.of_forall fun p => hcone _ _ p.2 _ (by positivity))
        have h0 : Tendsto (fun p : C => ‖p.1.2‖⁻¹ • A p.1.1 p.1.2) U (𝓝 ((0 : ℝ) • v0)) :=
          (tendsto_inv_atTop_zero.comp hinf).smul hv
        have h1 : Tendsto (fun p : C => ‖p.1.2‖⁻¹ • A p.1.1 p.1.2) U (𝓝 (A x0 u)) := by
          have := (hAc.tendsto (x0, u)).comp hxu
          refine this.congr fun p => ?_
          simp
        have hz : A x0 u = 0 := by
          rw [tendsto_nhds_unique h1 h0, zero_smul]
        have hu1 : Tendsto (fun p : C => ‖‖p.1.2‖⁻¹ • p.1.2‖) U (𝓝 1) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hinf.eventually_gt_atTop 0] with p hp
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
        have := tendsto_nhds_unique hu.norm hu1
        rw [hinj x0 u hmem hz, norm_zero] at this
        exact zero_ne_one this
  · intro L hL hcone
    have hcl : IsClosed {p : X × W | (p.1, A p.1 p.2) ∈ L} :=
      hL.preimage (continuous_fst.prodMk hAc)
    constructor
    · intro hp
      rw [isProperMap_iff_ultrafilter] at hp ⊢
      refine ⟨hf.comp continuous_subtype_val, ?_⟩
      intro U y hU
      let g : {x : X | (x, (0 : V)) ∈ L} → {p : X × W | (p.1, A p.1 p.2) ∈ L} :=
        fun x => ⟨(x.1, 0), by
          change (x.1, A x.1 0) ∈ L
          rw [map_zero]
          exact x.2⟩
      obtain ⟨⟨⟨x0, w0⟩, h0⟩, he, hle⟩ := hp.2 (𝒰 := U.map g) (y := (y, 0))
        (show Tendsto (fun x : {x : X | (x, (0 : V)) ∈ L} => (f x.1, (0 : W))) U _ from
          hU.prodMk_nhds tendsto_const_nhds)
      have hw : w0 = 0 := congrArg Prod.snd he
      subst hw
      have hg : Tendsto g U (𝓝 ⟨(x0, 0), h0⟩) := hle
      have hx : Tendsto (fun x : {x : X | (x, (0 : V)) ∈ L} => x.1) U (𝓝 x0) :=
        ((continuous_fst.comp continuous_subtype_val).tendsto _).comp hg
      refine ⟨⟨x0, by simpa using h0⟩, congrArg Prod.fst he, ?_⟩
      exact (tendsto_subtype_rng (f := fun p : {x : X | (x, (0 : V)) ∈ L} => p)).2 hx
    · intro hp
      rw [isProperMap_iff_ultrafilter] at hp ⊢
      refine ⟨(hf.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val), ?_⟩
      rintro U ⟨y, w0⟩ hU
      let g : {p : X × W | (p.1, A p.1 p.2) ∈ L} → {x : X | (x, (0 : V)) ∈ L} :=
        fun p => ⟨p.1.1, by simpa using hcone _ _ p.2 0 le_rfl⟩
      obtain ⟨⟨x0, h0⟩, he, hle⟩ := hp.2 (𝒰 := U.map g) (y := y)
        ((continuous_fst.tendsto _).comp hU)
      have hg : Tendsto g U (𝓝 ⟨x0, h0⟩) := hle
      have hx : Tendsto (fun p : {p : X × W | (p.1, A p.1 p.2) ∈ L} => p.1.1) U (𝓝 x0) :=
        (continuous_subtype_val.tendsto _).comp hg
      have hw : Tendsto (fun p : {p : X × W | (p.1, A p.1 p.2) ∈ L} => p.1.2) U (𝓝 w0) :=
        (continuous_snd.tendsto _).comp hU
      have hxw : Tendsto (fun p : {p : X × W | (p.1, A p.1 p.2) ∈ L} => p.1) U
        (𝓝 (x0, w0)) := hx.prodMk_nhds hw
      refine ⟨⟨(x0, w0), hcl.mem_of_tendsto hxw (Eventually.of_forall fun p => p.2)⟩,
        Prod.ext he rfl, ?_⟩
      exact (tendsto_subtype_rng
        (f := fun p : {p : X × W | (p.1, A p.1 p.2) ∈ L} => p)).2 hxw
