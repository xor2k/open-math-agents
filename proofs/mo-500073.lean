import OMAStatements.S_mo_500073

open OMA.S_mo_500073
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.Mo500073

abbrev E := EuclideanSpace ℝ (Fin 1)

def coord (x : E) : ℝ := x 0

def dom : Set E := coord ⁻¹' Ioo 0 1

noncomputable def v (x : E) : ℝ := (coord x)⁻¹ + (1 - coord x)⁻¹

noncomputable def u (x : E) : ℝ := v x + 1

def projection : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

noncomputable def reflection : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E (1 : ℝ) - projection.toLinearMap.toAffineMap

lemma coord_continuous : Continuous coord :=
  projection.continuous

lemma dom_open : IsOpen dom :=
  isOpen_Ioo.preimage coord_continuous

lemma dom_convex : Convex ℝ dom :=
  (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1).linear_preimage projection.toLinearMap

lemma dom_bounded : Bornology.IsBounded dom := by
  apply (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
  intro x hx
  change coord x ∈ Ioo (0 : ℝ) 1 at hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  exact (abs_of_pos hx.1).trans_le hx.2.le

lemma inverse_convex : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ => t⁻¹) := by
  simpa using (convexOn_zpow (𝕜 := ℝ) (-1 : ℤ))

lemma v_convex : ConvexOn ℝ dom v := by
  have h₁ := inverse_convex.comp_affineMap projection.toLinearMap.toAffineMap
  have h₂ := inverse_convex.comp_affineMap reflection
  have hf : ConvexOn ℝ dom (fun x : E => (coord x)⁻¹) := by
    refine h₁.subset ?_ dom_convex
    intro x hx
    exact hx.1
  have hg : ConvexOn ℝ dom (fun x : E => (1 - coord x)⁻¹) := by
    refine h₂.subset ?_ dom_convex
    intro x hx
    change 0 < 1 - coord x
    exact sub_pos.mpr hx.2
  exact hf.add hg

lemma u_convex : ConvexOn ℝ dom u :=
  v_convex.add (convexOn_const 1 dom_convex)

lemma boundary_coord {x : E} (hx : x ∈ frontier dom) :
    coord x = 0 ∨ coord x = 1 := by
  have hs : closure dom ⊆ coord ⁻¹' Icc (0 : ℝ) 1 :=
    (isClosed_Icc.preimage coord_continuous).closure_subset_iff.mpr
      (fun _ hy => ⟨hy.1.le, hy.2.le⟩)
  have hc : coord x ∈ Icc (0 : ℝ) 1 := hs (frontier_subset_closure hx)
  rw [dom_open.frontier_eq] at hx
  rcases eq_or_lt_of_le hc.1 with h₀ | h₀
  · exact Or.inl h₀.symm
  rcases eq_or_lt_of_le hc.2 with h₁ | h₁
  · exact Or.inr h₁
  exact (hx.2 ⟨h₀, h₁⟩).elim

lemma v_tendsto {x : E} (hx : x ∈ frontier dom) :
    Tendsto v (𝓝[dom] x) atTop := by
  have hm : ∀ᶠ y in 𝓝[dom] x, y ∈ dom := eventually_mem_nhdsWithin
  rcases boundary_coord hx with h₀ | h₁
  · have hc : Tendsto coord (𝓝[dom] x) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa only [h₀] using
        (coord_continuous.tendsto x).mono_left nhdsWithin_le_nhds,
        hm.mono (fun _ hy => hy.1)⟩
    have hi := tendsto_inv_nhdsGT_zero.comp hc
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [hi.eventually_ge_atTop a, hm] with y hy hmem
    change a ≤ (coord y)⁻¹ at hy
    have hp : 0 ≤ (1 - coord y)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hmem.2.le)
    dsimp [v]
    linarith
  · have hc : Tendsto (fun y : E => 1 - coord y) (𝓝[dom] x) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hcont : Continuous (fun y : E => 1 - coord y) :=
        continuous_const.sub coord_continuous
      exact ⟨by simpa only [h₁, sub_self] using
        (hcont.tendsto x).mono_left nhdsWithin_le_nhds,
        hm.mono (fun _ hy => sub_pos.mpr hy.2)⟩
    have hi := tendsto_inv_nhdsGT_zero.comp hc
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [hi.eventually_ge_atTop a, hm] with y hy hmem
    change a ≤ (1 - coord y)⁻¹ at hy
    have hp : 0 ≤ (coord y)⁻¹ := inv_nonneg.mpr hmem.1.le
    dsimp [v]
    linarith

lemma v_envelope {x : E} (hx : x ∈ frontier dom) :
    lowerEnvelope dom v x = ⊤ := by
  apply (EReal.eq_top_iff_forall_lt _).mpr
  intro a
  have ha : (a : EReal) < ((a + 1 : ℝ) : EReal) := by
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  refine ha.trans_le ?_
  unfold lowerEnvelope
  exact le_liminf_of_le (h := ((v_tendsto hx).eventually_ge_atTop (a + 1)).mono
    (fun _ hy => EReal.coe_le_coe_iff.mpr hy))

lemma mass_eq (s : Set E) :
    mongeAmpereMass dom v s = mongeAmpereMass dom u s := by
  unfold mongeAmpereMass
  congr 1
  ext p
  constructor
  · rintro ⟨x, hx, hp⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    specialize hp y hy
    dsimp [u]
    linarith
  · rintro ⟨x, hx, hp⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    specialize hp y hy
    dsimp [u] at hp
    linarith

end OMA.Mo500073

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by
  open OMA.Mo500073 in
  intro h
  have hc := h 1 (by decide) dom u v dom_open dom_bounded u_convex v_convex
    (fun x hx => by rw [v_envelope hx]; exact le_top)
    (fun s _ _ => (mass_eq s).le)
  let x : E := PiLp.single 2 (0 : Fin 1) (1 / 2 : ℝ)
  have hx : x ∈ dom := by
    change coord x ∈ Ioo (0 : ℝ) 1
    norm_num [x, coord, PiLp.single_apply]
  have hle := hc x hx
  change v x + 1 ≤ v x at hle
  linarith
