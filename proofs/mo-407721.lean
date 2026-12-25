import OMAStatements.S_mo_407721

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_407721.main := by
  intro T E _ _ _ W d hfin hd hclosed hcpt t₀ ε hε
  haveI := hfin t₀
  obtain ⟨U, hU, K, hK, hKW⟩ := hcpt t₀
  have upper : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝 t₀,
      ∀ w ∈ W t, ‖w‖ ≤ 1 → ∃ v ∈ W t₀, ‖w - v‖ < δ := by
    intro δ hδ
    have key : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ K, w ∈ W t → ∃ v ∈ W t₀, ‖w - v‖ < δ := by
      apply hK.eventually_forall_of_forall_eventually
      intro w _
      by_cases hw : w ∈ W t₀
      · have : ∀ᶠ z in 𝓝 (t₀, w), dist z.2 w < δ :=
          (continuous_snd.tendsto (t₀, w)).eventually (Metric.ball_mem_nhds w hδ)
        filter_upwards [this] with z hz _
        exact ⟨w, hw, by rwa [← dist_eq_norm]⟩
      · have : ∀ᶠ z in 𝓝 (t₀, w), z ∈ {p : T × E | p.2 ∈ W p.1}ᶜ :=
          hclosed.isOpen_compl.mem_nhds hw
        filter_upwards [this] with z hz h
        exact absurd h hz
    filter_upwards [key, hU] with t ht htU w hw hw1
    exact ht w (hKW t htU w hw hw1) hw
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (W t₀)
  set δ : ℝ := min (ε / (4 * (1 + ‖P‖))) (1 / (2 * (1 + ‖P‖))) with hδdef
  have hP1 : 0 < 1 + ‖P‖ := by positivity
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : (1 + ‖P‖) * δ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (ε / (4 * (1 + ‖P‖)))
      (1 / (2 * (1 + ‖P‖)))) hP1.le
    rw [← hδdef] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hδ2 : (1 + ‖P‖) * δ ≤ ε / 4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (ε / (4 * (1 + ‖P‖)))
      (1 / (2 * (1 + ‖P‖)))) hP1.le
    rw [← hδdef] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  filter_upwards [upper ε hε, upper δ hδ] with t h1 h2
  refine ⟨h1, fun v hv hv1 => ?_⟩
  haveI := hfin t
  have near : ∀ w ∈ W t, ‖(P w : E) - w‖ ≤ ‖w‖ / 2 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have nw : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set c : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) with hc
    have nc : ‖c‖ = ‖w‖⁻¹ := by
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 nw.le)]
    have nu : ‖c • w‖ = 1 := by rw [norm_smul, nc, inv_mul_cancel₀ nw.ne']
    obtain ⟨y, hy, hyd⟩ := h2 (c • w) ((W t).smul_mem c hw) nu.le
    have Py : (P y : E) = y := by
      have := hP ⟨y, hy⟩
      exact congrArg Subtype.val this
    have e' : (P (c • w) : E) - c • w = (P (c • w - y) : E) - (c • w - y) := by
      rw [map_sub, Submodule.coe_sub, Py]; abel
    have bound : ‖(P (c • w) : E) - c • w‖ ≤ 1 / 2 := by
      rw [e']
      refine (norm_sub_le _ _).trans (le_trans ?_ hδ1)
      have : ‖(P (c • w - y) : E)‖ ≤ ‖P‖ * ‖c • w - y‖ := P.le_opNorm _
      have h3 := mul_le_mul_of_nonneg_left hyd.le hP1.le
      nlinarith
    rw [map_smul, Submodule.coe_smul, ← smul_sub, norm_smul, nc, inv_mul_le_iff₀ nw] at bound
    linarith
  let f : W t →ₗ[ℂ] W t₀ := P.toLinearMap.comp (W t).subtype
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := near w.1 w.2
    have : (P w.1 : E) = 0 := by
      have := congrArg Subtype.val hw
      exact this
    rw [this, zero_sub, norm_neg] at h
    have : ‖(w : E)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.1 this)
  have fsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hd, hd])).1 finj
  obtain ⟨w, hw⟩ := fsurj ⟨v, hv⟩
  have Pw : (P w.1 : E) = v := congrArg Subtype.val hw
  have h := near w.1 w.2
  rw [Pw] at h
  have w2 : ‖(w : E)‖ ≤ 2 := by
    have := norm_sub_norm_le (w : E) v
    rw [norm_sub_rev] at this
    linarith
  refine ⟨w.1, w.2, ?_⟩
  obtain ⟨y, hy, hyd⟩ : ∃ y ∈ W t₀, ‖(w : E) - y‖ ≤ 2 * δ := by
    set c : ℂ := (1/2 : ℂ) with hc
    have nc : ‖c‖ = 1/2 := by rw [hc]; norm_num
    have nu : ‖c • (w:E)‖ ≤ 1 := by rw [norm_smul, nc]; linarith
    obtain ⟨y, hy, hyd⟩ := h2 (c • (w:E)) ((W t).smul_mem c w.2) nu
    refine ⟨(2:ℂ) • y, (W t₀).smul_mem _ hy, ?_⟩
    have e : (w:E) - (2:ℂ) • y = (2:ℂ) • (c • (w:E) - y) := by
      rw [smul_sub, smul_smul, hc]; norm_num
    rw [e, norm_smul, Complex.norm_two]
    linarith
  have Py : (P y : E) = y := congrArg Subtype.val (hP ⟨y, hy⟩)
  have e : v - (w:E) = (P ((w:E) - y) : E) - ((w:E) - y) := by
    rw [map_sub, Submodule.coe_sub, Py, Pw]; abel
  rw [e]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  have : ‖(P ((w:E) - y) : E)‖ ≤ ‖P‖ * ‖(w:E) - y‖ := P.le_opNorm _
  have h3 := mul_le_mul_of_nonneg_left hyd hP1.le
  nlinarith
