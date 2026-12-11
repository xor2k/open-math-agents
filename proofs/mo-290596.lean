import OMAStatements.S_mo_290596

open Filter Metric Set Topology Polynomial
open OMA.S_mo_290596

namespace OMA.Mo290596Aux

private theorem invLimit : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_cobounded

private theorem eventualNorm (a : ℝ) : ∀ᶠ z : ℂ in cocompact ℂ, a < ‖z‖ :=
  tendsto_norm_cocompact_atTop.eventually_gt_atTop a

private theorem eventualNe (a : ℂ) : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ a := by
  filter_upwards [eventualNorm ‖a‖] with z hz
  rintro rfl
  exact (lt_irrefl _) hz

private theorem closedOuter {Ψ : ℂ → ℂ} {r : ℝ} (hr : 1 < r)
    (hΨ : DifferentiableOn ℂ Ψ {w : ℂ | 1 < ‖w‖})
    (hEscape : Tendsto (fun w => ‖Ψ w‖) (cocompact ℂ) atTop) :
    IsClosed (Ψ '' {w : ℂ | r ≤ ‖w‖}) := by
  let B : Set ℂ := {w : ℂ | r ≤ ‖w‖}
  have hB : IsClosed B := isClosed_le continuous_const continuous_norm
  let f : B → ℂ := fun w => Ψ w
  have hf : Continuous f :=
    continuousOn_iff_continuous_domRestrict.mp
      (hΨ.continuousOn.mono (fun w hw => hr.trans_le hw))
  have hv : Tendsto (fun w : B => (w : ℂ)) (cocompact B) (cocompact ℂ) :=
    hB.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have ht : Tendsto f (cocompact B) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    exact hEscape.comp hv
  have hp : IsProperMap f := isProperMap_iff_tendsto_cocompact.mpr ⟨hf, ht⟩
  have h := hp.isClosedMap univ isClosed_univ
  rwa [image_univ, show range f = Ψ '' B by exact range_domRestrict Ψ B] at h

private theorem normalizedPoly (p : Polynomial ℂ) {W : ℂ → ℂ} {c : ℂ}
    (hc : c ≠ 0) (hW : Tendsto (fun z => W z / z) (cocompact ℂ) (𝓝 c))
    {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ b : ℂ, Tendsto (fun z => p.eval (W z) * (z⁻¹)^n) (cocompact ℂ) (𝓝 b) := by
  have he : ∀ᶠ z : ℂ in cocompact ℂ, W z / z ≠ 0 :=
    hW.eventually (isOpen_compl_singleton.mem_nhds hc)
  have hi : Tendsto (fun z => (W z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have h := invLimit.div hW hc
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [he, eventualNe 0] with z hz hz'
    have hw : W z ≠ 0 := fun hw => hz (by simp [hw])
    change z⁻¹ / (W z / z) = (W z)⁻¹
    field_simp
  have hrev := (p.reverse.continuous.continuousAt (x := (0 : ℂ))).tendsto.comp hi
  have ht := (hrev.mul (hW.pow p.natDegree)).mul (invLimit.pow (n - p.natDegree))
  refine ⟨_, ht.congr' ?_⟩
  filter_upwards [he] with z hz
  have hw : W z ≠ 0 := fun hw => hz (by simp [hw])
  let := invertibleOfNonzero hw
  have hrev' : p.reverse.eval (W z)⁻¹ * W z ^ p.natDegree = p.eval (W z) := by
    simpa [invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id ℂ) (W z) p
  dsimp
  rw [← hrev', div_pow, div_eq_mul_inv, ← inv_pow]
  have hpow : (z⁻¹)^n = (z⁻¹)^p.natDegree * (z⁻¹)^(n - p.natDegree) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hpow]
  ring

private theorem entirePoly (n : ℕ) {G : ℂ → ℂ} {c : ℂ}
    (hG : Differentiable ℂ G)
    (h : Tendsto (fun z => G z * (z⁻¹)^n) (cocompact ℂ) (𝓝 c)) :
    ∃ P : Polynomial ℂ, ∀ z, P.eval z = G z := by
  induction n generalizing G c with
  | zero =>
    have he := hG.eq_const_of_tendsto_cocompact (by simpa using h)
    exact ⟨C c, fun z => by simpa using (congrFun he z).symm⟩
  | succ n ih =>
    have hd : Differentiable ℂ (dslope G 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hG.differentiableOn
    have hzero : Tendsto (fun z : ℂ => G 0 * (z⁻¹)^(n + 1)) (cocompact ℂ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := G 0)).mul (invLimit.pow (n + 1))
    have ht : Tendsto (fun z => dslope G 0 z * (z⁻¹)^n) (cocompact ℂ) (𝓝 c) := by
      have hh := h.sub hzero
      rw [sub_zero] at hh
      apply hh.congr'
      filter_upwards [eventualNe 0] with z hz
      rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_mul_inv, pow_succ]
      ring
    obtain ⟨P, hP⟩ := ih hd ht
    refine ⟨C (G 0) + X * P, fun z => ?_⟩
    simp only [eval_add, eval_C, eval_mul, eval_X, hP]
    by_cases hz : z = 0
    · simp [hz]
    · rw [dslope_of_ne _ hz, slope_def_field, sub_zero]
      field_simp
      ring

private theorem inverseSlope {V : Set ℂ} {Φ Ψ : ℂ → ℂ} {a c : ℂ}
    (hV : IsOpen V) (hΦ : DifferentiableOn ℂ Φ V)
    (hleft : ∀ z ∈ V, Ψ (Φ z) = z)
    (ha : Ψ a ∈ V) (hra : Φ (Ψ a) = a) (hΨ : DifferentiableAt ℂ Ψ a)
    (hc : c ≠ 0) (hlim : Tendsto (fun z => Φ z / z) (cocompact ℂ) (𝓝 c)) :
    ∃ t : ℂ → ℂ, DifferentiableOn ℂ t V ∧
      Tendsto t (cocompact ℂ) (𝓝 c⁻¹) ∧
      ∀ z ∈ V, t z * (Φ z - a) = z - Ψ a := by
  let d := dslope Φ (Ψ a)
  have hd : DifferentiableOn ℂ d V :=
    (Complex.differentiableOn_dslope (hV.mem_nhds ha)).mpr hΦ
  have hdne : ∀ z ∈ V, d z ≠ 0 := by
    intro z hz
    change dslope Φ (Ψ a) z ≠ 0
    by_cases hz' : z = Ψ a
    · subst z
      have he : (Ψ ∘ Φ) =ᶠ[𝓝 (Ψ a)] id :=
        Filter.eventually_of_mem (hV.mem_nhds ha) fun u hu => hleft u hu
      have hΨ' : DifferentiableAt ℂ Ψ (Φ (Ψ a)) := by simpa only [hra] using hΨ
      have h := hΨ'.hasDerivAt.comp (Ψ a) ((hΦ _ ha).differentiableAt
        (hV.mem_nhds ha)).hasDerivAt
      rw [hra] at h
      have hh := he.deriv_eq
      rw [h.deriv, deriv_id] at hh
      rw [dslope_same]
      intro hzero
      simp [hzero] at hh
    · rw [dslope_of_ne _ hz', slope_def_field, hra]
      apply div_ne_zero _ (sub_ne_zero.mpr hz')
      intro he
      apply hz'
      exact (hleft z hz).symm.trans (congrArg Ψ (sub_eq_zero.mp he))
  have hdl : Tendsto d (cocompact ℂ) (𝓝 c) := by
    have hnum : Tendsto (fun z => Φ z / z - a * z⁻¹) (cocompact ℂ) (𝓝 c) := by
      simpa using hlim.sub ((tendsto_const_nhds (x := a)).mul invLimit)
    have hden : Tendsto (fun z : ℂ => 1 - Ψ a * z⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((tendsto_const_nhds (x := Ψ a)).mul invLimit)
    have ht := hnum.div hden one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventualNe 0, eventualNe (Ψ a)] with z hz hz'
    change (Φ z / z - a * z⁻¹) / (1 - Ψ a * z⁻¹) = dslope Φ (Ψ a) z
    rw [dslope_of_ne _ hz', slope_def_field, hra]
    have hden' : (1 : ℂ) - Ψ a * z⁻¹ ≠ 0 := by
      intro he
      field_simp at he
      exact hz' (sub_eq_zero.mp (by simpa using he))
    field_simp
  refine ⟨fun z => (d z)⁻¹, hd.inv hdne, hdl.inv₀ hc, ?_⟩
  intro z hz
  by_cases hz' : z = Ψ a
  · simp [hz', hra]
  · have hn := hdne z hz
    change (dslope Φ (Ψ a) z)⁻¹ * (Φ z - a) = z - Ψ a
    change dslope Φ (Ψ a) z ≠ 0 at hn
    rw [dslope_of_ne _ hz', slope_def_field, hra] at hn ⊢
    have hsub : Φ z - a ≠ 0 := fun h => hn (by simp [h])
    field_simp

private theorem clearFactors {V : Set ℂ} {Φ Ψ : ℂ → ℂ} (L : Multiset ℂ)
    (h : ∀ a ∈ L, ∃ t : ℂ → ℂ, DifferentiableOn ℂ t V ∧
      (∃ b : ℂ, Tendsto t (cocompact ℂ) (𝓝 b)) ∧
      ∀ z ∈ V, t z * (Φ z - a) = z - Ψ a) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T V ∧
      (∃ b : ℂ, Tendsto T (cocompact ℂ) (𝓝 b)) ∧
      ∀ z ∈ V, T z * (L.map (fun a => Φ z - a)).prod =
        (L.map (fun a => z - Ψ a)).prod := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨fun _ => 1, differentiableOn_const _, ⟨1, tendsto_const_nhds⟩, by simp⟩
  | cons a L ih =>
    obtain ⟨t, ht, ⟨b, hb⟩, he⟩ := h a (by simp)
    obtain ⟨T, hT, ⟨d, hd⟩, hE⟩ := ih (fun u hu => h u (by simp [hu]))
    refine ⟨fun z => t z * T z, ht.mul hT, ⟨b * d, hb.mul hd⟩, fun z hz => ?_⟩
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [← he z hz, ← hE z hz]
    ring

private theorem cancelPoles {U : Set ℂ} {F : ℂ → ℂ} (hU : IsOpen U)
    (hF : ContinuousOn F U) (P Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (he : ∀ z ∈ U, P.eval z = Q.eval z * F z) :
    IsRationalWithPoles Q.natDegree F U := by
  by_cases h : ∀ z ∈ U, Q.eval z ≠ 0
  · exact ⟨P, Q, hQ, le_rfl, fun z hz =>
      ⟨h z hz, (eq_div_iff (h z hz)).mpr (by rw [he z hz, mul_comm])⟩⟩
  · push Not at h
    obtain ⟨a, ha, hQa⟩ := h
    obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hQa
    obtain ⟨P', hP'⟩ := dvd_iff_isRoot.mpr (show P.eval a = 0 by rw [he a ha, hQa, zero_mul])
    have hn : Q' ≠ 0 := by
      intro hn
      simp [hQ', hn] at hQ
    have hdeg : Q.natDegree = Q'.natDegree + 1 := by
      rw [hQ', natDegree_mul (X_sub_C_ne_zero a) hn, natDegree_X_sub_C, Nat.add_comm]
    have hlocal : ∀ z ∈ ({a}ᶜ : Set ℂ) ∩ U, P'.eval z = Q'.eval z * F z := by
      intro z hz
      have hh := he z hz.2
      rw [hP', hQ', eval_mul, eval_mul, eval_sub, eval_X, eval_C, mul_assoc] at hh
      exact mul_left_cancel₀ (sub_ne_zero.mpr hz.1) hh
    have hall : ∀ z ∈ U, P'.eval z = Q'.eval z * F z := by
      intro z hz
      have hcl := (dense_compl_singleton a).open_subset_closure_inter hU hz
      have hnhood : NeBot (𝓝[({a}ᶜ : Set ℂ) ∩ U] z) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by simpa only [inter_comm] using hcl)
      have hPcont := P'.continuous.continuousAt.continuousWithinAt (s := ({a}ᶜ : Set ℂ) ∩ U) (x := z)
      have hQcont : ContinuousWithinAt (fun z => Q'.eval z * F z) (({a}ᶜ : Set ℂ) ∩ U) z :=
        Q'.continuous.continuousAt.continuousWithinAt.mul ((hF z hz).mono inter_subset_right)
      exact tendsto_nhds_unique_of_eventuallyEq hPcont hQcont
        (eventually_nhdsWithin_of_forall hlocal)
    obtain ⟨P'', Q'', hne, hle, hEq⟩ := cancelPoles hU hF P' Q' hn hall
    exact ⟨P'', Q'', hne, hle.trans (by omega), hEq⟩
termination_by Q.natDegree

end OMA.Mo290596Aux

open OMA.Mo290596Aux

theorem OMA.solution : type_of% @OMA.S_mo_290596.main := by
  classical
  intro E U Φ Ψ F r m hE hEi _ hconf hU hUc hEU hF hr hcollar hregular
  obtain ⟨hΦ, hΨ, hleft, hright, hEscape, c, hc, hlim⟩ := hconf
  obtain ⟨R, S, _, hS, hSzero, hFS, P, Q, hQ, hQdeg, hR⟩ := hregular
  let V := Eᶜ
  let Ω : Set ℂ := {w : ℂ | 1 < ‖w‖}
  let A := (Ψ '' {w : ℂ | r ≤ ‖w‖})ᶜ
  have hV : IsOpen V := hE.isClosed.isOpen_compl
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hA : IsOpen A := (closedOuter hr hΨ hEscape).isOpen_compl
  have hEA : E ⊆ A := by
    rintro z hz ⟨w, hw, rfl⟩
    exact (hright w (hr.trans_le hw)).1 hz
  have hAnn : ∀ z ∈ V, z ∈ A ↔ ‖Φ z‖ < r := by
    intro z hz
    constructor
    · intro ha
      apply lt_of_not_ge
      intro he
      exact ha ⟨Φ z, he, (hleft z hz).2⟩
    · rintro hlt ⟨w, hw, rfl⟩
      exact (not_le_of_gt hlt) (by rwa [(hright w (hr.trans_le hw)).2])
  have hAU : A ⊆ U := by
    intro z hz
    by_cases he : z ∈ E
    · exact hEU he
    · have h := hcollar (Φ z) (hleft z he).1 ((hAnn z he).mp hz).le
      simpa only [(hleft z he).2] using h
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hLc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  let D : Polynomial ℂ := (Q.roots.map (fun a => X - C (Ψ a))).prod
  have hDe : ∀ z : ℂ, D.eval z = (Q.roots.map (fun a => z - Ψ a)).prod := by
    intro z
    simp [D, eval_multiset_prod, Multiset.map_map]
  have hDne : D ≠ 0 := by
    simp [D, X_sub_C_ne_zero]
  have hDdeg : D.natDegree ≤ Q.natDegree := by
    have hmap : D = ((Q.roots.map Ψ).map (fun a => X - C a)).prod := by
      simp [D, Multiset.map_map]
    rw [hmap, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
    exact Q.card_roots'
  obtain ⟨T, hT, ⟨b, hb⟩, hTprod⟩ := clearFactors (V := V) (Φ := Φ) (Ψ := Ψ) Q.roots (by
    intro a ha
    have har : r ≤ ‖a‖ := by
      by_contra! h
      exact (hR a (by simpa [mem_ball, dist_zero_right] using h)).1 (isRoot_of_mem_roots ha)
    have haΩ : a ∈ Ω := hr.trans_le har
    obtain ⟨t, ht, hl, he⟩ := inverseSlope hV hΦ (fun z hz => (hleft z hz).2)
      (hright a haΩ).1 (hright a haΩ).2
      ((hΨ a haΩ).differentiableAt (hΩ.mem_nhds haΩ)) hc' hlim
    exact ⟨t, ht, ⟨_, hl⟩, he⟩)
  have hTQ : ∀ z ∈ V, T z * Q.eval (Φ z) = Q.leadingCoeff * D.eval z := by
    intro z hz
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots, hDe, ← hTprod z hz]
    ring
  let H : ℂ → ℂ := fun z => T z * P.eval (Φ z) / Q.leadingCoeff + D.eval z * S (Φ z)
  have hH : DifferentiableOn ℂ H V := by
    exact ((hT.mul (P.differentiable.differentiableOn.comp hΦ (mapsTo_univ _ _))).div
      (differentiableOn_const _) (fun _ _ => hLc)).add
        (D.differentiable.differentiableOn.mul
          (hS.differentiableOn.comp hΦ (fun z hz => (hleft z hz).1)))
  let J : ℂ → ℂ := fun z => D.eval z * F z
  have hJ : DifferentiableOn ℂ J U := D.differentiable.differentiableOn.mul hF
  have hAgree : ∀ z ∈ A ∩ V, J z = H z := by
    intro z hz
    have hlt := (hAnn z hz.2).mp hz.1
    have hh := hFS (Φ z) (hleft z hz.2).1 hlt
    rw [(hleft z hz.2).2] at hh
    obtain ⟨hne, he⟩ := hR (Φ z) (by simpa [mem_ball, dist_zero_right] using hlt)
    have hclear := hTQ z hz.2
    dsimp [J, H]
    rw [hh, he]
    field_simp
    linear_combination -(P.eval (Φ z)) * hclear
  let G := A.piecewise J H
  have hGA : ∀ z ∈ A, G z = J z := fun z hz => piecewise_eq_of_mem A J H hz
  have hGV : ∀ z ∈ V, G z = H z := by
    intro z hz
    by_cases ha : z ∈ A
    · exact (hGA z ha).trans (hAgree z ⟨ha, hz⟩)
    · exact piecewise_eq_of_notMem A J H ha
  have hG : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ V
    · have he : G =ᶠ[𝓝 z] H := Filter.eventually_of_mem (hV.mem_nhds hz) hGV
      exact he.differentiableAt_iff.mpr ((hH z hz).differentiableAt (hV.mem_nhds hz))
    · have ha : z ∈ A := hEA (by simpa [V] using hz)
      have he : G =ᶠ[𝓝 z] J := Filter.eventually_of_mem (hA.mem_nhds ha) hGA
      exact he.differentiableAt_iff.mpr
        ((hJ z (hAU ha)).differentiableAt (hU.mem_nhds (hAU ha)))
  have htΦ : Tendsto Φ (cocompact ℂ) (cocompact ℂ) := by
    suffices h : Tendsto (fun z => ‖Φ z‖) (cocompact ℂ) atTop by
      simpa only [Metric.cobounded_eq_cocompact] using tendsto_norm_atTop_iff_cobounded.mp h
    have hn : Tendsto (fun z => ‖Φ z / z‖) (cocompact ℂ) (𝓝 ‖(c : ℂ)‖) :=
      continuous_norm.continuousAt.tendsto.comp hlim
    have hh := hn.pos_mul_atTop (norm_pos_iff.mpr hc') tendsto_norm_cocompact_atTop
    apply hh.congr'
    filter_upwards [eventualNe 0] with z hz
    change ‖Φ z / z‖ * ‖z‖ = ‖Φ z‖
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  let n := max P.natDegree D.natDegree
  obtain ⟨p, hp⟩ := normalizedPoly P hc' hlim (le_max_left P.natDegree D.natDegree)
  have hid : Tendsto (fun z : ℂ => z / z) (cocompact ℂ) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventualNe 0] with z hz using (div_self hz).symm
  obtain ⟨d, hd⟩ := normalizedPoly D one_ne_zero hid (le_max_right P.natDegree D.natDegree)
  have hscaled : ∃ k : ℂ, Tendsto (fun z => G z * (z⁻¹)^n) (cocompact ℂ) (𝓝 k) := by
    have ht := ((hb.mul hp).div_const Q.leadingCoeff).add (hd.mul (hSzero.comp htΦ))
    refine ⟨_, ht.congr' ?_⟩
    filter_upwards [hE.compl_mem_cocompact] with z hz
    change _ = G z * (z⁻¹)^n
    rw [hGV z hz]
    dsimp [H, n]
    ring
  obtain ⟨k, hk⟩ := hscaled
  obtain ⟨N, hN⟩ := entirePoly n hG hk
  obtain ⟨a, ha⟩ := hEi.nonempty
  have he : Set.EqOn (fun z => N.eval z) J U :=
    N.differentiable.differentiableOn.analyticOnNhd hU |>.eqOn_of_preconnected_of_eventuallyEq
      (hJ.analyticOnNhd hU) hUc (hEU ha)
      (Filter.eventually_of_mem (hA.mem_nhds (hEA ha)) fun z hz => (hN z).trans (hGA z hz))
  obtain ⟨N', D', hnz, hdegree, hEq⟩ := cancelPoles hU hF.continuousOn N D hDne he
  exact ⟨N', D', hnz, hdegree.trans (hDdeg.trans hQdeg), hEq⟩
