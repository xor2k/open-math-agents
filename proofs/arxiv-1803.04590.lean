import OMAStatements.S_arxiv_1803_04590
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_1803_04590

lemma ex_unit {m : ℕ} (hm : 1 ≤ m) : ∃ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩

lemma ex_dir {m : ℕ} (hm : 1 ≤ m) (w : EuclideanSpace ℝ (Fin m)) :
    ∃ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 ∧ @inner ℝ _ _ w u = ‖w‖ := by
  by_cases hw : w = 0
  · obtain ⟨u, hu⟩ := ex_unit hm
    exact ⟨u, hu, by simp [hw]⟩
  · have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h], ?_⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

lemma sky_iff {m : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin m)) (hne : p ≠ q) :
    (minkowskiSky p ∩ minkowskiSky q).Nonempty ↔ ‖q.2 - p.2‖ = |q.1 - p.1| := by
  constructor
  · rintro ⟨z, ⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩
    rw [h1, Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    have h4 : q.2 - p.2 = (q.1 - p.1) • u := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      rw [sub_eq_sub_iff_add_eq_add] at h3
      rw [← h3]; abel
    have hu' : ‖u‖ = 1 := hu
    rw [h4, norm_smul, hu', mul_one, Real.norm_eq_abs]
  · intro h
    have ht : q.1 - p.1 ≠ 0 := by
      intro h0
      rw [h0, abs_zero, norm_eq_zero] at h
      exact hne (Prod.ext (sub_eq_zero.mp h0).symm (sub_eq_zero.mp h).symm)
    have hu : ‖(q.1 - p.1)⁻¹ • (q.2 - p.2)‖ = 1 := by
      rw [norm_smul, h, norm_inv, Real.norm_eq_abs, inv_mul_cancel₀ (abs_ne_zero.mpr ht)]
    refine ⟨_, ⟨_, hu, rfl⟩, ⟨_, hu, ?_⟩⟩
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    have h5 : (q.1 - p.1) • ((q.1 - p.1)⁻¹ • (q.2 - p.2)) = q.2 - p.2 := smul_inv_smul₀ ht _
    rw [sub_smul] at h5
    rw [sub_eq_sub_iff_add_eq_add]
    rw [sub_eq_sub_iff_add_eq_add] at h5
    rw [add_comm p.2, h5]

lemma support_iff {m : ℕ} (hm : 1 ≤ m) (p q : ℝ × EuclideanSpace ℝ (Fin m)) :
    ((∀ u ∈ UnitSphere m, minkowskiSupport p u ≤ minkowskiSupport q u) ↔
      ‖q.2 - p.2‖ ≤ p.1 - q.1) ∧
    ((∀ u ∈ UnitSphere m, minkowskiSupport p u < minkowskiSupport q u) ↔
      ‖q.2 - p.2‖ < p.1 - q.1) := by
  obtain ⟨u, hu, hi⟩ := ex_dir hm (q.2 - p.2)
  have hu' : -u ∈ UnitSphere m := by
    change ‖-u‖ = 1
    rw [norm_neg, hu]
  have key : ∀ v ∈ UnitSphere m, -‖q.2 - p.2‖ ≤ @inner ℝ _ _ (q.2 - p.2) v := by
    intro v hv
    have h1 := abs_real_inner_le_norm (q.2 - p.2) v
    have h2 : ‖v‖ = 1 := hv
    rw [h2, mul_one] at h1
    exact (abs_le.mp h1).1
  simp only [inner_sub_left] at key hi
  unfold minkowskiSupport
  refine ⟨⟨fun h => ?_, fun h v hv => ?_⟩, ⟨fun h => ?_, fun h v hv => ?_⟩⟩
  · have := h _ hu'
    simp only [inner_neg_right] at this
    linarith
  · have := key v hv
    linarith
  · have := h _ hu'
    simp only [inner_neg_right] at this
    linarith
  · have := key v hv
    linarith

lemma ex_orth {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : ‖x‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin (m + 1)), ‖v‖ = 1 ∧ @inner ℝ _ _ x v = 0 := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hf := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := m) hx0
  haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (M := (Submodule.span ℝ {x})ᗮ) (by omega)
  obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : (Submodule.span ℝ {x})ᗮ)
  have hw0 : ‖w‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    rintro rfl
    exact hne rfl
  refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0], ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]

lemma inner_lt {m : ℕ} (x y : EuclideanSpace ℝ (Fin m))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) : @inner ℝ _ _ x y < 1 := by
  have h1 : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  rw [norm_sub_sq_real, hx, hy] at h1
  linarith

lemma ex_circle {m : ℕ} (hm : 1 ≤ m) (x y : EuclideanSpace ℝ (Fin (m + 1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ∃ (θ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))), 0 ≤ θ ∧ θ ≤ Real.pi ∧ ‖v‖ = 1 ∧
      @inner ℝ _ _ x v = 0 ∧ Real.cos θ • x + Real.sin θ • v = y := by
  by_cases h : y = -x
  · obtain ⟨v, hv, ho⟩ := ex_orth hm x hx
    exact ⟨Real.pi, v, Real.pi_pos.le, le_rfl, hv, ho, by simp [h]⟩
  · have h1 : @inner ℝ _ _ x y < 1 := inner_lt x y hx hy hne
    have h2 : @inner ℝ _ _ x (-y) < 1 :=
      inner_lt x (-y) hx (by rw [norm_neg, hy]) (fun e => h (by rw [e, neg_neg]))
    rw [inner_neg_right] at h2
    set c : ℝ := @inner ℝ _ _ x y with hc
    have hs : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    have hn : ‖y - c • x‖ = Real.sqrt (1 - c ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (y - c • x)), norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm, ← hc, norm_smul, hx, hy, mul_one, Real.norm_eq_abs, sq_abs]
      congr 1
      ring
    refine ⟨Real.arccos c, (Real.sqrt (1 - c ^ 2))⁻¹ • (y - c • x), Real.arccos_nonneg _,
      Real.arccos_le_pi _, ?_, ?_, ?_⟩
    · rw [norm_smul, hn, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel₀ hs.ne']
    · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx, ← hc]
      ring
    · rw [Real.cos_arccos (by linarith) h1.le, Real.sin_arccos, smul_inv_smul₀ hs.ne']
      abel

lemma norm_comb {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (ho : @inner ℝ _ _ x v = 0) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • x + b • v‖ = 1 := by
  have h : ‖a • x + b • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul, norm_smul,
      hx, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (a • x + b • v)]

end OMA_Helpers

open OMA.S_arxiv_1803_04590 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_04590.main := by
  refine ⟨fun p q h => sky_iff p q h, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm p q
    rw [(support_iff hm p q).1, (support_iff hm p q).2, (support_iff hm q p).1,
      (support_iff hm q p).2, norm_sub_rev p.2 q.2, le_abs, lt_abs, neg_sub]
    exact ⟨or_comm, or_comm⟩
  · intro m hm p q q' h1 h2 γ hγ h0 h1'
    have hc : ContinuousOn (fun s => ‖(γ s).2 - p.2‖ - |(γ s).1 - p.1|) (Set.Icc 0 1) :=
      ((hγ.snd.sub continuousOn_const).norm).sub ((hγ.fst.sub continuousOn_const).abs)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hc
      (show (0 : ℝ) ∈ Set.Ioo _ _ by
        simp only [h0, h1', Set.mem_Ioo]
        constructor <;> linarith)
    refine ⟨s, hs, ?_⟩
    by_cases hp : p = γ s
    · obtain ⟨u, hu⟩ := ex_unit hm
      rw [← hp, Set.inter_self]
      exact ⟨_, u, hu, rfl⟩
    · exact (sky_iff _ _ hp).mpr (sub_eq_zero.mp hs0)
  · intro m p q h
    have hn : ∀ s : ℝ, 0 ≤ s →
        ‖(p.2 + (1 + s) • (q.2 - p.2)) - p.2‖ = (1 + s) * ‖q.2 - p.2‖ := by
      intro s hs
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    refine ⟨fun s => (q.1, p.2 + (1 + s) • (q.2 - p.2)), by fun_prop, by simp, ?_, hn⟩
    intro s hs
    have hlt : |q.1 - p.1| < (1 + s) * ‖q.2 - p.2‖ := by
      nlinarith [mul_nonneg hs (norm_nonneg (q.2 - p.2))]
    rw [← Set.not_nonempty_iff_eq_empty, sky_iff]
    · simp only [hn s hs]
      exact hlt.ne'
    · intro e
      have h3 := hn s hs
      have e2 : p.2 = p.2 + (1 + s) • (q.2 - p.2) := congrArg (fun z => z.2) e
      rw [← e2, sub_self, norm_zero] at h3
      linarith [abs_nonneg (q.1 - p.1)]
  · rintro m s ⟨x, u⟩ ⟨hx, hu, ho⟩
    simp only at hx hu ho
    refine ⟨⟨?_, ?_, ?_⟩, by simp [sphereGeodesicFlow]⟩
    · exact norm_comb x u hx hu ho _ _ (Real.cos_sq_add_sin_sq s)
    · exact norm_comb x u hx hu ho _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq s)
    · have ho' : @inner ℝ _ _ u x = 0 := by rw [real_inner_comm, ho]
      simp only [sphereGeodesicFlow, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hx, hu, ho, ho']
      ring
  · intro m hm x y hx hy hne
    have e : einsteinSky (2 * Real.pi) y = einsteinSky 0 y := by
      simp [einsteinSky, sphereGeodesicFlow]
    refine ⟨e, ?_, ?_⟩
    · rw [e, Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨u, -, h1⟩, ⟨v, -, h2⟩⟩
      rw [h1] at h2
      simp [sphereGeodesicFlow] at h2
      exact hne h2.1.symm
    · obtain ⟨θ, v, h0, hpi, hv, ho, hxy⟩ := ex_circle hm x y hx hy hne
      have hp := Real.pi_pos
      set c := θ / (2 * Real.pi) with hc
      have hc0 : 0 ≤ c := by positivity
      have hc1 : c < 1 := by rw [hc, div_lt_one (by positivity)]; linarith
      have hcm : c * (2 * Real.pi) = θ := by rw [hc]; field_simp
      refine ⟨fun t => Real.cos (c * t) • x + Real.sin (c * t) • v,
        fun t => c • ((-Real.sin (c * t)) • x + Real.cos (c * t) • v), by simp, ?_, ?_, ?_, ?_⟩
      · simp only [hcm, hxy]
      · intro t
        exact norm_comb x v hx hv ho _ _ (Real.cos_sq_add_sin_sq _)
      · intro t
        have hl : HasDerivAt (fun t : ℝ => c * t) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hd := (hl.cos.smul_const x).add (hl.sin.smul_const v)
        have he : c • ((-Real.sin (c * t)) • x + Real.cos (c * t) • v) =
            (-Real.sin (c * t) * c) • x + (Real.cos (c * t) * c) • v := by
          rw [smul_add, smul_smul, smul_smul, mul_comm c (-Real.sin _),
            mul_comm c (Real.cos _)]
        beta_reduce
        rw [he]
        exact hd
      · intro t
        rw [norm_smul, norm_comb x v hx hv ho _ _
          (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq _), mul_one, Real.norm_eq_abs,
          abs_of_nonneg hc0]
        exact hc1
