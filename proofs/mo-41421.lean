import OMAStatements.S_mo_41421

namespace OMA.H41421
open Filter Topology Set MeasureTheory Real
open scoped ContDiff

noncomputable def g (s : ℝ) : ℝ := Real.exp (-1 * s ^ 2)
noncomputable def G (z : ℝ) : ℝ := ∫ s in (0:ℝ)..z, g s
noncomputable def L : ℝ := √(π / 1) / 2
noncomputable def u (p : ℝ × ℝ) : ℝ := if 0 < p.1 then G (p.2 / (2 * √p.1)) / L else 1

lemma g_cont : Continuous g := by unfold g; fun_prop

lemma G_hasDeriv (z : ℝ) : HasDerivAt G (g z) z :=
  (g_cont.integral_hasStrictDerivAt 0 z).hasDerivAt

lemma g_hasDeriv (z : ℝ) : HasDerivAt g (g z * (-1 * (2 * z))) z := by
  have := ((hasDerivAt_pow 2 z).const_mul (-1)).exp
  unfold g
  convert this using 1
  norm_num

lemma G_smooth : ContDiff ℝ ∞ G := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun z => (G_hasDeriv z).differentiableAt, ?_⟩
  have : deriv G = g := funext fun z => (G_hasDeriv z).deriv
  rw [this]; unfold g; fun_prop

lemma L_pos : 0 < L := by unfold L; have := pi_pos; positivity

lemma divc (y c : ℝ) : HasDerivAt (fun x : ℝ => x / c) (1 / c) y := (hasDerivAt_id' y).div_const c

end OMA.H41421

open OMA.H41421 in
theorem OMA.solution : type_of% @OMA.S_mo_41421.main := by
  open Filter Topology Set MeasureTheory Real in
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have : u =ᶠ[𝓝 (t,x)] fun p => G (p.2 / (2 * √p.1)) / L := by
      filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds (show (t,x) ∈ Prod.fst ⁻¹' Ioi 0 from ht)] with p hp
      exact if_pos hp
    apply ContDiffAt.congr_of_eventuallyEq _ this
    have hs : 0 < √t := sqrt_pos.2 ht
    exact (G_smooth.contDiffAt.comp _ (contDiffAt_snd.div (contDiffAt_const.mul (contDiffAt_fst.sqrt (ne_of_gt ht))) (by simp; exact hs.ne'))).div_const L
  · intro t ht x hx
    have hs : 0 < √t := sqrt_pos.2 ht
    have h1 : (fun s => u (s,x)) =ᶠ[𝓝 t] fun s => G (x / (2 * √s)) / L := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [u, hs]
    rw [h1.deriv_eq]
    have hsq : HasDerivAt (fun s => 2 * √s) (2 * (1 / (2 * √t))) t :=
      (hasDerivAt_sqrt ht.ne').const_mul 2
    have hz : HasDerivAt (fun s => x / (2 * √s)) ((0 * (2 * √t) - x * (2 * (1 / (2 * √t)))) / (2 * √t) ^ 2) t :=
      (hasDerivAt_const t x).div hsq (by positivity)
    rw [show deriv (fun s => G (x / (2 * √s)) / L) t = _ from (((G_hasDeriv _).comp t hz).div_const L).deriv]
    have h2 : (fun y => u (t,y)) = fun y => G (y / (2 * √t)) / L := funext fun y => by simp [u, ht]
    rw [h2]
    have h3 : deriv (fun y => G (y / (2 * √t)) / L) = fun y => g (y / (2 * √t)) * (1 / (2 * √t)) / L :=
      funext fun y => (((G_hasDeriv _).comp y (divc y (2 * √t))).div_const L).deriv
    rw [h3]
    rw [show deriv (fun y => g (y / (2 * √t)) * (1 / (2 * √t)) / L) x = _ from ((((g_hasDeriv _).comp x (divc x (2 * √t))).mul_const (1 / (2 * √t))).div_const L).deriv]
    have ht' : t = √t ^ 2 := (sq_sqrt ht.le).symm
    generalize √t = r at hs ht' ⊢
    subst ht'
    field_simp
    ring
  · intro t ht
    simp [u, ht, G]
  · intro x hx
    have he : (fun t => u (t,x)) =ᶠ[𝓝[>] 0] fun t => G (x / (2 * √t)) / L := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [u, show (0:ℝ) < t from ht]
    refine Tendsto.congr' he.symm ?_
    have h2 : Tendsto (fun t : ℝ => 2 * √t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 2 * √t) (𝓝[>] 0) (𝓝 (2 * √0)) :=
          ((continuous_const.mul continuous_sqrt).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos two_pos (sqrt_pos.2 ht)
    have h3 : Tendsto (fun t : ℝ => x / (2 * √t)) (𝓝[>] 0) atTop := by
      have := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hx
      refine this.congr fun t => ?_
      simp [div_eq_mul_inv]
    have hI : IntegrableOn g (Ioi 0) := (integrable_exp_neg_mul_sq one_pos).integrableOn
    have h4 := (intervalIntegral_tendsto_integral_Ioi 0 hI h3).div_const L
    have hL : ∫ s in Ioi 0, g s = L := integral_gaussian_Ioi 1
    rw [hL, div_self L_pos.ne'] at h4
    exact h4
  · intro h
    have hT : Tendsto (fun t : ℝ => (t, (0:ℝ))) (𝓝[>] 0) (𝓝[Ioi 0 ×ˢ Ici 0] ((0:ℝ),(0:ℝ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Continuous.tendsto (by fun_prop : Continuous fun t : ℝ => (t, (0:ℝ))) 0)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨ht, by simp⟩
    have h1 := h.tendsto.comp hT
    have hu0 : u (0,0) = 1 := by simp [u]
    rw [hu0] at h1
    have h0 : Tendsto (fun t : ℝ => u (t, 0)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [u, show (0:ℝ) < t from ht, G]
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
