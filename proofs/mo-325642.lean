import OMAStatements.S_mo_325642

open OMA.S_mo_325642

namespace Aux325642

lemma norm_flow (e s : ℝ) (z : ℂ) : ‖flow e s z‖ = Real.exp (e * s) * ‖z‖ := by
  unfold flow
  rw [norm_mul, Complex.norm_exp]
  simp

lemma memD (z : ℂ) : z ∈ Disc ↔ ‖z‖ ≤ 1 := by
  simp [Disc]

lemma reach0_norm (z w : ℂ) (h : Reach 0 z w) : ‖w‖ = ‖z‖ := by
  obtain ⟨t, rfl, _⟩ := h
  rw [norm_flow, zero_mul, Real.exp_zero, one_mul]

lemma flow_mem (e s : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (hes : e * s ≤ 0) : flow e s z ∈ Disc := by
  rw [memD, norm_flow]
  have h1 : Real.exp (e * s) ≤ 1 := Real.exp_le_one_iff.mpr hes
  calc Real.exp (e * s) * ‖z‖ ≤ 1 * 1 := mul_le_mul h1 hz (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma no_equiv (e : ℝ) (he : e ≠ 0) (h : Disc ≃ₜ Disc)
    (hh : ∀ z w : Disc, Reach 0 z w ↔ Reach e (h z) (h w)) : False := by
  have zeroD : (0 : ℂ) ∈ Disc := by
    rw [memD, norm_zero]
    exact zero_le_one
  have halfD : (((1 / 2 : ℝ) : ℂ)) ∈ Disc := by
    rw [memD, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  obtain ⟨O, hO⟩ : ∃ O : Disc, (O : ℂ) = 0 := ⟨⟨0, zeroD⟩, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : Disc, (z1 : ℂ) = ((1 / 2 : ℝ) : ℂ) := ⟨⟨_, halfD⟩, rfl⟩
  have hz1n : ‖(z1 : ℂ)‖ = 1 / 2 := by
    rw [hz1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  obtain ⟨p, hp⟩ : ∃ p : Disc, p = h z1 := ⟨_, rfl⟩
  have hpn : ‖(p : ℂ)‖ ≤ 1 := (memD _).mp p.2
  have hmul : ∀ n : ℕ, e * (-(n : ℝ) / e) = -(n : ℝ) := by
    intro n
    field_simp
  have hq_mem : ∀ n : ℕ, flow e (-(n : ℝ) / e) p ∈ Disc := by
    intro n
    apply flow_mem e _ _ hpn
    rw [hmul]
    exact neg_nonpos.mpr (Nat.cast_nonneg n)
  have hreach : ∀ n : ℕ, Reach e p (flow e (-(n : ℝ) / e) p) := by
    intro n
    refine ⟨-(n : ℝ) / e, rfl, ?_⟩
    intro s hs
    apply flow_mem e _ _ hpn
    have ht := hmul n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_or_gt 0 e with he0 | he0
      · have := mul_le_mul_of_nonneg_left h2 he0
        linarith
      · exact mul_nonpos_of_nonpos_of_nonneg he0.le h1
    · rcases le_or_gt 0 e with he0 | he0
      · exact mul_nonpos_of_nonneg_of_nonpos he0 h2
      · have := mul_le_mul_of_nonpos_left h1 he0.le
        linarith
  have hhalf : ∀ n : ℕ,
      ‖((h.symm ⟨flow e (-(n : ℝ) / e) p, hq_mem n⟩ : Disc) : ℂ)‖ = 1 / 2 := by
    intro n
    have hr := (hh z1 (h.symm ⟨_, hq_mem n⟩)).mpr (by
      rw [Homeomorph.apply_symm_apply, ← hp]
      exact hreach n)
    rw [reach0_norm _ _ hr]
    exact hz1n
  have htend : Filter.Tendsto
      (fun n : ℕ => (⟨flow e (-(n : ℝ) / e) p, hq_mem n⟩ : Disc)) Filter.atTop (nhds O) := by
    rw [tendsto_subtype_rng, hO]
    show Filter.Tendsto (fun n : ℕ => flow e (-(n : ℝ) / e) p) Filter.atTop (nhds 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hfun : (fun n : ℕ => ‖flow e (-(n : ℝ) / e) (p : ℂ)‖)
        = fun n : ℕ => Real.exp (-(n : ℝ)) * ‖(p : ℂ)‖ := by
      funext n
      rw [norm_flow, hmul]
    rw [hfun]
    have h0 : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h1 := h0.mul_const ‖(p : ℂ)‖
    rw [zero_mul] at h1
    exact h1
  have hcont : Continuous (fun q : Disc => ‖((h.symm q : Disc) : ℂ)‖) :=
    continuous_norm.comp (continuous_subtype_val.comp h.symm.continuous)
  have hlim := (hcont.tendsto O).comp htend
  have hconst : (fun q : Disc => ‖((h.symm q : Disc) : ℂ)‖) ∘
      (fun n : ℕ => (⟨flow e (-(n : ℝ) / e) p, hq_mem n⟩ : Disc)) = fun _ => (1 / 2 : ℝ) := by
    funext n
    exact hhalf n
  rw [hconst] at hlim
  have hu : ‖((h.symm O : Disc) : ℂ)‖ = 1 / 2 := tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨u, hu_def⟩ : ∃ u : Disc, u = h.symm O := ⟨_, rfl⟩
  rw [← hu_def] at hu
  have hun : ‖(u : ℂ)‖ ≤ 1 := (memD _).mp u.2
  have hneg_mem : -(u : ℂ) ∈ Disc := by
    rw [memD, norm_neg]
    exact hun
  have hr0 : Reach 0 (u : ℂ) (-(u : ℂ)) := by
    refine ⟨Real.pi, ?_, ?_⟩
    · unfold flow
      have h1 : (((0 : ℝ) : ℂ) + Complex.I) * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h1, Complex.exp_pi_mul_I]
      ring
    · intro s _
      apply flow_mem 0 _ _ hun
      rw [zero_mul]
  have hr1 := (hh u ⟨-(u : ℂ), hneg_mem⟩).mp hr0
  have hhu : h u = O := by
    rw [hu_def]
    exact Homeomorph.apply_symm_apply h O
  rw [hhu, hO] at hr1
  obtain ⟨t, ht, _⟩ := hr1
  have h0 : ((h ⟨-(u : ℂ), hneg_mem⟩ : Disc) : ℂ) = 0 := by
    rw [ht]
    unfold flow
    rw [mul_zero]
  have h2 : h ⟨-(u : ℂ), hneg_mem⟩ = h u := by
    rw [hhu]
    exact Subtype.ext (h0.trans hO.symm)
  have h3 := h.injective h2
  have h4 : -(u : ℂ) = (u : ℂ) := congrArg Subtype.val h3
  have h5 : (u : ℂ) = 0 := by
    have h6 : (2 : ℂ) * (u : ℂ) = 0 := by linear_combination (-1 : ℂ) * h4
    rcases mul_eq_zero.mp h6 with h7 | h7
    · norm_num at h7
    · exact h7
  rw [h5, norm_zero] at hu
  norm_num at hu

end Aux325642

open Aux325642 in
theorem OMA.solution : type_of% @OMA.S_mo_325642.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e t z
    have h1 : HasDerivAt (fun x : ℂ => Complex.exp (((e : ℂ) + Complex.I) * x))
        (Complex.exp (((e : ℂ) + Complex.I) * (t : ℂ)) * (((e : ℂ) + Complex.I) * 1)) (t : ℂ) :=
      ((hasDerivAt_id (t : ℂ)).const_mul ((e : ℂ) + Complex.I)).cexp
    have h2 := (h1.comp_ofReal).mul_const z
    have h3 : field e (flow e t z) = Complex.exp (((e : ℂ) + Complex.I) * (t : ℂ))
        * (((e : ℂ) + Complex.I) * 1) * z := by
      unfold field flow
      ring
    rw [h3]
    exact h2
  · intro e z
    unfold flow
    simp
  · intro e z w
    have h : (field e z - field 0 z) - (field e w - field 0 w) = (e : ℂ) * (z - w) := by
      unfold field
      push_cast
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · intro e z hz
    have h : field e z - field 0 z = (e : ℂ) * z := by
      unfold field
      push_cast
      ring
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg e) ((memD z).mp hz)
  · rintro e he ⟨h, hh⟩
    exact no_equiv e he h hh
