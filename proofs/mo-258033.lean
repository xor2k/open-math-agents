import OMAStatements.S_mo_258033

open OMA.S_mo_258033

def planeLift258033 : P →ₗ[ℝ] (P → ℝ) where
  toFun v p := -v.2 * p.1 + v.1 * p.2
  map_add' v w := by
    funext p
    change -(v.2 + w.2) * p.1 + (v.1 + w.1) * p.2 =
      (-v.2 * p.1 + v.1 * p.2) + (-w.2 * p.1 + w.1 * p.2)
    ring
  map_smul' a v := by
    funext p
    change -(a * v.2) * p.1 + (a * v.1) * p.2 =
      a * (-v.2 * p.1 + v.1 * p.2)
    ring

lemma planeLift258033_ham (v : P) : Ham v (planeLift258033 v) := by
  constructor
  · change ContDiff ℝ ⊤ (fun p : P => -v.2 * p.1 + v.1 * p.2)
    fun_prop
  · intro p
    constructor
    · change deriv (fun t : ℝ => -v.2 * t + v.1 * p.2) p.1 = -v.2
      simpa using
        (((hasDerivAt_id p.1).const_mul (-v.2)).add_const (v.1 * p.2)).deriv
    · change deriv (fun t : ℝ => -v.2 * p.1 + v.1 * t) p.2 = v.1
      simpa using
        (((hasDerivAt_id p.2).const_mul v.1).const_add (-v.2 * p.1)).deriv

theorem OMA.solution : type_of% @OMA.S_mo_258033.main := by
  refine ⟨⟨planeLift258033, planeLift258033_ham⟩, ?_, ?_, ?_⟩
  · rintro ⟨L, hHam, hBracket⟩
    have hv := (hHam (1, 0)).2 (0, 0)
    have hw := (hHam (0, 1)).2 (0, 0)
    have h := hBracket (1, 0) (0, 1) (0, 0)
    unfold bracket at h
    rw [hv.1, hv.2, hw.1, hw.2] at h
    norm_num at h
  · let L : ℝ →ₗ[ℝ] (P → ℝ) :=
      planeLift258033.comp (LinearMap.prod (0 : ℝ →ₗ[ℝ] ℝ) LinearMap.id)
    have hHam (b : ℝ) : Ham (0, b) (L b) := by
      change Ham (0, b) (planeLift258033 (0, b))
      exact planeLift258033_ham (0, b)
    refine ⟨L, hHam, ?_⟩
    intro b c p
    unfold bracket
    rw [(hHam b).2 p |>.2, (hHam c).2 p |>.2]
    simp
  · rintro ⟨L, hHam, hInv⟩
    let f : ℝ → ℝ := fun t => L 1 (t, 0)
    have hf : ContDiff ℝ ⊤ f := by
      exact (hHam 1).1.comp (contDiff_id.prodMk contDiff_const)
    have hEnd : f 0 = f 1 := by
      simpa [f] using (hInv 1 1 0 (0, 0)).symm
    obtain ⟨c, hc, hDeriv⟩ :=
      exists_deriv_eq_slope f zero_lt_one hf.continuous.continuousOn
        (hf.differentiable (by simp)).differentiableOn
    have hNeg : deriv f c = -1 := ((hHam 1).2 (c, 0)).1
    rw [hEnd, sub_self, zero_div, hNeg] at hDeriv
    norm_num at hDeriv
