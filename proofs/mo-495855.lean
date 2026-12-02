import OMAStatements.S_mo_495855

private theorem zero_on_nonneg {u u' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t) (hzero : u 0 = 0)
    (hbound : ∀ t, ‖u' t‖ ≤ C * ‖u t‖) {t : ℝ} (ht : 0 ≤ t) : u t = 0 := by
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun s =>
    (hderiv s).continuousAt
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont.continuousOn
    (fun s _ => (hderiv s).hasDerivWithinAt) hzero (fun s _ => hbound s) t ⟨ht, le_rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hG₀
  have hcomp (x : ℝ → OMA.S_mo_495855.V n) (hx : OMA.S_mo_495855.Solves F x₀ x)
      (t : ℝ) : HasDerivAt (G ∘ x) (fderiv ℝ G (x t) (F (x t))) t :=
    (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hx.2 t)
  constructor
  · rintro ⟨x, hx⟩ ⟨C, _, hC⟩
    refine ⟨x, hx, fun t => ?_⟩
    have hzero : (G ∘ x) 0 = 0 := by simpa only [Function.comp_apply, hx.1] using hG₀
    by_cases ht : 0 ≤ t
    · exact zero_on_nonneg (hcomp x hx) hzero (fun s => hC (x s)) ht
    · have hreverse (s : ℝ) : HasDerivAt (fun r => G (x (-r)))
          (-(fderiv ℝ G (x (-s)) (F (x (-s))))) s := by
        simpa only [Function.comp_def, neg_smul, one_smul] using
          (hcomp x hx (-s)).scomp s (hasDerivAt_neg' s)
      have h := zero_on_nonneg hreverse (by simpa only [neg_zero, Function.comp_apply] using hzero)
        (fun s => by simpa only [norm_neg] using hC (x (-s))) (neg_nonneg.mpr (le_of_not_ge ht))
      simpa only [neg_neg] using h
  · rintro hne ⟨x, hx, hzero⟩
    have hconst : G ∘ x = fun _ => 0 := funext hzero
    have hd := hcomp x hx 0
    rw [hconst, hx.1] at hd
    exact hne (hd.unique (hasDerivAt_const 0 0))
