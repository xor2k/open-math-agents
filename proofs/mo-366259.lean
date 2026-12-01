import OMAStatements.S_mo_366259

namespace OMA.S_mo_366259

-- adapted from `classification` in proofs/mo-420620.lean
private lemma strictMono_or_strictAnti_of_deriv_ne_zero {u : ℝ → ℝ}
    (hu : Continuous u) (hne : ∀ x, deriv u x ≠ 0) :
    StrictMono u ∨ StrictAnti u := by
  have hinj : Function.Injective u := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hlt hu.continuousOn hab
      exact (hne x hx).elim
    · exact heq
    · obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hgt hu.continuousOn hab.symm
      exact (hne x hx).elim
  exact hu.strictMono_of_inj hinj

private lemma no_solution_line :
    ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ ∀ x, deriv u x ^ 2 + x ^ 2 * u x = 1 := by
  rintro ⟨u, hu, heq⟩
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv u) :=
    (hu.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).differentiable_deriv_two
  have hne (x : ℝ) : deriv u x ≠ 0 := by
    intro hz
    have hxu : x ^ 2 * u x = 1 := by simpa [hz] using heq x
    have hderiv := (((hdd x).hasDerivAt.pow 2).add
      (((hasDerivAt_id x).pow 2).mul (hd x).hasDerivAt))
    have hconst : (fun y => deriv u y ^ 2 + y ^ 2 * u y) = fun _ => (1 : ℝ) :=
      funext heq
    change HasDerivAt (fun y => deriv u y ^ 2 + y ^ 2 * u y) _ x at hderiv
    rw [hconst] at hderiv
    have hzero := hderiv.deriv
    simp [hz] at hzero
    rcases hzero with hx | hux
    · simp [hx] at hxu
    · simp [hux] at hxu
  have hmono := strictMono_or_strictAnti_of_deriv_ne_zero hu.continuous hne
  -- The bounds on both tails force a monotone solution to be nonpositive.
  have hnonpos (x : ℝ) : u x ≤ 0 := by
    by_contra! hx
    let y := |x| + 1 + (u x)⁻¹
    have hinv : 0 < (u x)⁻¹ := inv_pos.mpr hx
    have hy : 1 ≤ y := by
      dsimp [y]
      linarith [abs_nonneg x]
    have hxy : |x| < y := by
      dsimp [y]
      linarith
    obtain ⟨t, ht, hut⟩ : ∃ t : ℝ, t ^ 2 = y ^ 2 ∧ u x ≤ u t := by
      rcases hmono with hmono | hanti
      · exact ⟨y, rfl, (hmono ((le_abs_self x).trans_lt hxy)).le⟩
      · refine ⟨-y, by ring, (hanti ?_).le⟩
        linarith [neg_le_abs x]
    have hbound : y ^ 2 * u x ≤ 1 := calc
      y ^ 2 * u x ≤ y ^ 2 * u t := mul_le_mul_of_nonneg_left hut (sq_nonneg y)
      _ ≤ 1 := by
        rw [← ht]
        linarith [heq t, sq_nonneg (deriv u t)]
    have hlarge : 1 < y * u x := by
      have hlt : (u x)⁻¹ < y := by
        dsimp [y]
        linarith [abs_nonneg x]
      simpa [inv_mul_cancel₀ hx.ne'] using mul_lt_mul_of_pos_right hlt hx
    have hle : y * u x ≤ y ^ 2 * u x := by
      rw [pow_two, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hy
    exact (hlarge.trans_le (hle.trans hbound)).false
  -- The mean value theorem now forces a change of at least the interval length.
  have hsteep {a b : ℝ} (hab : a < b) : b - a ≤ |u b - u a| := by
    obtain ⟨z, _, hz⟩ :=
      exists_deriv_eq_slope u hab hu.continuous.continuousOn hd.differentiableOn
    have hsquare : 1 ≤ deriv u z ^ 2 := by
      linarith [heq z, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) (hnonpos z)]
    have habs := (one_le_sq_iff_one_le_abs _).mp hsquare
    rw [hz, abs_div, abs_of_pos (sub_pos.mpr hab)] at habs
    simpa using (le_div_iff₀ (sub_pos.mpr hab)).mp habs
  let a := 1 - u 0
  have ha : 0 < a := by
    dsimp [a]
    linarith [hnonpos 0]
  rcases hmono with hmono | hanti
  · have h := hsteep ha
    rw [sub_zero, abs_of_pos (sub_pos.mpr (hmono ha))] at h
    dsimp [a] at h
    linarith [hnonpos a]
  · have ha' : -a < 0 := neg_lt_zero.mpr ha
    have h := hsteep ha'
    rw [zero_sub, neg_neg, abs_of_neg (sub_neg.mpr (hanti ha'))] at h
    dsimp [a] at h
    linarith [hnonpos (-a)]

private lemma no_solution_circle :
    ¬ ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ Function.Periodic u 1 ∧
      ∀ x, deriv u x ^ 2 = 1 := by
  rintro ⟨u, hu, hp, heq⟩
  have hend : u 0 = u 1 := by simpa using (hp 0).symm
  obtain ⟨x, _, hx⟩ :=
    exists_deriv_eq_zero (show (0 : ℝ) < 1 by norm_num) hu.continuous.continuousOn hend
  simpa [hx] using heq x

end OMA.S_mo_366259

theorem OMA.solution : type_of% @OMA.S_mo_366259.main := by
  refine ⟨⟨fun x => x ^ 2, contDiff_id.pow 2, OMA.S_mo_366259.no_solution_line⟩,
    OMA.S_mo_366259.no_solution_circle⟩
