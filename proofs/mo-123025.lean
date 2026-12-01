import OMAStatements.S_mo_123025

/-!
Robert Israel's comments on MathOverflow question 123025 identify the Joukowski map
`J(t) = t + 1/t` and the condition on the modulus of the derivative in image coordinates.
On the punctured unit disk, put `H(t) = t - t³/3`. Then `J = f ∘ H` defines a
conformal map with `f'(H(t)) = -1/t²`, so the density is `‖t‖⁴`.
-/

open Filter Function Set
open scoped Topology

namespace Mo123025

noncomputable section

private def puncturedDisk : Set ℂ := {t : ℂ | ‖t‖ < 1} \ {0}

private lemma puncturedDisk_open : IsOpen puncturedDisk :=
  (isOpen_lt continuous_norm continuous_const).sdiff isClosed_singleton

private lemma puncturedDisk_nonempty : puncturedDisk.Nonempty := by
  refine ⟨(2 : ℂ)⁻¹, ?_⟩
  change ‖(2 : ℂ)⁻¹‖ < 1 ∧ (2 : ℂ)⁻¹ ≠ 0
  norm_num

private def cubic (t : ℂ) : ℂ := t - t ^ 3 / 3

private lemma cubic_injOn : InjOn cubic puncturedDisk := by
  intro a ha b hb hab
  have hsum : ‖a ^ 2 + a * b + b ^ 2‖ < 3 := by
    calc
      _ ≤ ‖a ^ 2‖ + ‖a * b‖ + ‖b ^ 2‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < 3 := by
        simp only [norm_pow, norm_mul]
        have haa := pow_lt_one₀ (norm_nonneg a) ha.1 (by decide : (2 : ℕ) ≠ 0)
        have hab' := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha.1 hb.1.le
        have hbb := pow_lt_one₀ (norm_nonneg b) hb.1 (by decide : (2 : ℕ) ≠ 0)
        linarith
  have hne : (3 : ℂ) - (a ^ 2 + a * b + b ^ 2) ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, Complex.norm_ofNat] at hsum
    exact (lt_irrefl _ hsum)
  have hfactor : (a - b) * (3 - (a ^ 2 + a * b + b ^ 2)) = 0 := by
    unfold cubic at hab
    linear_combination 3 * hab
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hne)

private lemma cubic_hasStrictDerivAt (t : ℂ) : HasStrictDerivAt cubic (1 - t ^ 2) t := by
  have heq : 1 - 3 * t ^ 2 / 3 = 1 - t ^ 2 := by ring
  rw [← heq]
  exact (hasStrictDerivAt_id t).fun_sub ((hasStrictDerivAt_pow 3 t).div_const (3 : ℂ))

private lemma cubic_deriv_ne_zero {t : ℂ} (ht : t ∈ puncturedDisk) : 1 - t ^ 2 ≠ 0 := by
  intro h
  have hn := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
  simp only [norm_one, norm_pow] at hn
  exact (ne_of_lt (pow_lt_one₀ (norm_nonneg t) ht.1 (by decide : (2 : ℕ) ≠ 0))) hn.symm

private lemma cubic_image_open : IsOpen (cubic '' puncturedDisk) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  rw [← (cubic_hasStrictDerivAt t).map_nhds_eq (cubic_deriv_ne_zero ht)]
  exact image_mem_map (puncturedDisk_open.mem_nhds ht)

private def joukowski (t : ℂ) : ℂ := t + t⁻¹

private lemma eq_or_mul_eq_one_of_add_inv_eq {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a + a⁻¹ = b + b⁻¹) : a = b ∨ a * b = 1 := by
  have hfactor : (a - b) * (a * b - 1) = 0 := by
    calc
      _ = (a + a⁻¹ - (b + b⁻¹)) * (a * b) := by
        field_simp
        ring
      _ = 0 := by rw [h, sub_self, zero_mul]
  simpa only [mul_eq_zero, sub_eq_zero] using hfactor

private lemma joukowski_injOn : InjOn joukowski puncturedDisk := by
  intro a ha b hb hab
  refine (eq_or_mul_eq_one_of_add_inv_eq ha.2 hb.2 hab).resolve_right ?_
  intro h
  have hlt : ‖a * b‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha.1 hb.1.le
  rw [h, norm_one] at hlt
  exact lt_irrefl _ hlt

private def meshMap : ℂ → ℂ := joukowski ∘ invFunOn cubic puncturedDisk

private lemma meshMap_cubic {t : ℂ} (ht : t ∈ puncturedDisk) :
    meshMap (cubic t) = joukowski t :=
  congrArg joukowski (cubic_injOn.leftInvOn_invFunOn ht)

private lemma meshMap_injOn : InjOn meshMap (cubic '' puncturedDisk) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [meshMap_cubic ha, meshMap_cubic hb] at hab
  exact congrArg cubic (joukowski_injOn ha hb hab)

private lemma meshMap_hasDerivAt {t : ℂ} (ht : t ∈ puncturedDisk) :
    HasDerivAt meshMap (-(t ^ 2)⁻¹) (cubic t) := by
  have hne := cubic_deriv_ne_zero ht
  have hleft : ∀ᶠ u in 𝓝 t, invFunOn cubic puncturedDisk (cubic u) = u := by
    filter_upwards [puncturedDisk_open.mem_nhds ht] with u hu
    exact cubic_injOn.leftInvOn_invFunOn hu
  have hinv := (cubic_hasStrictDerivAt t).to_local_left_inverse hne hleft
  have hj : HasDerivAt joukowski (1 - (t ^ 2)⁻¹) (invFunOn cubic puncturedDisk (cubic t)) := by
    rw [cubic_injOn.leftInvOn_invFunOn ht]
    rw [sub_eq_add_neg]
    exact (hasDerivAt_id t).fun_add (hasDerivAt_inv ht.2)
  have heq : (1 - (t ^ 2)⁻¹) * (1 - t ^ 2)⁻¹ = -(t ^ 2)⁻¹ := by
    field_simp [show t ≠ 0 from ht.2, hne]
    ring
  rw [← heq]
  exact hj.comp (cubic t) hinv.hasDerivAt

private lemma meshMap_density {t : ℂ} (ht : t ∈ puncturedDisk) :
    (‖deriv meshMap (cubic t)‖ ^ 2)⁻¹ = ‖t‖ ^ 4 := by
  rw [(meshMap_hasDerivAt ht).deriv]
  simp [← pow_mul]

private lemma joukowski_focal_sum {t : ℂ} (ht : t ≠ 0) :
    dist (joukowski t) (-2) + dist (joukowski t) 2 = 2 * (‖t‖ + ‖t‖⁻¹) := by
  have hleft : joukowski t - (-2) = (t + 1) ^ 2 / t := by
    unfold joukowski
    field_simp
    ring
  have hright : joukowski t - 2 = (t - 1) ^ 2 / t := by
    unfold joukowski
    field_simp
    ring
  simp only [dist_eq_norm, hleft, hright, norm_div, norm_pow]
  rw [← add_div, parallelogram_law_with_norm ℂ t (1 : ℂ), norm_one, one_pow]
  field_simp [norm_ne_zero_iff.mpr ht]

private lemma exists_joukowski_preimage (w : ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ joukowski t = w := by
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -w) (c := 1)
    one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hj : joukowski t = w := by
    unfold joukowski
    field_simp
    linear_combination ht
  by_cases hn : ‖t‖ ≤ 1
  · exact ⟨t, ht0, hn, hj⟩
  · refine ⟨t⁻¹, inv_ne_zero ht0, ?_, ?_⟩
    · rw [norm_inv]
      exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hn)).le
    · simpa only [joukowski, inv_inv, add_comm] using hj

private lemma joukowski_image_circle_eq_ellipse {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    joukowski '' {t : ℂ | ‖t‖ = r} =
      {w : ℂ | dist w (-2) + dist w 2 = 2 * (r + r⁻¹)} := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    change ‖t‖ = r at ht
    have ht0 : t ≠ 0 := norm_pos_iff.mp (by rwa [ht])
    change dist (joukowski t) (-2) + dist (joukowski t) 2 = _
    rw [joukowski_focal_sum ht0, ht]
  · intro hw
    obtain ⟨t, ht, htn, rfl⟩ := exists_joukowski_preimage w
    change dist (joukowski t) (-2) + dist (joukowski t) 2 = _ at hw
    rw [joukowski_focal_sum ht] at hw
    have heq : ‖t‖ + ‖t‖⁻¹ = r + r⁻¹ := by linarith
    refine ⟨t, ?_, rfl⟩
    exact (eq_or_mul_eq_one_of_add_inv_eq (norm_ne_zero_iff.mpr ht) hr.ne' heq).resolve_right
      (ne_of_lt (mul_lt_one_of_nonneg_of_lt_one_right htn hr.le hr₁))

private lemma joukowski_focal_bound {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    dist (-2 : ℂ) 2 < 2 * (r + r⁻¹) := by
  have hdist : dist (-2 : ℂ) 2 = 4 := by
    rw [dist_eq_norm, show (-2 : ℂ) - 2 = -(4 : ℂ) by norm_num, norm_neg, Complex.norm_ofNat]
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hr₁.ne)
  have hlt : 2 < r + r⁻¹ := by
    apply (mul_lt_mul_iff_left₀ hr).mp
    rw [add_mul, inv_mul_cancel₀ hr.ne', ← pow_two]
    nlinarith only [hsq]
  rw [hdist]
  linarith

private lemma meshMap_level_eq {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    meshMap '' {z : ℂ | z ∈ cubic '' puncturedDisk ∧ (‖deriv meshMap z‖ ^ 2)⁻¹ = r ^ 4} =
      joukowski '' {t : ℂ | ‖t‖ = r} := by
  ext w
  constructor
  · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hlevel⟩, rfl⟩
    change (‖deriv meshMap (cubic t)‖ ^ 2)⁻¹ = r ^ 4 at hlevel
    rw [meshMap_density ht] at hlevel
    have hnorm := (pow_left_inj₀ (norm_nonneg t) hr.le (by decide : (4 : ℕ) ≠ 0)).mp hlevel
    exact ⟨t, hnorm, (meshMap_cubic ht).symm⟩
  · rintro ⟨t, hnorm, rfl⟩
    change ‖t‖ = r at hnorm
    have ht : t ∈ puncturedDisk := ⟨hnorm.trans_lt hr₁, norm_pos_iff.mp (by rwa [hnorm])⟩
    refine ⟨cubic t, ⟨mem_image_of_mem cubic ht, ?_⟩, meshMap_cubic ht⟩
    rw [meshMap_density ht, hnorm]

end
end Mo123025

open Mo123025 in
theorem OMA.solution : type_of% @OMA.S_mo_123025.main := by
  refine ⟨cubic '' puncturedDisk, meshMap, puncturedDisk_nonempty.image cubic,
    cubic_image_open, meshMap_injOn, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hd := meshMap_hasDerivAt ht
    rw [hd.deriv]
    exact ⟨hd, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ ht.2))⟩
  · intro c
    dsimp only
    rintro ⟨_, _, ⟨⟨t, ht, rfl⟩, hc⟩, _⟩
    change (‖deriv meshMap (cubic t)‖ ^ 2)⁻¹ = c at hc
    rw [meshMap_density ht] at hc
    subst c
    have hr : 0 < ‖t‖ := norm_pos_iff.mpr ht.2
    have hr₁ : ‖t‖ < 1 := ht.1
    refine ⟨-2, 2, 2 * (‖t‖ + ‖t‖⁻¹), by norm_num, joukowski_focal_bound hr hr₁, ?_⟩
    rw [meshMap_level_eq hr hr₁, joukowski_image_circle_eq_ellipse hr hr₁]
