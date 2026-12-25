import OMAStatements.S_mo_273272

open OMA.S_mo_273272

namespace OMA.P273272

open Metric Filter Topology

section radial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- radial map with profile `φ` -/
noncomputable def rad (φ : ℝ → ℝ) (x : E) : E := (φ ‖x‖ / ‖x‖) • x

theorem rad_zero (φ : ℝ → ℝ) : rad φ (0 : E) = 0 := smul_zero _

theorem norm_rad {φ : ℝ → ℝ} (h0 : φ 0 = 0) (x : E) (hn : 0 ≤ φ ‖x‖) : ‖rad φ x‖ = φ ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [rad_zero, norm_zero, h0]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [rad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (norm_nonneg x)), div_mul_cancel₀ _ this]

theorem rad_lin {φ : ℝ → ℝ} {k : ℝ} (x : E) (h : φ ‖x‖ = k * ‖x‖) : rad φ x = k • x := by
  by_cases hx : x = 0
  · subst hx
    rw [rad_zero, smul_zero]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [rad, h, mul_div_cancel_right₀ _ this]

theorem rad_id {φ : ℝ → ℝ} (x : E) (h : φ ‖x‖ = ‖x‖) : rad φ x = x := by
  rw [rad_lin x (k := 1) (by rw [h, one_mul]), one_smul]

theorem rad_rad {φ ψ : ℝ → ℝ} (h0 : φ 0 = 0) (h0' : ψ 0 = 0) (x : E) (hn : 0 ≤ φ ‖x‖) (h : ψ (φ ‖x‖) = ‖x‖) :
    rad ψ (rad φ x) = x := by
  by_cases hx : x = 0
  · subst hx
    rw [rad_zero, rad_zero]
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h2 : φ ‖x‖ ≠ 0 := fun h3 => h1 (by rw [← h, h3, h0'])
    have h3 : rad ψ (rad φ x) = (ψ ‖rad φ x‖ / ‖rad φ x‖) • rad φ x := rfl
    rw [h3, norm_rad h0 x hn, h, rad, smul_smul, div_mul_div_cancel₀ h2, div_self h1, one_smul]

theorem rad_contAt {φ : ℝ → ℝ} {k r : ℝ} (hr : 0 < r) (hl : ∀ t, 0 ≤ t → t ≤ r → φ t = k * t) (x : E)
    (hφ : x ≠ 0 → ContinuousAt φ ‖x‖) : ContinuousAt (rad φ) x := by
  by_cases hx : x = 0
  · subst hx
    have : (rad φ : E → E) =ᶠ[𝓝 0] fun x => k • x := by
      filter_upwards [ball_mem_nhds (0 : E) hr] with x hx
      exact rad_lin x (hl _ (norm_nonneg x) (mem_ball_zero_iff.1 hx).le)
    exact (continuous_const_smul k).continuousAt.congr this.symm
  · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h2 : ContinuousAt (fun x : E => φ ‖x‖) x :=
      ContinuousAt.comp (f := fun x : E => ‖x‖) (g := φ) (hφ hx) continuous_norm.continuousAt
    exact (h2.div continuous_norm.continuousAt h1).smul continuousAt_id

variable (E) in
theorem exRad {φ ψ : ℝ → ℝ} {k l r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (cφ : Continuous φ) (cψ : Continuous ψ)
    (hφ : ∀ t, 0 ≤ t → t ≤ r → φ t = k * t) (hψ : ∀ t, 0 ≤ t → t ≤ r' → ψ t = l * t)
    (nφ : ∀ t, 0 ≤ t → 0 ≤ φ t) (nψ : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (h1 : ∀ t, 0 ≤ t → ψ (φ t) = t) (h2 : ∀ t, 0 ≤ t → φ (ψ t) = t) : ∃ Φ : E ≃ₜ E, ∀ x, Φ x = rad φ x := by
  have h0 : φ 0 = 0 := by rw [hφ 0 le_rfl hr.le, mul_zero]
  have h0' : ψ 0 = 0 := by rw [hψ 0 le_rfl hr'.le, mul_zero]
  exact ⟨{ toFun := rad φ
           invFun := rad ψ
           left_inv := fun x => rad_rad h0 h0' x (nφ _ (norm_nonneg x)) (h1 _ (norm_nonneg x))
           right_inv := fun x => rad_rad h0' h0 x (nψ _ (norm_nonneg x)) (h2 _ (norm_nonneg x))
           continuous_toFun := continuous_iff_continuousAt.2 fun x => rad_contAt hr hφ x fun _ => cφ.continuousAt
           continuous_invFun := continuous_iff_continuousAt.2 fun x => rad_contAt hr' hψ x fun _ => cψ.continuousAt },
    fun _ => rfl⟩

/-- slope one up to `r` and slope `k` after it -/
noncomputable def kink (r k t : ℝ) : ℝ := t + (k - 1) * max (t - r) 0

theorem kink_le {r k t : ℝ} (h : t ≤ r) : kink r k t = t := by
  rw [kink, max_eq_right (by linarith), mul_zero, add_zero]

theorem kink_ge {r k t : ℝ} (h : r ≤ t) : kink r k t = r + k * (t - r) := by
  rw [kink, max_eq_left (by linarith)]; ring

theorem kink_inv {r k : ℝ} (hk : 0 < k) (t : ℝ) : kink r k⁻¹ (kink r k t) = t := by
  rcases le_total t r with h | h
  · rw [kink_le h, kink_le h]
  · rw [kink_ge h, kink_ge (by nlinarith [mul_nonneg hk.le (sub_nonneg.2 h)])]
    field_simp
    ring

theorem kink_nonneg {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ kink r k t := by
  rcases le_total t r with h | h
  · rwa [kink_le h]
  · rw [kink_ge h]
    have := mul_nonneg hk.le (sub_nonneg.2 h)
    linarith

theorem kink_cont (r k : ℝ) : Continuous (kink r k) := by unfold kink; fun_prop

variable (E) in
theorem exKink {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ∃ Φ : E ≃ₜ E, (∀ x, ‖x‖ ≤ r → Φ x = x) ∧ ∀ x, ‖Φ x‖ = kink r k ‖x‖ := by
  have hk' : 0 < k⁻¹ := inv_pos.2 hk
  obtain ⟨Φ, h⟩ := exRad E (k := 1) (l := 1) hr hr (kink_cont r k) (kink_cont r k⁻¹)
    (fun t _ h => by rw [kink_le h, one_mul]) (fun t _ h => by rw [kink_le h, one_mul])
    (kink_nonneg hr hk) (kink_nonneg hr hk') (fun t _ => kink_inv hk t)
    (fun t _ => by have := kink_inv (r := r) hk' t; rwa [inv_inv] at this)
  refine ⟨Φ, fun x hx => ?_, fun x => ?_⟩
  · rw [h, rad_id x (kink_le hx)]
  · rw [h, norm_rad (kink_le hr.le) x (kink_nonneg hr hk _ (norm_nonneg x))]

/-- identity outside a closed ball -/
def CS (g : E ≃ₜ E) : Prop := ∃ r : ℝ, ∀ x, r < ‖x‖ → g x = x

theorem CS.mul {f g : E ≃ₜ E} (hf : CS f) (hg : CS g) : CS (f * g) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  refine ⟨max r s, fun x hx => ?_⟩
  rw [Homeomorph.mul_apply, hs x (lt_of_le_of_lt (le_max_right _ _) hx), hr x (lt_of_le_of_lt (le_max_left _ _) hx)]

theorem CS.inv {f : E ≃ₜ E} (hf : CS f) : CS f⁻¹ := by
  obtain ⟨r, hr⟩ := hf
  refine ⟨r, fun x hx => ?_⟩
  rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq, hr x hx]

theorem img_bdd [ProperSpace E] (h : E ≃ₜ E) (r : ℝ) : ∃ s : ℝ, ∀ x, ‖x‖ ≤ r → ‖h x‖ ≤ s := by
  obtain ⟨s, hs⟩ := ((isCompact_closedBall (0 : E) r).image h.continuous).isBounded.exists_norm_le
  exact ⟨s, fun x hx => hs _ ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩⟩

theorem CS.conj [ProperSpace E] {f : E ≃ₜ E} (hf : CS f) (h : E ≃ₜ E) : CS (h * f * h⁻¹) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := img_bdd h r
  refine ⟨s, fun x hx => ?_⟩
  have h1 : r < ‖h.symm x‖ := by
    by_contra hc
    have := hs _ (not_lt.1 hc)
    rw [Homeomorph.apply_symm_apply] at this
    linarith
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply, hr _ h1, Homeomorph.apply_symm_apply]

/-- on every ball `h` agrees with a homeomorphism which is the identity near infinity -/
def Good (h : E ≃ₜ E) : Prop := ∀ r : ℝ, ∃ g : E ≃ₜ E, CS g ∧ ∀ x, ‖x‖ ≤ r → g x = h x

theorem Good.mul [ProperSpace E] {f g : E ≃ₜ E} (hf : Good f) (hg : Good g) : Good (f * g) := by
  intro r
  obtain ⟨g', h1, h2⟩ := hg r
  obtain ⟨s, hs⟩ := img_bdd g r
  obtain ⟨f', h3, h4⟩ := hf s
  refine ⟨f' * g', h3.mul h1, fun x hx => ?_⟩
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, h2 x hx, h4 _ (hs x hx)]

theorem Good.inv [ProperSpace E] {f : E ≃ₜ E} (hf : Good f) : Good f⁻¹ := by
  intro r
  obtain ⟨s, hs⟩ := img_bdd f⁻¹ r
  obtain ⟨g, h1, h2⟩ := hf s
  refine ⟨g⁻¹, h1.inv, fun x hx => ?_⟩
  have := h2 _ (hs x hx)
  rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at this
  rw [Homeomorph.inv_apply, Homeomorph.inv_apply, Homeomorph.symm_apply_eq, this]

/-- slope `k` up to `r`, slope two until the diagonal is met, then the diagonal -/
noncomputable def shr (r k t : ℝ) : ℝ := min t (max (k * t) (2 * t - (2 - k) * r))

noncomputable def shr' (r k s : ℝ) : ℝ := max s (min (k⁻¹ * s) ((s + (2 - k) * r) / 2))

section
variable {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (hk1 : k ≤ 1)
include hr hk hk1

theorem shrA {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ r) : shr r k t = k * t := by
  rw [shr, max_eq_left (by nlinarith), min_eq_right (by nlinarith)]

theorem shrB {t : ℝ} (h : r ≤ t) (h' : t ≤ (2 - k) * r) : shr r k t = 2 * t - (2 - k) * r := by
  rw [shr, max_eq_right (by nlinarith), min_eq_right (by linarith)]

theorem shrC {t : ℝ} (h : (2 - k) * r ≤ t) : shr r k t = t := by
  rw [shr, min_eq_left (le_max_of_le_right (by linarith))]

theorem shrA' {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ r) : shr' r k (k * u) = u := by
  rw [shr', inv_mul_cancel_left₀ hk.ne', min_eq_left (by nlinarith), max_eq_right (by nlinarith)]

theorem shrB' {s : ℝ} (h : k * r ≤ s) (h' : s ≤ (2 - k) * r) : shr' r k s = (s + (2 - k) * r) / 2 := by
  have h1 : (s + (2 - k) * r) / 2 ≤ k⁻¹ * s := by
    rw [inv_mul_eq_div, div_le_div_iff₀ two_pos hk]
    nlinarith
  rw [shr', min_eq_right h1, max_eq_right (by linarith)]

theorem shrC' {s : ℝ} (h : (2 - k) * r ≤ s) : shr' r k s = s := by
  rw [shr', max_eq_left (min_le_of_right_le (by linarith))]

theorem shr_inv (t : ℝ) (h0 : 0 ≤ t) : shr' r k (shr r k t) = t := by
  rcases le_total t r with h | h
  · rw [shrA hr hk hk1 h0 h, shrA' hr hk hk1 h0 h]
  · rcases le_total t ((2 - k) * r) with h' | h'
    · rw [shrB hr hk hk1 h h', shrB' hr hk hk1 (by nlinarith) (by linarith)]
      ring
    · rw [shrC hr hk hk1 h', shrC' hr hk hk1 h']

theorem shr_inv' (s : ℝ) (h0 : 0 ≤ s) : shr r k (shr' r k s) = s := by
  rcases le_total s (k * r) with h | h
  · have h1 : s = k * (k⁻¹ * s) := by rw [mul_inv_cancel_left₀ hk.ne']
    have h2 : 0 ≤ k⁻¹ * s := mul_nonneg (inv_pos.2 hk).le h0
    have h3 : k⁻¹ * s ≤ r := by
      rw [inv_mul_eq_div, div_le_iff₀ hk]; linarith
    rw [h1, shrA' hr hk hk1 h2 h3, shrA hr hk hk1 h2 h3]
  · rcases le_total s ((2 - k) * r) with h' | h'
    · rw [shrB' hr hk hk1 h h', shrB hr hk hk1 (by nlinarith) (by linarith)]
      ring
    · rw [shrC' hr hk hk1 h', shrC hr hk hk1 h']

variable (E) in
theorem exShr : ∃ S : E ≃ₜ E, CS S ∧ ∀ x, ‖x‖ ≤ r → S x = k • x := by
  have hk' := inv_pos.2 hk
  obtain ⟨S, h⟩ := exRad E (φ := shr r k) (ψ := shr' r k) (k := k) (l := k⁻¹) hr (mul_pos hk hr)
    (by unfold shr; fun_prop) (by unfold shr'; fun_prop) (fun t => shrA hr hk hk1)
    (fun t h0 h => by
      have h2 : 0 ≤ k⁻¹ * t := mul_nonneg hk'.le h0
      have h3 : k⁻¹ * t ≤ r := by
        rw [inv_mul_eq_div, div_le_iff₀ hk]; linarith
      have := shrA' hr hk hk1 h2 h3
      rwa [mul_inv_cancel_left₀ hk.ne'] at this)
    (fun t h => le_min h (le_max_of_le_left (mul_nonneg hk.le h)))
    (fun t h => le_max_of_le_left h) (shr_inv hr hk hk1) (shr_inv' hr hk hk1)
  refine ⟨S, ⟨(2 - k) * r, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [h, rad_id x (shrC hr hk hk1 hx.le)]
  · rw [h, rad_lin x (shrA hr hk hk1 (norm_nonneg x) hx)]

end

/-- profile of a radial homeomorphism from the space to the ball of radius `s + 1`, the identity up to `s` -/
noncomputable def pr (s t : ℝ) : ℝ := min t s + max (t - s) 0 / (1 + max (t - s) 0)

noncomputable def pr' (s u : ℝ) : ℝ := min u s + max (u - s) 0 / (1 - max (u - s) 0)

theorem pr_le {s t : ℝ} (h : t ≤ s) : pr s t = t := by
  rw [pr, min_eq_left h, max_eq_right (by linarith)]; simp

theorem pr_ge {s t : ℝ} (h : s ≤ t) : pr s t = s + 1 - 1 / (1 + (t - s)) := by
  have : (1 + (t - s)) ≠ 0 := by linarith
  rw [pr, min_eq_right h, max_eq_left (by linarith)]
  field_simp
  ring

theorem pr'_le {s t : ℝ} (h : t ≤ s) : pr' s t = t := by
  rw [pr', min_eq_left h, max_eq_right (by linarith)]; simp

theorem pr'_ge {s t : ℝ} (h : s ≤ t) (h' : t < s + 1) : pr' s t = s - 1 + 1 / (1 - (t - s)) := by
  have : (1 - (t - s)) ≠ 0 := by linarith
  rw [pr', min_eq_right h, max_eq_left (by linarith)]
  field_simp
  ring

theorem pr_lt {s : ℝ} (t : ℝ) : pr s t < s + 1 := by
  rcases le_total t s with h | h
  · rw [pr_le h]; linarith
  · rw [pr_ge h]
    have : 0 < 1 / (1 + (t - s)) := one_div_pos.2 (by linarith)
    linarith

theorem pr_ge_s {s t : ℝ} (h : s ≤ t) : s ≤ pr s t := by
  rw [pr_ge h]
  have : 1 / (1 + (t - s)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

theorem pr_nonneg {s : ℝ} (hs : 0 < s) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ pr s t := by
  rcases le_total t s with h | h
  · rwa [pr_le h]
  · linarith [pr_ge_s h]

theorem pr_mono {s a b : ℝ} (h : a ≤ b) : pr s a ≤ pr s b := by
  rcases le_total a s with h1 | h1
  · rcases le_total b s with h2 | h2
    · rwa [pr_le h1, pr_le h2]
    · rw [pr_le h1]
      exact h1.trans (pr_ge_s h2)
  · rw [pr_ge h1, pr_ge (h1.trans h)]
    have : 1 / (1 + (b - s)) ≤ 1 / (1 + (a - s)) := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

theorem pr'_ge_s {s u : ℝ} (h : s ≤ u) (h' : u < s + 1) : s ≤ pr' s u := by
  rw [pr'_ge h h']
  have : 1 ≤ 1 / (1 - (u - s)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  linarith

theorem pr'_nonneg {s : ℝ} (hs : 0 < s) (u : ℝ) (hu : 0 ≤ u) (h' : u < s + 1) : 0 ≤ pr' s u := by
  rcases le_total u s with h | h
  · rwa [pr'_le h]
  · linarith [pr'_ge_s h h']

theorem pr'_pr {s : ℝ} (t : ℝ) : pr' s (pr s t) = t := by
  rcases le_total t s with h | h
  · rw [pr_le h, pr'_le h]
  · rw [pr'_ge (pr_ge_s h) (pr_lt t), pr_ge h]
    have : (1 + (t - s)) ≠ 0 := by linarith
    have e : 1 - (s + 1 - 1 / (1 + (t - s)) - s) = 1 / (1 + (t - s)) := by ring
    rw [e, one_div_one_div]
    ring

theorem pr_pr' {s : ℝ} (u : ℝ) (h' : u < s + 1) : pr s (pr' s u) = u := by
  rcases le_total u s with h | h
  · rw [pr'_le h, pr_le h]
  · rw [pr_ge (pr'_ge_s h h'), pr'_ge h h']
    have e : 1 + (s - 1 + 1 / (1 - (u - s)) - s) = 1 / (1 - (u - s)) := by ring
    rw [e, one_div_one_div]
    ring

theorem pr_cont (s : ℝ) : Continuous (pr s) := by
  unfold pr
  refine (by fun_prop : Continuous fun t : ℝ => min t s).add (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
  have := le_max_right (t - s) 0
  linarith

theorem pr'_cont {s u : ℝ} (hu : u < s + 1) : ContinuousAt (pr' s) u := by
  unfold pr'
  refine (by fun_prop : Continuous fun t : ℝ => min t s).continuousAt.add
    (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
  have : max (u - s) 0 < 1 := max_lt (by linarith) one_pos
  linarith

section shrink
variable {s : ℝ} (hs : 0 < s)
include hs

theorem pr0 : pr s 0 = 0 := pr_le hs.le
theorem pr'0 : pr' s 0 = 0 := pr'_le hs.le

theorem sig_rho (x : E) : rad (pr' s) (rad (pr s) x) = x :=
  rad_rad (pr0 hs) (pr'0 hs) x (pr_nonneg hs _ (norm_nonneg x)) (pr'_pr _)

theorem rho_sig (x : E) (hx : ‖x‖ < s + 1) : rad (pr s) (rad (pr' s) x) = x :=
  rad_rad (pr'0 hs) (pr0 hs) x (pr'_nonneg hs _ (norm_nonneg x) hx) (pr_pr' _ hx)

theorem norm_rho (x : E) : ‖rad (pr s) x‖ = pr s ‖x‖ := norm_rad (pr0 hs) x (pr_nonneg hs _ (norm_nonneg x))

theorem rho_est {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖rad (pr s) a - rad (pr s) b‖ ≤ 2 * ((s + 1) * (‖a - b‖ / ‖b‖)) + |pr s ‖a‖ - pr s ‖b‖| := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  set p := pr s ‖a‖ with hp
  set q := pr s ‖b‖ with hq
  have p0 : 0 ≤ p := pr_nonneg hs _ ha'.le
  have p1 : p ≤ s + 1 := (pr_lt _).le
  have e : rad (pr s) a - rad (pr s) b = (p / ‖b‖) • (a - b) + (p / ‖a‖ - p / ‖b‖) • a + ((p - q) / ‖b‖) • b := by
    rw [rad, rad, ← hp, ← hq]
    module
  have h1 : ‖(p / ‖b‖) • (a - b)‖ ≤ (s + 1) * (‖a - b‖ / ‖b‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg p0 hb'.le)]
    calc p / ‖b‖ * ‖a - b‖ = p * (‖a - b‖ / ‖b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p1 (by positivity)
  have h2 : ‖(p / ‖a‖ - p / ‖b‖) • a‖ ≤ (s + 1) * (‖a - b‖ / ‖b‖) := by
    have e2 : p / ‖a‖ - p / ‖b‖ = p * ((‖b‖ - ‖a‖) / ‖b‖) / ‖a‖ := by field_simp
    rw [norm_smul, Real.norm_eq_abs, e2, abs_div, abs_of_pos ha', div_mul_cancel₀ _ ha'.ne', abs_mul, abs_of_nonneg p0,
      abs_div, abs_of_pos hb']
    refine mul_le_mul p1 ?_ (by positivity) (by linarith)
    refine div_le_div_of_nonneg_right ?_ hb'.le
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le b a
  have h3 : ‖((p - q) / ‖b‖) • b‖ = |p - q| := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hb', div_mul_cancel₀ _ hb'.ne']
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [h3]
  have := (norm_add_le ((p / ‖b‖) • (a - b)) ((p / ‖a‖ - p / ‖b‖) • a)).trans (add_le_add h1 h2)
  linarith

theorem far {h : E → E} {C : ℝ} (hC : ∀ x, ‖h x - x‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ y : E, T ≤ ‖y‖ → ‖rad (pr s) (h y) - rad (pr s) y‖ < ε := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have lim : Tendsto (fun T : ℝ => 2 * ((s + 1) * (C / T)) + (1 / (1 + (T - C - s)) + 1 / (1 + (T - s)))) atTop
      (𝓝 (2 * ((s + 1) * 0) + (0 + 0))) := by
    refine ((tendsto_const_nhds.div_atTop tendsto_id).const_mul _ |>.const_mul _).add (Tendsto.add ?_ ?_)
    · refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
      exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
    · refine tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ ?_)
      exact tendsto_atTop_add_const_right _ _ tendsto_id
  simp only [mul_zero, add_zero] at lim
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hε))
  refine ⟨max T0 (C + s + 1), fun y hy => ?_⟩
  have h1 := hT0 ‖y‖ ((le_max_left _ _).trans hy)
  have h2 : C + s + 1 ≤ ‖y‖ := (le_max_right _ _).trans hy
  have h3 : ‖y‖ - C ≤ ‖h y‖ := by
    have := norm_sub_norm_le y (h y)
    rw [norm_sub_rev] at this
    linarith [hC y]
  have hy0 : 0 < ‖y‖ := by linarith
  have ha0 : 0 < ‖h y‖ := by linarith
  refine lt_of_le_of_lt (rho_est hs (norm_pos_iff.1 ha0) (norm_pos_iff.1 hy0)) (lt_of_le_of_lt (add_le_add ?_ ?_) h1)
  · have : ‖h y - y‖ / ‖y‖ ≤ C / ‖y‖ := div_le_div_of_nonneg_right (hC y) hy0.le
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ s + 1)
    linarith
  · rw [pr_ge (by linarith : s ≤ ‖h y‖), pr_ge (by linarith : s ≤ ‖y‖)]
    have p1 : 0 < 1 / (1 + (‖h y‖ - s)) := one_div_pos.2 (by linarith)
    have p2 : 0 < 1 / (1 + (‖y‖ - s)) := one_div_pos.2 (by linarith)
    have p3 : 1 / (1 + (‖h y‖ - s)) ≤ 1 / (1 + (‖y‖ - C - s)) := one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith

open Classical in
/-- `h` transported to the ball of radius `s + 1` and extended by the identity -/
noncomputable def tr (s : ℝ) (h : E → E) (x : E) : E :=
  if ‖x‖ < s + 1 then rad (pr s) (h (rad (pr' s) x)) else x

theorem tr_tr {h h' : E → E} (hh : ∀ x, h (h' x) = x) (x : E) : tr s h (tr s h' x) = x := by
  by_cases hx : ‖x‖ < s + 1
  · have e : tr s h' x = rad (pr s) (h' (rad (pr' s) x)) := if_pos hx
    have h1 : ‖tr s h' x‖ < s + 1 := by rw [e, norm_rho hs]; exact pr_lt _
    rw [tr, if_pos h1, e, sig_rho hs, hh, rho_sig hs x hx]
  · have e : tr s h' x = x := if_neg hx
    rw [e, tr, if_neg hx]

theorem tr_cont {h : E → E} (ch : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x - x‖ ≤ C) : Continuous (tr s h) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy ‖x‖ (s + 1) with hx | hx | hx
  · have e : tr s h =ᶠ[𝓝 x] fun x => rad (pr s) (h (rad (pr' s) x)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy using if_pos hy
    refine ContinuousAt.congr ?_ e.symm
    have c1 : ContinuousAt (rad (pr' s) : E → E) x :=
      rad_contAt (k := 1) hs (fun t _ ht => by rw [pr'_le ht, one_mul]) x fun _ => pr'_cont hx
    have c2 : Continuous (rad (pr s) : E → E) := continuous_iff_continuousAt.2 fun y =>
      rad_contAt (k := 1) hs (fun t _ ht => by rw [pr_le ht, one_mul]) y fun _ => (pr_cont s).continuousAt
    exact (c2.comp ch).continuousAt.comp c1
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨T, hT⟩ := far hs hC (half_pos hε)
    have hd : 0 < s + 1 - pr s T := sub_pos.2 (pr_lt T)
    refine ⟨min (ε / 2) (s + 1 - pr s T), lt_min (half_pos hε) hd, fun {z} hz => ?_⟩
    have ex : tr s h x = x := if_neg (by rw [hx]; exact lt_irrefl _)
    have hz1 : ‖z - x‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_left _ _)
    have hz2 : ‖z - x‖ < s + 1 - pr s T := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_right _ _)
    rw [ex, dist_eq_norm]
    by_cases hzs : ‖z‖ < s + 1
    · have e : tr s h z = rad (pr s) (h (rad (pr' s) z)) := if_pos hzs
      have h1 : pr s T < ‖z‖ := by
        have := norm_sub_norm_le x z
        rw [norm_sub_rev, hx] at this
        linarith
      have h2 : T ≤ ‖rad (pr' s) z‖ := by
        rw [norm_rad (pr'0 hs) z (pr'_nonneg hs _ (norm_nonneg z) hzs)]
        by_contra hc
        have := pr_mono (s := s) (not_le.1 hc).le
        rw [pr_pr' _ hzs] at this
        linarith
      have h3 := hT _ h2
      rw [rho_sig hs z hzs, ← e] at h3
      calc ‖tr s h z - x‖ = ‖(tr s h z - z) + (z - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < ε := by linarith
    · have e : tr s h z = z := if_neg hzs
      rw [e]; linarith
  · have e : tr s h =ᶠ[𝓝 x] fun x => x := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using if_neg (not_lt.2 (le_of_lt hy))
    exact continuousAt_id.congr e.symm

end shrink

theorem good_bdd {h : E ≃ₜ E} {C : ℝ} (hC : ∀ x, ‖h x - x‖ ≤ C) : Good h := by
  intro r
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hs : 0 < max r 0 + C + 1 := by have := le_max_right r 0; linarith
  have hC' : ∀ x, ‖h.symm x - x‖ ≤ C := fun x => by
    have := hC (h.symm x)
    rwa [h.apply_symm_apply, norm_sub_rev] at this
  refine ⟨{ toFun := tr (max r 0 + C + 1) h
            invFun := tr (max r 0 + C + 1) h.symm
            left_inv := tr_tr hs h.symm_apply_apply
            right_inv := tr_tr hs h.apply_symm_apply
            continuous_toFun := tr_cont hs h.continuous hC
            continuous_invFun := tr_cont hs h.symm.continuous hC' }, ⟨max r 0 + C + 1 + 1, fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact if_neg (not_lt.2 (le_of_lt hx))
  · have h1 : ‖x‖ ≤ max r 0 := hx.trans (le_max_left _ _)
    have h2 : ‖h x‖ ≤ max r 0 + C + 1 := by
      have := norm_sub_norm_le (h x) x
      linarith [hC x]
    change tr (max r 0 + C + 1) h x = h x
    rw [tr, if_pos (by linarith), rad_id x (pr'_le (by linarith)), rad_id _ (pr_le h2)]

/-- the commutator trick -/
theorem good_open [ProperSpace E] {h : E ≃ₜ E} {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (hid : ∀ x ∈ U, h x = x) :
    Good h := by
  intro r0
  obtain ⟨u, hu⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU u hu
  set r := max r0 1 with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hk : 0 < min 1 (ε / (2 * r)) := lt_min one_pos (by positivity)
  obtain ⟨S, hS, hS'⟩ := exShr E hr0 hk (min_le_left _ _)
  obtain ⟨T, hT, hT'⟩ := good_bdd (h := Homeomorph.addRight u) (C := ‖u‖) (fun x => by simp) r
  have hd : ∀ x, ‖x‖ ≤ r → (T * S) x ∈ U := by
    intro x hx
    have h1 : ‖min 1 (ε / (2 * r)) • x‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      calc _ ≤ ε / (2 * r) * r := mul_le_mul (min_le_right _ _) hx (norm_nonneg x) (by positivity)
        _ = _ := by field_simp
    have h2 : ‖min 1 (ε / (2 * r)) • x‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      exact (mul_le_of_le_one_left (norm_nonneg x) (min_le_left _ _)).trans hx
    rw [Homeomorph.mul_apply, hS' x hx, hT' _ h2]
    refine hεU ?_
    rw [mem_ball, dist_eq_norm]
    change ‖min 1 (ε / (2 * r)) • x + u - u‖ < ε
    rw [add_sub_cancel_right]
    linarith
  have hD : CS (T * S) := hT.mul hS
  refine ⟨h * (T * S)⁻¹ * h⁻¹ * (T * S), (hD.inv.conj h).mul hD, fun x hx => ?_⟩
  have h1 := hid _ (hd x (hx.trans (le_max_left _ _)))
  have h2 : h.symm ((T * S) x) = (T * S) x := by rw [Homeomorph.symm_apply_eq, h1]
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.inv_apply, h2,
    Homeomorph.symm_apply_apply]

theorem ambient [ProperSpace E] {h : E ≃ₜ E} (hh : Good h) {R : ℝ} (hR : h '' closedBall 0 1 ⊆ ball 0 R) :
    ∃ Φ : E ≃ₜ E, (∀ x ∈ closedBall 0 1, Φ x = h x) ∧
      Φ '' (closedBall 0 2 \ ball 0 1) = closedBall 0 R \ h '' ball 0 1 := by
  obtain ⟨g, ⟨s, hs⟩, hg⟩ := hh 1
  obtain ⟨r, hrR, hr⟩ := exists_lt_subset_ball (h.isClosedMap _ isClosed_closedBall) hR
  have hr' : ∀ x, ‖x‖ ≤ 1 → ‖h x‖ < r := fun x hx =>
    mem_ball_zero_iff.1 (hr ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩)
  have hr0 : 0 < r := (norm_nonneg _).trans_lt (hr' 0 (by simp))
  set D := max (max s R) 2 + 1 with hD
  have hDs : s < D := by have := (le_max_left s R).trans (le_max_left _ 2); linarith
  have hDR : R < D := by have := (le_max_right s R).trans (le_max_left _ 2); linarith
  have hD2 : 2 < D := by have := le_max_right (max s R) 2; linarith
  obtain ⟨ρ, hρ, hρ'⟩ := exKink E (r := 1) (k := D - 1) one_pos (by linarith)
  have hk : 0 < (R - r) / (D - r) := div_pos (by linarith) (by linarith)
  obtain ⟨ψ, hψ, hψ'⟩ := exKink E (r := r) (k := (R - r) / (D - r)) hr0 hk
  have gD : ∀ x, ‖g x‖ ≤ D ↔ ‖x‖ ≤ D := by
    intro x
    constructor
    · intro h1
      by_contra h2
      rw [hs x (by linarith)] at h1
      exact h2 h1
    · intro h1
      by_contra h2
      have h3 := hs (g x) (by linarith)
      have h4 := g.injective h3
      rw [h4] at h2
      exact h2 h1
  have ρ2 : ∀ x, ‖ρ x‖ ≤ D ↔ ‖x‖ ≤ 2 := by
    intro x
    rw [hρ']
    rcases le_total ‖x‖ 1 with h1 | h1
    · rw [kink_le h1]
      constructor <;> intro <;> linarith
    · rw [kink_ge h1]
      constructor
      · intro h2
        by_contra h3
        nlinarith [not_le.1 h3]
      · intro h2
        nlinarith
  have ψR : ∀ x, ‖ψ x‖ ≤ R ↔ ‖x‖ ≤ D := by
    intro x
    rw [hψ']
    rcases le_total ‖x‖ r with h1 | h1
    · rw [kink_le h1]
      constructor <;> intro <;> linarith
    · rw [kink_ge h1]
      have hDr : 0 < D - r := by linarith
      have hRr : 0 < R - r := by linarith
      have e : r + (R - r) / (D - r) * (‖x‖ - r) ≤ R ↔ (R - r) * (‖x‖ - r) ≤ (R - r) * (D - r) := by
        rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ hDr]
      rw [e, mul_le_mul_iff_right₀ hRr]
      constructor <;> intro <;> linarith
  have hΦ : ∀ x, ‖x‖ ≤ 1 → ψ (g (ρ x)) = h x := by
    intro x hx
    rw [hρ x hx, hg x hx, hψ _ (hr' x hx).le]
  refine ⟨ψ * g * ρ, fun x hx => hΦ x (mem_closedBall_zero_iff.1 hx), ?_⟩
  have key : ∀ x, (ψ * g * ρ) x ∈ closedBall 0 R \ h '' ball 0 1 ↔ x ∈ closedBall (0 : E) 2 \ ball 0 1 := by
    intro x
    have e : (ψ * g * ρ) x = ψ (g (ρ x)) := rfl
    rw [Set.mem_sdiff, Set.mem_sdiff, mem_closedBall_zero_iff, mem_closedBall_zero_iff, e, ψR, gD, ρ2]
    refine and_congr_right fun _ => not_congr ⟨?_, fun hx => ⟨x, hx, (hΦ x (mem_ball_zero_iff.1 hx).le).symm⟩⟩
    rintro ⟨z, hz, hzx⟩
    have hz1 := (mem_ball_zero_iff.1 hz).le
    rw [← hΦ z hz1] at hzx
    rwa [← ρ.injective (g.injective (ψ.injective hzx))]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · intro hy
    obtain ⟨x, rfl⟩ := (ψ * g * ρ).surjective y
    exact ⟨x, (key x).1 hy, rfl⟩

variable (E) in
/-- the round annulus is a product -/
noncomputable def shell : (closedBall (0 : E) 2 \ ball 0 1 : Set E) ≃ₜ sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1 where
  toFun x := (⟨‖x.1‖⁻¹ • x.1, by
      have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]⟩,
    ⟨‖x.1‖ - 1, by
      have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
      have h' : ‖x.1‖ ≤ 2 := by simpa using x.2.1
      constructor <;> linarith⟩)
  invFun p := ⟨(1 + p.2.1) • p.1.1, by
    have h1 : ‖(1 + p.2.1) • p.1.1‖ = 1 + p.2.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [p.2.2.1])]
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, h1]
    constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
  left_inv x := by
    have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
    refine Subtype.ext ?_
    change (1 + (‖x.1‖ - 1)) • ‖x.1‖⁻¹ • x.1 = x.1
    rw [add_sub_cancel, smul_inv_smul₀ (by linarith)]
  right_inv p := by
    have h1 : ‖(1 + p.2.1) • p.1.1‖ = 1 + p.2.1 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [p.2.2.1])]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ‖(1 + p.2.1) • p.1.1‖⁻¹ • (1 + p.2.1) • p.1.1 = p.1.1
      rw [h1, inv_smul_smul₀ (by linarith [p.2.2.1])]
    · change ‖(1 + p.2.1) • p.1.1‖ - 1 = p.2.1
      rw [h1, add_sub_cancel_left]
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (by fun_prop) _)
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun x => ?_) continuous_subtype_val
    have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
    linarith
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

end radial

section main
variable {n : ℕ}

abbrev Eu (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

theorem annulus_of_good {h : Eu n ≃ₜ Eu n} (hh : Good h) : AnnulusTheorem h := by
  intro R hR
  obtain ⟨Φ, h1, h2⟩ := ambient hh hR
  exact ⟨⟨Φ, h1, h2⟩, ⟨((Homeomorph.setCongr h2).symm.trans (Φ.image _).symm).trans (shell (Eu n))⟩⟩

theorem good_stable {h : Eu n ≃ₜ Eu n} (hh : h ∈ Stable n) : Good h := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨U, h1, h2, h3⟩ := hx
    exact good_open h1 h2 h3
  | one => exact fun _ => ⟨1, ⟨0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

theorem stable_of_good {h : Eu n ≃ₜ Eu n} (hh : Good h) : h ∈ Stable n := by
  obtain ⟨g, ⟨s, hs⟩, hg⟩ := hh 1
  have e : h = (h * g⁻¹) * g := by group
  rw [e]
  refine mul_mem (Subgroup.subset_closure ⟨g '' ball 0 1, g.isOpenMap _ isOpen_ball, ⟨g 0, 0, by simp, rfl⟩, ?_⟩) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.symm_apply_apply, hg x (mem_ball_zero_iff.1 hx).le]
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : g = 1 := Homeomorph.ext fun x => Subsingleton.elim _ _
      rw [this]
      exact one_mem _
    · refine Subgroup.subset_closure ⟨{x | s < ‖x‖}, isOpen_lt continuous_const continuous_norm, ?_, hs⟩
      haveI : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
      haveI : Nontrivial (Eu n) := inferInstance
      obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ (Eu n) s
      exact ⟨x, hx⟩

theorem periodic {h : Eu n ≃ₜ Eu n}
    (hh : ∀ (m : Fin n → ℤ) (x : Eu n), h (x + WithLp.toLp 2 fun i => (m i : ℝ)) = h x + WithLp.toLp 2 fun i => (m i : ℝ)) :
    ∃ C : ℝ, ∀ x, ‖h x - x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Eu n) (Real.sqrt n)).image
    (h.continuous.sub continuous_id)).isBounded.exists_norm_le
  refine ⟨C, fun x => ?_⟩
  let m : Fin n → ℤ := fun i => ⌊x i⌋
  let y : Eu n := WithLp.toLp 2 fun i => Int.fract (x i)
  have hx : x = y + WithLp.toLp 2 fun i => (m i : ℝ) := by
    ext i
    change x i = Int.fract (x i) + (⌊x i⌋ : ℝ)
    rw [Int.fract_add_floor]
  have hy : y ∈ closedBall (0 : Eu n) (Real.sqrt n) := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          change ‖Int.fract (x i)‖ ^ 2 ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
          exact pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le
      _ = n := by simp
  have h1 : h x - x = h y - y := by
    rw [hx, hh, add_sub_add_right_eq_sub]
  rw [h1]
  exact hC _ ⟨y, hy, rfl⟩

theorem reduce (hK : ∀ h : Eu n ≃ₜ Eu n, ∃ A : Eu n ≃ₗᵢ[ℝ] Eu n, h * A.toHomeomorph ∈ Stable n) (h : Eu n ≃ₜ Eu n) :
    AnnulusTheorem h := by
  obtain ⟨A, hA⟩ := hK h
  intro R hR
  have e1 : (h * A.toHomeomorph) '' closedBall 0 1 = h '' closedBall 0 1 := by
    change (h ∘ A) '' closedBall 0 1 = _
    rw [Set.image_comp, A.image_closedBall, map_zero]
  have e2 : (h * A.toHomeomorph) '' ball 0 1 = h '' ball 0 1 := by
    change (h ∘ A) '' ball 0 1 = _
    rw [Set.image_comp, A.image_ball, map_zero]
  have e3 : region (h * A.toHomeomorph) R = region h R := by rw [region, region, e2]
  obtain ⟨⟨Φ, h1, h2⟩, h3⟩ := annulus_of_good (good_stable hA) R (by rw [e1]; exact hR)
  rw [e3] at h2 h3
  refine ⟨⟨Φ * A.symm.toHomeomorph, fun x hx => ?_, ?_⟩, h3⟩
  · change Φ (A.symm x) = h x
    rw [h1 _ (by rw [mem_closedBall_zero_iff, A.symm.norm_map]; exact mem_closedBall_zero_iff.1 hx)]
    change h (A (A.symm x)) = h x
    rw [A.apply_symm_apply]
  · rw [← h2]
    change (Φ ∘ A.symm) '' _ = _
    rw [Set.image_comp, Set.image_sdiff A.symm.injective, A.symm.image_closedBall, A.symm.image_ball, map_zero]

end main

end OMA.P273272

open OMA.P273272 in
theorem OMA.solution : type_of% @OMA.S_mo_273272.main := by
  intro n
  refine ⟨fun h hh => annulus_of_good (good_stable hh), ?_, ?_, reduce⟩
  · rintro h ⟨C, hC⟩
    exact stable_of_good (good_bdd fun x => by rw [← dist_eq_norm]; exact hC x)
  · intro h hh
    obtain ⟨C, hC⟩ := periodic hh
    exact stable_of_good (good_bdd hC)
