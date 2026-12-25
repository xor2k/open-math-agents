import OMAStatements.S_mo_377760

open OMA.S_mo_377760

open Filter Topology Polynomial

theorem zero_at_inf (f g : ℂ → ℂ) (hg : Continuous g) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → f z = z⁻¹ ^ m * g z⁻¹) : Tendsto f (cocompact ℂ) (𝓝 0) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h1 := (hi.pow m).mul ((hg.tendsto 0).comp hi)
  rw [zero_pow hm, zero_mul] at h1
  refine h1.congr' ?_
  have : ∀ᶠ z in cocompact ℂ, z ≠ 0 := by
    have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    exact this
  filter_upwards [this] with z hz
  exact (h z hz).symm

theorem poly_of_section : ∀ (d : ℕ) (f g : ℂ → ℂ), IsSection d f g →
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z, f z = p.eval z := by
  intro d
  induction d with
  | zero =>
    intro f g ⟨hf, hg, h⟩
    refine ⟨C (g 0), by simp, fun z => ?_⟩
    have ht : Tendsto f (cocompact ℂ) (𝓝 (g 0)) := by
      have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      refine ((hg.continuous.tendsto 0).comp hi).congr' ?_
      have : ∀ᶠ z in cocompact ℂ, z ≠ 0 :=
        (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
      filter_upwards [this] with z hz
      simp [h z hz]
    rw [eval_C]
    exact hf.apply_eq_of_tendsto_cocompact z ht
  | succ d ih =>
    intro f g ⟨hf, hg, h⟩
    let F := dslope f 0
    have hF : Differentiable ℂ F := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2
        hf.differentiableOn
    have hfF : ∀ z, f z = f 0 + z * F z := by
      intro z
      have := sub_smul_dslope f 0 z
      rw [sub_zero, smul_eq_mul] at this
      simp only [F]
      rw [this]
      ring
    have hS : IsSection d F (fun w => g w - f 0 * w ^ (d + 1)) := by
      refine ⟨hF, hg.sub ((differentiable_pow (d + 1)).const_mul (f 0)), fun z hz => ?_⟩
      have h1 := h z hz
      rw [zpow_natCast] at h1 ⊢
      apply mul_left_cancel₀ hz
      have h2 : z * F z = f z - f 0 := by rw [hfF z]; ring
      rw [h2, h1]
      have h3 : z ^ (d + 1) * z⁻¹ ^ (d + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
      linear_combination (f 0) * h3
    obtain ⟨p, hp, hpF⟩ := ih F _ hS
    refine ⟨C (f 0) + X * p, ?_, fun z => ?_⟩
    · refine natDegree_add_le_of_degree_le (by simp) ?_
      refine (natDegree_mul_le).trans ?_
      have := natDegree_X_le (R := ℂ)
      omega
    · rw [hfF z, hpF z]
      simp

theorem reflect_eval (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) (w : ℂ) (hw : w ≠ 0) :
    (p.reflect d).eval w = w ^ d * p.eval w⁻¹ := by
  letI : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ d p hp
  rw [invOf_eq_inv, inv_inv] at this
  change (p.reflect d).eval w * w⁻¹ ^ d = p.eval w⁻¹ at this
  rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_377760.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk f g ⟨hf, hg, h⟩
    obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m ≠ 0 ∧ k = -(m : ℤ) := ⟨(-k).toNat, by omega, by omega⟩
    have h' : ∀ z : ℂ, z ≠ 0 → f z = z⁻¹ ^ m * g z⁻¹ := by
      intro z hz
      rw [h z hz, zpow_neg, zpow_natCast, inv_pow]
    have ht := zero_at_inf f g hg.continuous m hm h'
    have f0 : f = 0 := funext fun z => hf.apply_eq_of_tendsto_cocompact z ht
    refine ⟨f0, ?_⟩
    have g0 : Set.EqOn g 0 {(0 : ℂ)}ᶜ := by
      intro w hw
      have hw' : w ≠ 0 := hw
      have := h' w⁻¹ (inv_ne_zero hw')
      rw [inv_inv, f0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero m hw')
    exact Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hg.continuous continuous_const g0
  · intro d f g
    constructor
    · intro hs
      obtain ⟨p, hp, hpf⟩ := poly_of_section d f g hs
      refine ⟨p, hp, hpf, ?_⟩
      have hE : Set.EqOn g (fun z => (p.reflect d).eval z) {(0 : ℂ)}ᶜ := by
        intro w hw
        have hw' : w ≠ 0 := hw
        show g w = (p.reflect d).eval w
        have h1 := hs.2.2 w⁻¹ (inv_ne_zero hw')
        rw [inv_inv, zpow_natCast, hpf, inv_pow] at h1
        rw [reflect_eval p d hp w hw', h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hw'),
          one_mul]
      have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hs.2.1.continuous
        (p.reflect d).continuous hE
      exact fun z => congrFun this z
    · rintro ⟨p, hp, hf, hg⟩
      have ef : f = fun z => p.eval z := funext hf
      have eg : g = fun z => (p.reflect d).eval z := funext hg
      subst ef eg
      refine ⟨p.differentiable, (p.reflect d).differentiable, fun z hz => ?_⟩
      show p.eval z = z ^ (d : ℤ) * (p.reflect d).eval z⁻¹
      rw [zpow_natCast, reflect_eval p d hp _ (inv_ne_zero hz), inv_inv, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, one_mul]
  · intro d
    refine ⟨d + 1, ?_⟩
    set c : ℝ := d + 1 with hc
    have h1 : ∀ t : ℝ, 0 < 1 + t →
        HasDerivAt (weight d c) (d / (1 + t) - c / (1 + t) ^ 2) t := by
      intro t ht
      have hl : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have a := (hl.log ht.ne').const_mul (d : ℝ)
      have b := (hasDerivAt_const t c).div hl ht.ne'
      refine (a.add b).congr_deriv ?_
      field_simp
      ring
    have h2 : ∀ t : ℝ, 0 < 1 + t →
        HasDerivAt (deriv (weight d c)) (-d / (1 + t) ^ 2 + 2 * c / (1 + t) ^ 3) t := by
      intro t ht
      have hl : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have a := (hasDerivAt_const t (d : ℝ)).div hl ht.ne'
      have b := (hasDerivAt_const t c).div (hl.pow 2) (pow_ne_zero 2 ht.ne')
      have ev : deriv (weight d c) =ᶠ[𝓝 t] fun s => d / (1 + s) - c / (1 + s) ^ 2 := by
        have : ∀ᶠ s in 𝓝 t, -1 < s := Ioi_mem_nhds (by linarith)
        filter_upwards [this] with s hs
        exact (h1 s (by linarith)).deriv
      refine HasDerivAt.congr_of_eventuallyEq ((a.sub b).congr_deriv ?_) ev
      simp only [Pi.pow_apply]
      field_simp
      ring
    have v0 : (0 : ℝ) < 1 + 0 := by norm_num
    have v1 : (0 : ℝ) < 1 + 2 := by norm_num
    unfold radialLaplacian
    rw [(h1 0 v0).deriv, (h2 0 v0).deriv, (h1 2 v1).deriv, (h2 2 v1).deriv, hc]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    constructor
    · ring_nf
      linarith
    · ring_nf
      linarith
