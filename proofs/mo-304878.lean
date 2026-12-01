import OMAStatements.S_mo_304878

namespace MO304878

open MeasureTheory Set Filter OMA.S_mo_304878
open scoped Topology

variable {n : ℕ}

private noncomputable def coordDeriv (u : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

private noncomputable def kinetic (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, coordDeriv u x i ^ 2

private noncomputable def density (V u : Space n → ℝ) (x : Space n) : ℝ :=
  kinetic u x + V x * u x ^ 2

private noncomputable def mass (R : ℝ) (u : Space n → ℝ) : ℝ :=
  ∫ x in cube n R, u x ^ 2

private noncomputable def form (R : ℝ) (V u : Space n → ℝ) : ℝ :=
  ∫ x in cube n R, density V u x

private def rayleigh (R : ℝ) (V : Space n → ℝ) (B : (Space n → ℝ) → Prop) : Set ℝ :=
  {e | ∃ u, ContDiff ℝ 1 u ∧ B u ∧ 0 < mass R u ∧ e = form R V u / mass R u}

private theorem continuous_partial {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (fun x => coordDeriv u x i) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_kinetic {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (kinetic u) :=
  continuous_finsetSum _ (fun i _ => (continuous_partial hu i).pow 2)

private theorem continuous_density {V u : Space n → ℝ} (hV : Continuous V)
    (hu : ContDiff ℝ 1 u) : Continuous (density V u) :=
  (continuous_kinetic hu).add (hV.mul (hu.continuous.pow 2))

private theorem cube_integrable {R : ℝ} {f : Space n → ℝ} (hf : Continuous f) :
    IntegrableOn f (cube n R) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

private theorem cube_integral_mono {R : ℝ} {f g : Space n → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ cube n R, f x ≤ g x) :
    (∫ x in cube n R, f x) ≤ ∫ x in cube n R, g x :=
  setIntegral_mono_on (cube_integrable hf) (cube_integrable hg) measurableSet_Icc h

private theorem kinetic_nonneg (u : Space n → ℝ) (x : Space n) : 0 ≤ kinetic u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mass_nonneg (R : ℝ) (u : Space n → ℝ) : 0 ≤ mass R u :=
  integral_nonneg fun _ => sq_nonneg _

private theorem form_lower {R a : ℝ} {V u : Space n → ℝ} (hV : Continuous V)
    (hu : ContDiff ℝ 1 u) (ha : ∀ x ∈ cube n R, a ≤ V x) : a * mass R u ≤ form R V u := by
  unfold mass form
  rw [← integral_const_mul]
  refine cube_integral_mono ((hu.continuous.pow 2).const_mul a) (continuous_density hV hu) ?_
  intro x hx
  exact (mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _)).trans
    (le_add_of_nonneg_left (kinetic_nonneg u x))

private theorem has_potential_lower (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) :
    ∃ a : ℝ, ∀ x ∈ cube n R, a ≤ V x := by
  have hK : IsCompact (cube n R) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  exact ⟨-C, fun x hx => neg_le.mp ((neg_le_abs (V x)).trans (hC x hx))⟩

private theorem le_rayleigh {R a : ℝ} {V : Space n → ℝ} {B : (Space n → ℝ) → Prop}
    (hV : Continuous V) (ha : ∀ x ∈ cube n R, a ≤ V x) :
    ∀ e ∈ rayleigh R V B, a ≤ e := by
  rintro e ⟨u, hu, _, hm, rfl⟩
  exact (le_div_iff₀ hm).2 (form_lower hV hu ha)

private theorem bdd_rayleigh (R : ℝ) {V : Space n → ℝ} (hV : Continuous V)
    (B : (Space n → ℝ) → Prop) : BddBelow (rayleigh R V B) := by
  obtain ⟨a, ha⟩ := has_potential_lower R hV
  exact ⟨a, le_rayleigh hV ha⟩

private theorem energy_le_trial {R : ℝ} {V u : Space n → ℝ} {B : (Space n → ℝ) → Prop}
    (hV : Continuous V) (hu : ContDiff ℝ 1 u) (hb : B u) (hm : 0 < mass R u) :
    energy R V B ≤ form R V u / mass R u :=
  csInf_le (bdd_rayleigh R hV B) ⟨u, hu, hb, hm, rfl⟩

private theorem energy_mul_mass_le_form {R : ℝ} {V u : Space n → ℝ}
    {B : (Space n → ℝ) → Prop} (hV : Continuous V) (hu : ContDiff ℝ 1 u) (hb : B u) :
    energy R V B * mass R u ≤ form R V u := by
  rcases (mass_nonneg R u).lt_or_eq with hm | hm
  · exact (le_div_iff₀ hm).1 (energy_le_trial hV hu hb hm)
  · obtain ⟨a, ha⟩ := has_potential_lower R hV
    simpa [← hm] using form_lower hV hu ha

private theorem periodic_of_dirichlet {R : ℝ} (hR : 0 < R) {u : Space n → ℝ}
    (hu : dirichlet R u) : periodic R u := by
  intro x hx i hi
  have hx' : Function.update x i R ∈ cube n R := by
    change (∀ j, -R ≤ Function.update x i R j) ∧ (∀ j, Function.update x i R j ≤ R)
    constructor <;> intro j <;> by_cases hj : j = i
    · subst j
      simpa using (show -R ≤ R by linarith)
    · simpa [Function.update_of_ne hj] using hx.1 j
    · subst j
      simp
    · simpa [Function.update_of_ne hj] using hx.2 j
  rw [hu x hx ⟨i, Or.inl hi⟩, hu _ hx' ⟨i, Or.inr (by simp)⟩]

private noncomputable def frequency (R : ℝ) : ℝ := Real.pi / (2 * R)

private noncomputable def cosineTrial (R : ℝ) (x : Space n) : ℝ :=
  ∏ i, Real.cos (frequency R * x i)

private theorem cosineTrial_smooth (R : ℝ) : ContDiff ℝ 1 (cosineTrial R : Space n → ℝ) := by
  apply contDiff_prod
  intro i _
  exact (contDiff_const.mul (contDiff_apply ℝ ℝ i)).cos

private theorem frequency_mul_radius {R : ℝ} (hR : 0 < R) : frequency R * R = Real.pi / 2 := by
  unfold frequency
  field_simp

private theorem cosineTrial_dirichlet {R : ℝ} (hR : 0 < R) :
    dirichlet R (cosineTrial R : Space n → ℝ) := by
  rintro x _ ⟨i, hi⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with hi | hi
  · simp [hi, mul_neg, frequency_mul_radius hR, Real.cos_pi_div_two]
  · simp [hi, frequency_mul_radius hR, Real.cos_pi_div_two]

private theorem cosineTrial_sq_le_one (R : ℝ) (x : Space n) : cosineTrial R x ^ 2 ≤ 1 := by
  rw [cosineTrial, ← Finset.prod_pow]
  exact Finset.prod_le_one (fun _ _ => sq_nonneg _) (fun i _ => Real.cos_sq_le_one _)

-- The product integral on a box factors as in mo-272572.
private theorem cube_integral_prod (R : ℝ) (f : Fin n → ℝ → ℝ) :
    (∫ x in cube n R, ∏ i, f i (x i)) = ∏ i, ∫ t in Icc (-R) R, f i t := by
  rw [cube, ← pi_univ_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod _

private theorem integral_trig_sq {R : ℝ} (hR : 0 < R) :
    (∫ t in Icc (-R) R, Real.cos (frequency R * t) ^ 2) = R ∧
      (∫ t in Icc (-R) R, Real.sin (frequency R * t) ^ 2) = R := by
  have hle : -R ≤ R := by linarith
  have hk : frequency R ≠ 0 := by unfold frequency; positivity
  have he := frequency_mul_radius hR
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_mul_left (f := fun t => Real.cos t ^ 2) hk,
    intervalIntegral.integral_comp_mul_left (f := fun t => Real.sin t ^ 2) hk,
    mul_neg, he, integral_cos_sq, integral_sin_sq]
  simp [Real.cos_pi_div_two]
  rw [← he, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

private theorem cosineTrial_mass {R : ℝ} (hR : 0 < R) :
    mass R (cosineTrial R : Space n → ℝ) = R ^ n := by
  unfold mass cosineTrial
  simp_rw [← Finset.prod_pow]
  rw [cube_integral_prod R (fun _ => fun t => Real.cos (frequency R * t) ^ 2)]
  simp [(integral_trig_sq hR).1]

private theorem cosineTrial_partial (R : ℝ) (x : Space n) (i : Fin n) :
    coordDeriv (cosineTrial R) x i =
      (∏ j ∈ Finset.univ.erase i, Real.cos (frequency R * x j)) *
        (-Real.sin (frequency R * x i) * frequency R) := by
  have h := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
    (fun j _ => ((hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul (frequency R)).cos)
  unfold coordDeriv cosineTrial
  rw [h.fderiv, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem cosineTrial_partial_integral {R : ℝ} (hR : 0 < R) (i : Fin n) :
    (∫ x in cube n R, coordDeriv (cosineTrial R) x i ^ 2) = (frequency R) ^ 2 * R ^ n := by
  let f (j : Fin n) (t : ℝ) :=
    if j = i then Real.sin (frequency R * t) ^ 2 else Real.cos (frequency R * t) ^ 2
  have hprod (x : Space n) : (∏ j, f j (x j)) =
      Real.sin (frequency R * x i) ^ 2 *
        ∏ j ∈ Finset.univ.erase i, Real.cos (frequency R * x j) ^ 2 := by
    rw [← Finset.mul_prod_erase _ (fun j => f j (x j)) (Finset.mem_univ i)]
    congr 1
    · simp [f]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [f, Finset.ne_of_mem_erase hj]
  have hf (j : Fin n) : (∫ t in Icc (-R) R, f j t) = R := by
    by_cases hj : j = i
    · simpa [f, hj] using (integral_trig_sq hR).2
    · simpa [f, hj] using (integral_trig_sq hR).1
  calc
    (∫ x in cube n R, coordDeriv (cosineTrial R) x i ^ 2) =
        ∫ x in cube n R, (frequency R) ^ 2 * ∏ j, f j (x j) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      dsimp only
      rw [cosineTrial_partial, hprod, Finset.prod_pow]
      ring
    _ = (frequency R) ^ 2 * R ^ n := by
      rw [integral_const_mul, cube_integral_prod R f]
      simp [hf]

private theorem cosineTrial_kinetic {R : ℝ} (hR : 0 < R) :
    (∫ x in cube n R, kinetic (cosineTrial R) x) =
      (n : ℝ) * (frequency R) ^ 2 * mass R (cosineTrial R : Space n → ℝ) := by
  unfold kinetic
  rw [integral_finsetSum (f := fun i (x : Space n) => coordDeriv (cosineTrial R) x i ^ 2)
    Finset.univ (fun i _ => cube_integrable ((continuous_partial (cosineTrial_smooth R) i).pow 2)),
    cosineTrial_mass hR]
  simp [cosineTrial_partial_integral hR, mul_assoc]

private theorem cosineTrial_mass_pos {R : ℝ} (hR : 0 < R) :
    0 < mass R (cosineTrial R : Space n → ℝ) := by
  rw [cosineTrial_mass hR]
  exact pow_pos hR _

private theorem constant_mass_pos {R : ℝ} (hR : 0 < R) :
    0 < mass R (fun _ : Space n => (1 : ℝ)) := by
  refine (cosineTrial_mass_pos (n := n) hR).trans_le ?_
  unfold mass
  simp only [one_pow]
  exact cube_integral_mono (f := fun x => cosineTrial R x ^ 2) ((cosineTrial_smooth (n := n) R).continuous.pow 2) continuous_const
      (fun x _ => cosineTrial_sq_le_one R x)

private theorem ordering {R : ℝ} (hR : 0 < R) {V : Space n → ℝ} (hV : Continuous V) :
    energy R V (fun _ => True) ≤ energy R V (periodic R) ∧
      energy R V (periodic R) ≤ energy R V (dirichlet R) := by
  have hD : (rayleigh R V (dirichlet R)).Nonempty :=
    ⟨_, cosineTrial R, cosineTrial_smooth R, cosineTrial_dirichlet hR,
      cosineTrial_mass_pos hR, rfl⟩
  have hDP : rayleigh R V (dirichlet R) ⊆ rayleigh R V (periodic R) := by
    rintro e ⟨u, hu, hb, hm, he⟩
    exact ⟨u, hu, periodic_of_dirichlet hR hb, hm, he⟩
  constructor
  · exact csInf_le_csInf (bdd_rayleigh R hV _) (hD.mono hDP) (by
      rintro e ⟨u, hu, _, hm, he⟩
      exact ⟨u, hu, trivial, hm, he⟩)
  · exact csInf_le_csInf (bdd_rayleigh R hV _) hD hDP

private theorem form_eq {R : ℝ} {V u : Space n → ℝ} (hV : Continuous V) (hu : ContDiff ℝ 1 u) :
    form R V u = (∫ x in cube n R, kinetic u x) + ∫ x in cube n R, V x * u x ^ 2 :=
  integral_add (cube_integrable (continuous_kinetic hu))
    (cube_integrable (hV.mul (hu.continuous.pow 2)))

private theorem potential_integral_le {R b : ℝ} {V u : Space n → ℝ} (hV : Continuous V)
    (hu : Continuous u) (hb : ∀ x ∈ cube n R, V x ≤ b) :
    (∫ x in cube n R, V x * u x ^ 2) ≤ b * mass R u := by
  unfold mass
  rw [← integral_const_mul]
  exact cube_integral_mono (hV.mul (hu.pow 2)) ((hu.pow 2).const_mul b)
    (fun x hx => mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _))

private theorem energy_le_of_form_le {R a : ℝ} {V u : Space n → ℝ}
    {B : (Space n → ℝ) → Prop} (hV : Continuous V) (hu : ContDiff ℝ 1 u) (hb : B u)
    (hm : 0 < mass R u) (ha : form R V u ≤ a * mass R u) : energy R V B ≤ a :=
  (energy_le_trial hV hu hb hm).trans ((div_le_iff₀ hm).2 ha)

private theorem finite_bounds {R a b : ℝ} (hR : 0 < R) {V : Space n → ℝ} (hV : Continuous V)
    (hab : ∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) :
    energy R V (periodic R) - energy R V (fun _ => True) ≤ b - a ∧
      energy R V (dirichlet R) - energy R V (fun _ => True) ≤
        (n : ℝ) * (frequency R) ^ 2 + (b - a) := by
  have h1 : ContDiff ℝ 1 (fun _ : Space n => (1 : ℝ)) := contDiff_const
  have hm := constant_mass_pos (n := n) hR
  have hN : a ≤ energy R V (fun _ => True) :=
    le_csInf ⟨_, _, h1, trivial, hm, rfl⟩ (le_rayleigh hV (fun x hx => (hab x hx).1))
  have hP : energy R V (periodic R) ≤ b := by
    apply energy_le_of_form_le hV h1 (by intro x hx i hi; rfl) hm
    rw [form_eq hV h1]
    simpa [kinetic, coordDeriv] using
      potential_integral_le hV h1.continuous (fun x hx => (hab x hx).2)
  have hD : energy R V (dirichlet R) ≤ (n : ℝ) * (frequency R) ^ 2 + b := by
    apply energy_le_of_form_le hV (cosineTrial_smooth R) (cosineTrial_dirichlet hR)
      (cosineTrial_mass_pos hR)
    rw [form_eq hV (cosineTrial_smooth R), cosineTrial_kinetic hR, add_mul]
    exact add_le_add_right
      (potential_integral_le hV (cosineTrial_smooth R).continuous (fun x hx => (hab x hx).2)) _
  exact ⟨by linarith, by linarith⟩

private theorem sin_cos_mass (a b : ℝ) :
    (Real.sin a * b) ^ 2 + (Real.cos a * b) ^ 2 = b ^ 2 := by
  linear_combination b ^ 2 * Real.sin_sq_add_cos_sq a

private theorem localization_density {θ u : Space n → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hu : ContDiff ℝ 1 u) (V : Space n → ℝ) (x : Space n) :
    density V (fun y => Real.sin (θ y) * u y) x +
      density V (fun y => Real.cos (θ y) * u y) x =
        density V u x + kinetic θ x * u x ^ 2 := by
  let v : Space n → ℝ := fun y => Real.sin (θ y) * u y
  let w : Space n → ℝ := fun y => Real.cos (θ y) * u y
  have hθ' := (hθ.differentiable one_ne_zero x).hasFDerivAt
  have hu' := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hv := (hθ'.sin.fun_mul hu').fderiv
  have hw := (hθ'.cos.fun_mul hu').fderiv
  have hkin : kinetic v x + kinetic w x = kinetic u x + kinetic θ x * u x ^ 2 := by
    unfold kinetic
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v, w, coordDeriv]
    rw [hv, hw]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination
      ((fderiv ℝ u x (Pi.single i 1)) ^ 2 +
        (fderiv ℝ θ x (Pi.single i 1)) ^ 2 * u x ^ 2) * Real.sin_sq_add_cos_sq (θ x)
  change density V v x + density V w x = _
  unfold density
  linear_combination hkin + V x * sin_cos_mass (θ x) (u x)

-- The sine and cosine of a cutoff angle give a quadratic partition of unity.
private theorem localization_lower {R a C : ℝ} {V θ : Space n → ℝ} (hR : 0 < R)
    (hV : Continuous V) (hθ : ContDiff ℝ 1 θ)
    (hD : dirichlet R (fun x => Real.sin (θ x)))
    (hout : ∀ x ∈ cube n R, a ≤ V x ∨ Real.cos (θ x) = 0)
    (herr : ∀ x, kinetic θ x ≤ C) :
    min (energy R V (dirichlet R)) a - C ≤ energy R V (fun _ => True) := by
  apply le_csInf (s := rayleigh R V (fun _ => True))
  · exact ⟨_, fun _ => 1, contDiff_const, trivial, constant_mass_pos hR, rfl⟩
  rintro e ⟨u, hu, _, hm, rfl⟩
  let v : Space n → ℝ := fun x => Real.sin (θ x) * u x
  let w : Space n → ℝ := fun x => Real.cos (θ x) * u x
  have hv : ContDiff ℝ 1 v := hθ.sin.mul hu
  have hw : ContDiff ℝ 1 w := hθ.cos.mul hu
  have hvD : dirichlet R v := by
    intro x hx hxb
    simp [v, hD x hx hxb]
  have hmass : mass R v + mass R w = mass R u := by
    unfold mass
    rw [← integral_add (f := fun x => v x ^ 2) (g := fun x => w x ^ 2)
      (cube_integrable (hv.continuous.pow 2)) (cube_integrable (hw.continuous.pow 2))]
    exact setIntegral_congr_fun measurableSet_Icc (fun x _ => sin_cos_mass (θ x) (u x))
  have hform : form R V v + form R V w = form R V u +
      ∫ x in cube n R, kinetic θ x * u x ^ 2 := by
    unfold form
    rw [← integral_add (cube_integrable (continuous_density hV hv))
        (cube_integrable (continuous_density hV hw)),
      ← integral_add (g := fun x => kinetic θ x * u x ^ 2)
        (cube_integrable (continuous_density hV hu))
        (cube_integrable ((continuous_kinetic hθ).mul (hu.continuous.pow 2)))]
    exact setIntegral_congr_fun measurableSet_Icc (fun x _ => localization_density hθ hu V x)
  have hvLower : energy R V (dirichlet R) * mass R v ≤ form R V v :=
    energy_mul_mass_le_form hV hv hvD
  have hwLower : a * mass R w ≤ form R V w := by
    unfold mass form
    rw [← integral_const_mul]
    refine cube_integral_mono ((hw.continuous.pow 2).const_mul a) (continuous_density hV hw) ?_
    intro x hx
    have hpot : a * w x ^ 2 ≤ V x * w x ^ 2 := by
      rcases hout x hx with h | h
      · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
      · simp [w, h]
    exact hpot.trans (le_add_of_nonneg_left (kinetic_nonneg w x))
  have hmin : min (energy R V (dirichlet R)) a * mass R u ≤ form R V v + form R V w := by
    rw [← hmass, mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (mass_nonneg R v)).trans hvLower)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (mass_nonneg R w)).trans hwLower)
  have herror : (∫ x in cube n R, kinetic θ x * u x ^ 2) ≤ C * mass R u := by
    unfold mass
    rw [← integral_const_mul]
    exact cube_integral_mono ((continuous_kinetic hθ).mul (hu.continuous.pow 2))
      ((hu.continuous.pow 2).const_mul C)
      (fun x _ => mul_le_mul_of_nonneg_right (herr x) (sq_nonneg _))
  apply (le_div_iff₀ hm).2
  rw [sub_mul]
  linarith only [hform, hmin, herror]

private theorem potential_tail {V : Space n → ℝ} {L δ : ℝ}
    (hL : Tendsto V (cocompact (Space n)) (𝓝 L)) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ x, T < ‖x‖ → |V x - L| < δ := by
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp hL δ hδ)
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine ⟨max 1 r, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  have hxK : x ∈ Kᶜ := fun hmem =>
    (not_lt_of_ge ((hr x hmem).trans (le_max_right 1 r))) hx
  simpa only [Real.dist_eq, mem_ofPred_eq] using hsub hxK

private theorem exists_cutoff_angle (n : ℕ) :
    ∃ (θ : Space n → ℝ) (M : ℝ), ContDiff ℝ 1 θ ∧ 0 ≤ M ∧
      (∀ x, ‖fderiv ℝ θ x‖ ≤ M) ∧
      (∀ x, ‖x‖ ≤ 1 / 2 → θ x = Real.pi / 2) ∧
      (∀ x, 1 ≤ ‖x‖ → θ x = 0) := by
  let b : ContDiffBump (0 : Space n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let θ : Space n → ℝ := fun x => (Real.pi / 2) * b x
  have hθ : ContDiff ℝ 1 θ := contDiff_const.mul (b.contDiff (n := 1))
  have hs : HasCompactSupport θ :=
    b.hasCompactSupport.comp_left (g := fun y => (Real.pi / 2) * y) (mul_zero _)
  obtain ⟨M, hM⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hθ.continuous_fderiv one_ne_zero)
  refine ⟨θ, M, hθ, (norm_nonneg _).trans (hM 0), hM, ?_, ?_⟩
  · intro x hx
    have hb := b.one_of_mem_closedBall (x := x) (by simpa [b, Metric.mem_closedBall] using hx)
    simp [θ, hb]
  · intro x hx
    have hb := b.zero_of_le_dist (x := x) (by simpa [b] using hx)
    simp [θ, hb]

-- Rescaling a smooth cutoff differentiates as in mo-258712.
private theorem scaled_kinetic_bound {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {θ : Space n → ℝ} (hθ : ContDiff ℝ 1 θ) (hder : ∀ x, ‖fderiv ℝ θ x‖ ≤ M)
    (x : Space n) :
    kinetic (fun y => θ (R⁻¹ • y)) x ≤ (n : ℝ) * (R⁻¹ * M) ^ 2 := by
  have hg : HasFDerivAt (fun y : Space n => R⁻¹ • y)
      (R⁻¹ • ContinuousLinearMap.id ℝ (Space n)) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have h := ((hθ.differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x hg).fderiv
  have hnorm : ‖fderiv ℝ (fun y => θ (R⁻¹ • y)) x‖ ≤ R⁻¹ * M := by
    change ‖fderiv ℝ (θ ∘ fun y => R⁻¹ • y) x‖ ≤ _
    rw [h, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_mul_of_nonneg_left (hder _) (inv_nonneg.mpr hR.le)
  have hpos : 0 ≤ R⁻¹ * M := mul_nonneg (inv_nonneg.mpr hR.le) hM
  have hi (i : Fin n) : coordDeriv (fun y => θ (R⁻¹ • y)) x i ^ 2 ≤ (R⁻¹ * M) ^ 2 := by
    apply sq_le_sq.mpr
    rw [← Real.norm_eq_abs, abs_of_nonneg hpos]
    exact (by
      simpa [coordDeriv, Pi.norm_single] using
        (fderiv ℝ (fun y => θ (R⁻¹ • y)) x).le_opNorm (Pi.single i (1 : ℝ)) :
      ‖coordDeriv (fun y => θ (R⁻¹ • y)) x i‖ ≤ ‖fderiv ℝ (fun y => θ (R⁻¹ • y)) x‖).trans hnorm
  calc
    kinetic (fun y => θ (R⁻¹ • y)) x ≤ ∑ _ : Fin n, (R⁻¹ * M) ^ 2 :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp

private theorem eventual_neumann_lower {V : Space n → ℝ} {L δ : ℝ} (hV : Continuous V)
    (hL : Tendsto V (cocompact (Space n)) (𝓝 L)) (hδ : 0 < δ) :
    ∀ᶠ R in atTop, min (energy R V (dirichlet R)) (L - δ) - δ ≤
      energy R V (fun _ => True) := by
  obtain ⟨T, hT, htail⟩ := potential_tail hL hδ
  obtain ⟨θ, M, hθ, hM, hder, hin, hout⟩ := exists_cutoff_angle n
  have hzero : Tendsto (fun R : ℝ => (n : ℝ) * (R⁻¹ * M) ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const M).pow 2).const_mul (n : ℝ)
  have hsmall : ∀ᶠ R : ℝ in atTop, (n : ℝ) * (R⁻¹ * M) ^ 2 < δ :=
    hzero.eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop (2 * T), hsmall] with R hRlarge hRsmall
  have hR : 0 < R := by linarith
  let θR : Space n → ℝ := fun x => θ (R⁻¹ • x)
  have hθR : ContDiff ℝ 1 θR := hθ.comp (contDiff_id.const_smul R⁻¹)
  have hscale (x : Space n) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]
  have hD : dirichlet R (fun x => Real.sin (θR x)) := by
    rintro x _ ⟨i, hi⟩
    have hxi : ‖x i‖ = R := by
      rcases hi with hi | hi <;> simp [hi, Real.norm_eq_abs, abs_of_pos hR]
    have hx : 1 ≤ ‖R⁻¹ • x‖ := by
      rw [hscale, le_div_iff₀ hR, one_mul, ← hxi]
      exact norm_le_pi_norm x i
    simp [θR, hout _ hx]
  have hext (x : Space n) : L - δ ≤ V x ∨ Real.cos (θR x) = 0 := by
    by_cases hx : ‖x‖ ≤ R / 2
    · have hsmallNorm : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
        rw [hscale, div_le_iff₀ hR]
        linarith
      right
      simp [θR, hin _ hsmallNorm, Real.cos_pi_div_two]
    · have h := (abs_lt.mp (htail x (by linarith [lt_of_not_ge hx]))).1
      left
      linarith
  have hlower := localization_lower hR hV hθR hD (fun x _ => hext x)
    (scaled_kinetic_bound hR hM hθ hder)
  linarith only [hlower, hRsmall]

-- The cosine trial has square bounded by one, so a fixed compact region contributes
-- a bounded amount to its potential integral as the cube grows.
private theorem cosineTrial_potential_tail {V : Space n → ℝ} {L δ T : ℝ} (hV : Continuous V)
    (htail : ∀ x, T < ‖x‖ → |V x - L| < δ) :
    ∃ A : ℝ, ∀ R : ℝ, (∫ x in cube n R, V x * cosineTrial R x ^ 2) ≤
      (L + δ) * mass R (cosineTrial R : Space n → ℝ) + A := by
  let K := Metric.closedBall (0 : Space n) T
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKm : MeasurableSet K := hK.measurableSet
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hV.sub continuous_const).continuousOn
    (f := fun x => V x - (L + δ))
  let C := max B 0
  let g : Space n → ℝ := K.indicator (fun _ => C)
  have hg : Integrable g volume :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    by_cases hx : x ∈ K <;> simp [g, hx, C]
  refine ⟨∫ x, g x, fun R => ?_⟩
  let w : Space n → ℝ := cosineTrial R
  have hw : Continuous (fun x => w x ^ 2) := (cosineTrial_smooth R).continuous.pow 2
  have hbase : IntegrableOn (fun x => (L + δ) * w x ^ 2) (cube n R) :=
    cube_integrable (hw.const_mul _)
  have hpoint (x : Space n) : V x * w x ^ 2 ≤ (L + δ) * w x ^ 2 + g x := by
    by_cases hx : x ∈ K
    · have hVx : V x ≤ L + δ + C := by
        have h := (le_abs_self (V x - (L + δ))).trans ((hB x hx).trans (le_max_left B 0))
        linarith
      have hm := mul_le_mul_of_nonneg_right hVx (sq_nonneg (w x))
      have hc := mul_le_mul_of_nonneg_left (cosineTrial_sq_le_one R x) (le_max_right B 0)
      change C * w x ^ 2 ≤ C * 1 at hc
      rw [show g x = C by simp [g, hx]]
      linarith only [hm, hc]
    · have hxnorm : T < ‖x‖ := by simpa [K, Metric.mem_closedBall] using hx
      have hVx : V x ≤ L + δ := by linarith [(abs_lt.mp (htail x hxnorm)).2]
      simpa [g, hx] using mul_le_mul_of_nonneg_right hVx (sq_nonneg (w x))
  calc
    (∫ x in cube n R, V x * w x ^ 2) ≤ ∫ x in cube n R, (L + δ) * w x ^ 2 + g x :=
      setIntegral_mono_on (cube_integrable (hV.mul hw)) (hbase.add hg.integrableOn)
        measurableSet_Icc (fun x _ => hpoint x)
    _ = (L + δ) * mass R w + ∫ x in cube n R, g x := by
      rw [integral_add hbase hg.integrableOn, integral_const_mul]
      rfl
    _ ≤ (L + δ) * mass R w + ∫ x, g x :=
      add_le_add_right (setIntegral_le_integral hg (Eventually.of_forall hg0)) _

private theorem eventual_dirichlet_upper (hn : 0 < n) {V : Space n → ℝ} {L δ : ℝ}
    (hV : Continuous V) (hL : Tendsto V (cocompact (Space n)) (𝓝 L)) (hδ : 0 < δ) :
    ∀ᶠ R in atTop, energy R V (dirichlet R) ≤ L + δ := by
  obtain ⟨T, _, htail⟩ := potential_tail hL (half_pos hδ)
  obtain ⟨A, hA⟩ := cosineTrial_potential_tail hV htail
  have hfreq : frequency = fun R => (Real.pi / 2) * R⁻¹ := by
    funext R
    rw [frequency, ← div_div, div_eq_mul_inv (Real.pi / 2) R]
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hk := ((hinv.const_mul (Real.pi / 2)).pow 2).const_mul (n : ℝ)
  have hp := (hinv.comp (tendsto_pow_atTop hn.ne')).const_mul A
  have hsum : Tendsto (fun R : ℝ => (n : ℝ) * (frequency R) ^ 2 + A / R ^ n) atTop (𝓝 0) := by
    simpa [hfreq, div_eq_mul_inv, Function.comp_def] using hk.add hp
  have hsmall : ∀ᶠ R : ℝ in atTop, (n : ℝ) * (frequency R) ^ 2 + A / R ^ n < δ / 2 :=
    hsum.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with R hR hsmallR
  have hD : energy R V (dirichlet R) ≤ (n : ℝ) * (frequency R) ^ 2 + (L + δ / 2) + A / R ^ n := by
    apply energy_le_of_form_le hV (cosineTrial_smooth R) (cosineTrial_dirichlet hR)
      (cosineTrial_mass_pos hR)
    rw [form_eq hV (cosineTrial_smooth R), cosineTrial_kinetic hR, cosineTrial_mass hR]
    have hpot := hA R
    rw [cosineTrial_mass hR] at hpot
    calc
      _ ≤ (n : ℝ) * (frequency R) ^ 2 * R ^ n + ((L + δ / 2) * R ^ n + A) :=
        add_le_add_right hpot _
      _ = _ := by
        linear_combination -(div_mul_cancel₀ A (pow_pos hR n).ne')
  linarith only [hD, hsmallR]

private theorem gap_tendsto_zero (hn : 0 < n) {V : Space n → ℝ} (hV : Continuous V)
    {L : ℝ} (hL : Tendsto V (cocompact (Space n)) (𝓝 L)) :
    Tendsto (fun R => energy R V (dirichlet R) - energy R V (fun _ => True)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventual_dirichlet_upper hn hV hL hδ,
    eventual_neumann_lower hV hL hδ] with R hR hD hN
  obtain ⟨hNP, hPD⟩ := ordering hR hV
  have hgap := sub_nonneg.mpr (hNP.trans hPD)
  have hmin : energy R V (dirichlet R) - 2 * δ ≤ min (energy R V (dirichlet R)) (L - δ) :=
    le_min (by linarith) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgap]
  linarith only [hN, hmin, hε, show δ = ε / 4 from rfl]

end MO304878

theorem OMA.solution : type_of% @OMA.S_mo_304878.main := by
  intro n hn V hV
  exact ⟨fun R hR => MO304878.ordering hR hV,
    fun R a b hR hab => MO304878.finite_bounds hR hV hab,
    fun _ hL => MO304878.gap_tendsto_zero hn hV hL⟩
