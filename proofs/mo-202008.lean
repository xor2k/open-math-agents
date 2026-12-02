import OMAStatements.S_mo_202008

open Set MeasureTheory
open OMA.S_mo_202008

namespace OMA.CubicIntegral

private theorem cube_root {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem substitute {s t : Set ℝ} {f d g h : ℝ → ℝ}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasDerivAt f (d x) x)
    (hi : InjOn f s) (hr : f '' s = t) (he : ∀ x ∈ s, |d x| * g (f x) = h x) :
    (IntegrableOn g t ↔ IntegrableOn h s) ∧
      (∫ y in t, g y) = ∫ x in s, h x := by
  have hd := fun x hx => (hf x hx).hasDerivWithinAt (s := s)
  have he' : EqOn (fun x => |d x| • g (f x)) h s := he
  subst t
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hi g).trans ?_, ?_⟩
  · exact ⟨fun h => h.congr_fun he' hs, fun h => h.congr_fun he'.symm hs⟩
  · rw [integral_image_eq_integral_abs_deriv_smul hs hd hi, setIntegral_congr_fun hs he']

private theorem increasing {s : Set ℝ} {f d : ℝ → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasDerivAt f (d x) x) (hd : ∀ x ∈ s, 0 < d x) :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      rw [(hf x hx').deriv]
      exact hd x hx')

private theorem image_positive {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (h0 : f 0 = 0) (hp : ∀ x > 0, 0 < f x) (hu : ∀ y > 0, ∃ x > 0, y ≤ f x) :
    f '' Ioi 0 = Ioi 0 := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hp x hx) ?_
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hu y hy
  have h := intermediate_value_Icc hx.le (hc.mono (fun z hz => hz.1))
  obtain ⟨z, hz, he⟩ := h (show y ∈ Icc (f 0) (f x) from ⟨by rw [h0]; exact hy.le, hxy⟩)
  refine ⟨z, lt_of_le_of_ne hz.1 ?_, he⟩
  intro hz0
  exact hy.ne' (he.symm.trans (hz0 ▸ h0))

private theorem integrand_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (integrand (a,b)) (Ioi 0) := by
  have hcont : ContinuousOn (integrand (a,b)) (Ici 0) := by
    unfold integrand
    refine continuous_id.continuousOn.div
      (((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).comp
        (by fun_prop)).continuousOn) ?_
    intro t ht
    have ht' : 0 ≤ t := ht
    dsimp
    positivity
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    simp [zero_le_one]
  rw [← hunion]
  have hcompact : ContinuousOn (integrand (a,b)) (Icc 0 1) :=
    hcont.mono (fun _ h => h.1)
  refine (hcompact.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union ?_
  have htail : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hm : Measurable (integrand (a,b)) := by
    unfold integrand
    exact measurable_id.div ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).measurable.comp
      (by fun_prop))
  refine htail.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  have hden : t ^ 3 ≤ ((t ^ 3 + a ^ 3) * (t ^ 3 + b ^ 3) ^ 2) ^ (1 / 3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [cube_root (by positivity)]
    calc
      (t ^ 3) ^ 3 = t ^ 3 * (t ^ 3) ^ 2 := by ring
      _ ≤ _ := by
        have h1 : t ^ 3 ≤ t ^ 3 + a ^ 3 := le_add_of_nonneg_right (by positivity)
        have h2 : t ^ 3 ≤ t ^ 3 + b ^ 3 := le_add_of_nonneg_right (by positivity)
        exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)
  rw [Real.norm_of_nonneg (by unfold integrand; positivity)]
  change t / _ ≤ t ^ (-2 : ℝ)
  calc
    t / _ ≤ t / t ^ (3 : ℕ) := div_le_div_of_nonneg_left ht'.le (by positivity) hden
    _ = t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht'.le,
        Real.rpow_natCast]
      field_simp

private noncomputable def sextic (c x : ℝ) : ℝ :=
  (x ^ 3 - 1) ^ 2 + 4 * c * x ^ 3

private noncomputable def sexticIntegrand (c x : ℝ) : ℝ := x / Real.sqrt (sextic c x)

private noncomputable def cubicPoly (c x : ℝ) : ℝ :=
  4 * c * x ^ 3 + (3 * x + 1) ^ 2

private noncomputable def elliptic (c x : ℝ) : ℝ := 1 / Real.sqrt (cubicPoly c x)

private theorem sextic_pos {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : 0 < sextic c x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

/-- The substitution whose cube is `t^3(t^3+a^3)/(a^3(t^3+b^3))`
gives a sextic radicand. -/
private theorem to_sextic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (sexticIntegrand (b ^ 3 / a ^ 3)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), integrand (a,b) t) =
        a⁻¹ * ∫ u in Ioi (0 : ℝ), sexticIntegrand (b ^ 3 / a ^ 3) u := by
  let A := a ^ (3 : ℕ)
  let B := b ^ (3 : ℕ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let r (t : ℝ) := t ^ 3 * (t ^ 3 + A) / (A * (t ^ 3 + B))
  let u (t : ℝ) := r t ^ (1 / 3 : ℝ)
  let D (t : ℝ) := (t ^ 3) ^ 2 + 2 * B * t ^ 3 + A * B
  let d (t : ℝ) := t ^ 2 * D t / (A * (t ^ 3 + B) ^ 2 * (u t) ^ 2)
  have hr (t : ℝ) (ht : 0 < t) : 0 < r t := by dsimp [r]; positivity
  have hu (t : ℝ) (ht : 0 < t) : 0 < u t := by
    exact Real.rpow_pos_of_pos (hr t ht) _
  have hu3 (t : ℝ) (ht : 0 < t) : (u t) ^ 3 = r t := cube_root (hr t ht).le
  have hD (t : ℝ) (ht : 0 < t) : 0 < D t := by dsimp [D]; positivity
  have hd (t : ℝ) (ht : t ∈ Ioi 0) : 0 < d t := by
    have ht' : 0 < t := ht
    have := hu t ht
    have := hD t ht
    dsimp only [d]
    positivity
  have hder (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt u (d t) t := by
    have ht' : 0 < t := ht
    have hQ : 0 < t ^ 3 + B := by positivity
    have ht3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_id t).fun_pow 3
    have hquot : HasDerivAt r (3 * t ^ 2 * D t / (A * (t ^ 3 + B) ^ 2)) t := by
      apply ((ht3.mul (ht3.add_const A)).div ((ht3.add_const B).const_mul A)
        (mul_ne_zero hA.ne' hQ.ne')).congr_deriv
      dsimp [D]
      field_simp
      ring
    have hp : r t ^ ((1 / 3 : ℝ) - 1) = ((u t) ^ 2)⁻¹ := by
      rw [show (1 / 3 : ℝ) - 1 = -(1 / 3 * (2 : ℕ)) by norm_num,
        Real.rpow_neg (hr t ht).le, Real.rpow_mul_natCast (hr t ht).le]
    apply (hquot.rpow_const (Or.inl (hr t ht).ne')).congr_deriv
    rw [hp]
    dsimp only [d]
    have hu' := hu t ht
    field_simp
  have hui : u '' Ioi 0 = Ioi 0 := by
    refine image_positive (f := u) ?_ ?_ hu ?_
    · have hc : ContinuousOn r (Ici 0) := by
        dsimp only [r]
        refine (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3 * (x ^ 3 + A)) (Ici 0)).div
          (by fun_prop) ?_
        intro t ht
        have ht' : 0 ≤ t := ht
        positivity
      exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 3 : ℝ))).comp_continuousOn hc
    · norm_num [u, r, Real.zero_rpow]
    · intro y hy
      let t := max b (2 * a * y)
      have ht : 0 < t := hb.trans_le (le_max_left _ _)
      have hb3 : B ≤ t ^ 3 := by dsimp [B]; gcongr; exact le_max_left _ _
      have ht3 : (2 * a * y) ^ (3 : ℕ) ≤ t ^ 3 := by gcongr; exact le_max_right _ _
      have hbound : 2 * A * y ^ 3 ≤ t ^ 3 := by
        calc
          2 * A * y ^ 3 ≤ 8 * A * y ^ 3 := by gcongr; norm_num
          _ = (2 * a * y) ^ 3 := by dsimp [A]; ring
          _ ≤ _ := ht3
      refine ⟨t, ht, (pow_le_pow_iff_left₀ hy.le (hu t ht).le (by decide : (3 : ℕ) ≠ 0)).mp ?_⟩
      rw [hu3 t ht]
      apply (le_div_iff₀ (by positivity : 0 < A * (t ^ 3 + B))).mpr
      calc
        y ^ 3 * (A * (t ^ 3 + B)) ≤ y ^ 3 * (A * (t ^ 3 + t ^ 3)) := by gcongr
        _ = (2 * A * y ^ 3) * t ^ 3 := by ring
        _ ≤ t ^ 3 * t ^ 3 := by gcongr
        _ ≤ t ^ 3 * (t ^ 3 + A) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA.le) (by positivity)
  have hweight (t : ℝ) (ht : t ∈ Ioi 0) :
      |d t| * sexticIntegrand (B / A) (u t) = a * integrand (a,b) t := by
    have ht' : 0 < t := ht
    have hQ : 0 < t ^ 3 + B := by positivity
    have hu' := hu t ht
    have hD' := hD t ht
    have hsqrt : Real.sqrt (sextic (B / A) (u t)) = D t / (A * (t ^ 3 + B)) := by
      have he : sextic (B / A) (u t) = (D t / (A * (t ^ 3 + B))) ^ 2 := by
        rw [sextic, hu3 t ht]
        dsimp [r, D]
        field_simp
        ring
      rw [he, Real.sqrt_sq (by positivity)]
    have hroot : (((t ^ 3 + A) * (t ^ 3 + B) ^ 2) ^ (1 / 3 : ℝ)) =
        a * (t ^ 3 + B) * u t / t := by
      apply (Odd.pow_injective (R := ℝ) (by decide : Odd (3 : ℕ)))
      change (_ ^ (3 : ℕ)) = (_ ^ (3 : ℕ))
      rw [cube_root (by positivity), div_pow, mul_pow, mul_pow, hu3 t ht]
      dsimp only [r]
      change (t ^ 3 + A) * (t ^ 3 + B) ^ 2 =
        A * (t ^ 3 + B) ^ 3 * (t ^ 3 * (t ^ 3 + A) / (A * (t ^ 3 + B))) / t ^ 3
      field_simp
    rw [abs_of_pos (hd t ht), sexticIntegrand, hsqrt]
    change d t * (u t / (D t / (A * (t ^ 3 + B)))) =
      a * (t / (((t ^ 3 + A) * (t ^ 3 + B) ^ 2) ^ (1 / 3 : ℝ)))
    rw [hroot]
    dsimp only [d]
    field_simp
  have hs := substitute measurableSet_Ioi hder (increasing (convex_Ioi _) hder hd).injOn hui hweight
  refine ⟨hs.1.mpr ((integrand_integrable ha hb).const_mul a), ?_⟩
  rw [integral_const_mul] at hs
  rw [hs.2]
  field_simp

/-- Inversion on the tail above one folds the sextic integral onto the unit interval. -/
private theorem fold_sextic {c : ℝ} (hc : 0 < c)
    (hi : IntegrableOn (sexticIntegrand c) (Ioi 0)) :
    (∫ u in Ioi (0 : ℝ), sexticIntegrand c u) =
      ∫ x in Ioo (0 : ℝ) 1, (x + 1) / Real.sqrt (sextic c x) := by
  let d (x : ℝ) := -(1 / x ^ 2)
  let h (x : ℝ) := 1 / Real.sqrt (sextic c x)
  -- adapted from `inv_image` in proofs/mo-244179.lean
  have hi_inv : (fun x : ℝ => x⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      exact (lt_inv_comm₀ hx0 zero_lt_one).1 (by simpa only [inv_one] using hx)
    · intro ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      refine ⟨t⁻¹, ⟨inv_pos.mpr ht0, ?_⟩, inv_inv t⟩
      simpa only [inv_one] using (inv_lt_inv₀ ht0 zero_lt_one).2 ht
  have hder (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt (fun y : ℝ => y⁻¹) (d x) x := by
    simpa [d, neg_div] using (hasDerivAt_id x).fun_inv hx.1.ne'
  have hw (x : ℝ) (hx : x ∈ Ioo 0 1) : |d x| * sexticIntegrand c x⁻¹ = h x := by
    have hx' : 0 < x := hx.1
    have hs : 0 < Real.sqrt (sextic c x) := Real.sqrt_pos.2 (sextic_pos hc hx')
    have he : sextic c x⁻¹ = ((x ^ 3)⁻¹) ^ 2 * sextic c x := by
      unfold sextic
      field_simp
      ring
    have hs' : Real.sqrt (sextic c x⁻¹) = (x ^ 3)⁻¹ * Real.sqrt (sextic c x) := by
      rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [sexticIntegrand, hs']
    dsimp only [d, h]
    rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / x ^ 2)]
    field_simp
  have hsub := substitute measurableSet_Ioo hder inv_injective.injOn hi_inv hw
  have hleft : IntegrableOn (sexticIntegrand c) (Ioc 0 1) :=
    hi.mono_set (fun _ hx => hx.1)
  have hright : IntegrableOn (sexticIntegrand c) (Ioi 1) :=
    hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    simp [zero_le_one]
  calc
    _ = (∫ x in Ioc (0 : ℝ) 1, sexticIntegrand c x) +
        ∫ x in Ioi (1 : ℝ), sexticIntegrand c x := by
      rw [← hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hleft hright]
    _ = (∫ x in Ioo (0 : ℝ) 1, sexticIntegrand c x) + ∫ x in Ioo (0 : ℝ) 1, h x := by
      rw [integral_Ioc_eq_integral_Ioo, hsub.2]
    _ = _ := by
      rw [← integral_add (hleft.mono_set Ioo_subset_Ioc_self) (hsub.1.mp hright)]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x _
      unfold sexticIntegrand h
      simp only [add_div]

/-- The substitution `x / (1 - x)^2` turns the folded radicand into a cubic. -/
private theorem to_elliptic {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioo (0 : ℝ) 1, (x + 1) / Real.sqrt (sextic c x)) =
      ∫ z in Ioi (0 : ℝ), elliptic c z := by
  let f (x : ℝ) := x / (1 - x) ^ 2
  let d (x : ℝ) := (x + 1) / (1 - x) ^ 3
  have hder (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt f (d x) x := by
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    apply ((hasDerivAt_id x).div (((hasDerivAt_id x).const_sub 1).fun_pow 2)
      (pow_ne_zero _ hx'.ne')).congr_deriv
    dsimp [d]
    field_simp
    ring
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < d x := by
    have hx' : 0 < x := hx.1
    have hx'' : 0 < 1 - x := sub_pos.mpr hx.2
    dsimp [d]
    positivity
  have him : f '' Ioo 0 1 = Ioi 0 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : 0 < x := hx.1
      have hx'' : 0 < 1 - x := sub_pos.mpr hx.2
      change 0 < f x
      dsimp [f]
      positivity
    · intro y hy
      have hy' : 0 < y := hy
      let t := (y + 1) / (y + 2)
      have hden : 0 < y + 2 := by positivity
      have ht : 0 < t := by dsimp [t]; positivity
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
      have hc' : ContinuousOn f (Icc 0 t) := by
        dsimp [f]
        refine continuous_id.continuousOn.div (by fun_prop) ?_
        intro x hx
        exact pow_ne_zero _ (sub_pos.mpr (hx.2.trans_lt ht1)).ne'
      have hf0 : f 0 = 0 := by simp [f]
      have hft : f t = (y + 1) * (y + 2) := by
        dsimp [f, t]
        field_simp
        ring
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.le hc'
        (show y ∈ Icc (f 0) (f t) from ⟨by rw [hf0]; exact hy'.le, by rw [hft]; nlinarith⟩)
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, hx.2.trans_lt ht1⟩, he⟩
      intro hx0
      exact hy'.ne' (he.symm.trans (hx0 ▸ hf0))
  have hw (x : ℝ) (hx : x ∈ Ioo 0 1) :
      |d x| * elliptic c (f x) = (x + 1) / Real.sqrt (sextic c x) := by
    have hx' : 0 < x := hx.1
    have hx'' : 0 < 1 - x := sub_pos.mpr hx.2
    have hs : 0 < Real.sqrt (sextic c x) := Real.sqrt_pos.2 (sextic_pos hc hx')
    have he : cubicPoly c (f x) = (((1 - x) ^ 3)⁻¹) ^ 2 * sextic c x := by
      unfold cubicPoly f sextic
      field_simp
      ring
    rw [abs_of_pos (hd x hx), elliptic, he, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    dsimp only [d]
    field_simp
  exact (substitute measurableSet_Ioo hder (increasing (convex_Ioo ..) hder hd).injOn him hw).2.symm

private theorem elliptic_rep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), integrand (a,b) t) =
      a⁻¹ * ∫ x in Ioi (0 : ℝ), elliptic (b ^ 3 / a ^ 3) x := by
  have hs := to_sextic ha hb
  have hc : 0 < b ^ 3 / a ^ 3 := by positivity
  rw [hs.2, fold_sextic hc hs.1, to_elliptic hc]

/-- The rational substitution for the cubic elliptic integral. -/
private theorem elliptic_transform {q : ℝ} (hq : 0 < q) :
    (∫ z in Ioi (0 : ℝ), elliptic (q ^ 3) z) =
      (3 / (1 + 2 * q)) *
        ∫ x in Ioi (0 : ℝ), elliptic (9 * q * (1 + q + q ^ 2) / (1 + 2 * q) ^ 3) x := by
  let H := 1 + 2 * q
  let k := 3 / H
  let l := 3 * q
  let n := 3 * (1 + q + q ^ 2)
  let m := 3 * (1 + q) * H
  let c := 9 * q * (1 + q + q ^ 2) / H ^ 3
  let L (x : ℝ) := l * x + H
  let N (x : ℝ) := n * x ^ 2 + m * x + H ^ 2
  let P (x : ℝ) := n * l * x ^ 3 + 3 * n * H * x ^ 2 +
    3 * (2 + q) * H ^ 2 * x + H ^ 3
  let f (x : ℝ) := k * (x * N x / L x ^ 2)
  let d (x : ℝ) := k * (P x / L x ^ 3)
  have hH : 0 < H := by dsimp [H]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hL (x : ℝ) (hx : 0 ≤ x) : 0 < L x := by dsimp [L]; positivity
  have hP (x : ℝ) (hx : 0 < x) : 0 < P x := by dsimp [P]; positivity
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : 0 < d x := by
    exact mul_pos hk (div_pos (hP x hx) (pow_pos (hL x hx.le) _))
  have hder (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt f (d x) x := by
    have hden := (hL x hx.le).ne'
    have ht := hasDerivAt_id x
    have hN := (((ht.fun_pow 2).const_mul n).add (ht.const_mul m)).add_const (H ^ 2)
    have hDL := ((ht.const_mul l).add_const H).fun_pow 2
    apply (((ht.mul hN).div hDL (pow_ne_zero 2 hden)).const_mul k).congr_deriv
    have hcoef : 2 * m * H - H ^ 2 * l = 3 * (2 + q) * H ^ 2 := by
      dsimp only [m, l]
      ring
    dsimp [d, P, N, L]
    rw [show 3 * (2 + q) * H ^ 2 = 2 * m * H - H ^ 2 * l from hcoef.symm]
    field_simp [show l * x + H ≠ 0 from hden]
    ring
  have him : f '' Ioi 0 = Ioi 0 := by
    refine image_positive ?_ (by simp [f]) ?_ ?_
    · dsimp only [f]
      apply ContinuousOn.const_mul
      refine (by unfold N; fun_prop : ContinuousOn (fun x : ℝ => x * N x) (Ici 0)).div
        (by unfold L; fun_prop) ?_
      intro x hx
      exact pow_ne_zero 2 (hL x hx).ne'
    · intro x hx
      have hL' := hL x hx.le
      dsimp only [f, N]
      positivity
    · intro y hy
      let K := k * n / (l + H) ^ 2
      have hK : 0 < K := by dsimp [K]; positivity
      let x := max 1 (y / K)
      have hx1 : 1 ≤ x := le_max_left _ _
      have hx : 0 < x := zero_lt_one.trans_le hx1
      have hL' := hL x hx.le
      have hsum : 0 < (l + H) * x := by positivity
      refine ⟨x, hx, ?_⟩
      calc
        y ≤ K * x := by
          rw [mul_comm K x, ← div_le_iff₀ hK]
          exact le_max_right _ _
        _ = k * (n * x ^ 3 / ((l + H) * x) ^ 2) := by
          dsimp only [K]
          field_simp
        _ ≤ k * (n * x ^ 3 / L x ^ 2) := by
          have hle : L x ≤ (l + H) * x := by
            dsimp only [L]
            rw [add_mul]
            exact add_le_add_right (le_mul_of_one_le_right hH.le hx1) _
          gcongr
        _ ≤ f x := by
          dsimp only [f, N]
          have hle : n * x ^ 3 ≤ x * (n * x ^ 2 + m * x + H ^ 2) := by
            calc
              n * x ^ 3 = x * (n * x ^ 2) := by ring
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ hx.le
                exact le_add_of_nonneg_right (by positivity) |>.trans
                  (le_add_of_nonneg_right (sq_nonneg H))
          gcongr
  have hw (x : ℝ) (hx : x ∈ Ioi 0) :
      |d x| * elliptic (q ^ 3) (f x) = k * elliptic c x := by
    have hx' : 0 < x := hx
    have hL' := hL x hx.le
    have hP' := hP x hx
    have he : cubicPoly (q ^ 3) (f x) = (P x / L x ^ 3) ^ 2 * cubicPoly c x := by
      dsimp only [cubicPoly, f, P, N, L, k, c, n, m, l]
      field_simp [show 3 * q * x + H ≠ 0 from hL'.ne']
      dsimp only [H]
      ring
    have hs : 0 < Real.sqrt (cubicPoly c x) := by
      apply Real.sqrt_pos.2
      unfold cubicPoly
      positivity
    rw [abs_of_pos (hd x hx), elliptic, he, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), elliptic]
    dsimp only [d]
    field_simp
  have h := (substitute measurableSet_Ioi hder (increasing (convex_Ioi _) hder hd).injOn him hw).2
  rw [h, integral_const_mul]

private theorem step_positive {s : ℝ × ℝ} (ha : 0 < s.1) (hb : 0 < s.2) :
    0 < (cubicStep s).1 ∧ 0 < (cubicStep s).2 := by
  unfold cubicStep
  constructor <;> dsimp <;> positivity

private theorem step_integral {s : ℝ × ℝ} (ha : 0 < s.1) (hb : 0 < s.2) :
    (∫ t in Ioi (0 : ℝ), integrand s t) =
      ∫ t in Ioi (0 : ℝ), integrand (cubicStep s) t := by
  obtain ⟨a, b⟩ := s
  change 0 < a at ha
  change 0 < b at hb
  let A := (a + 2 * b) / 3
  let B := (((a ^ 2 + a * b + b ^ 2) * b) / 3) ^ (1 / 3 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let q := b / a
  have hq : 0 < q := div_pos hb ha
  have ha' : b ^ 3 / a ^ 3 = q ^ 3 := (div_pow ..).symm
  have hb' : B ^ 3 / A ^ 3 = 9 * q * (1 + q + q ^ 2) / (1 + 2 * q) ^ 3 := by
    dsimp only [B]
    rw [cube_root (by positivity)]
    have hsum : 0 < a + 2 * b := by positivity
    dsimp only [A, q]
    field_simp
    ring
  change (∫ t in Ioi (0 : ℝ), integrand (a,b) t) =
    ∫ t in Ioi (0 : ℝ), integrand (A,B) t
  rw [elliptic_rep ha hb, elliptic_rep hA hB, ha', hb', elliptic_transform hq, ← mul_assoc]
  congr 1
  dsimp only [A, q]
  have hsum : 0 < a + 2 * b := by positivity
  field_simp

end OMA.CubicIntegral

theorem OMA.solution : type_of% @OMA.S_mo_202008.main := by
  intro a b ha hb n
  have hp (k : ℕ) : 0 < ((cubicStep^[k]) (a,b)).1 ∧ 0 < ((cubicStep^[k]) (a,b)).2 := by
    induction k with
    | zero => exact ⟨ha, hb⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact OMA.CubicIntegral.step_positive ih.1 ih.2
  have h := hp n
  have h' := hp (n+1)
  refine ⟨OMA.CubicIntegral.integrand_integrable h.1 h.2,
    OMA.CubicIntegral.integrand_integrable h'.1 h'.2, ?_⟩
  rw [Function.iterate_succ_apply']
  exact OMA.CubicIntegral.step_integral h.1 h.2
