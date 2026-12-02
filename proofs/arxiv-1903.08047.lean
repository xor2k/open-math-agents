import OMAStatements.S_arxiv_1903_08047

open Set MeasureTheory
open scoped Interval

namespace OMA.S_arxiv_1903_08047

noncomputable section

/- The centered cumulative functions are h₁(u) = u(2 + v)/2 and
   h₂(u) = h₁(u) + uv²/8, where v = 1 - u². -/
private def gap (u : ℝ) : ℝ := 1 - u ^ 2

private def centeredOne (u : ℝ) : ℝ := u * (gap u + 2) / 2
private def centeredTwo (u : ℝ) : ℝ := u * (gap u ^ 2 + 4 * gap u + 8) / 8

private def weightOne (u : ℝ) : ℝ := 3 * gap u / 2
private def weightTwo (u : ℝ) : ℝ := gap u * (5 * gap u + 8) / 8

private lemma gap_bounds {u : ℝ} (hu : u ∈ parameterDomain) :
    gap u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hr⟩ := hu
  have hprod := mul_nonneg (show 0 ≤ 1 - u by linarith) (show 0 ≤ 1 + u by linarith)
  exact ⟨by unfold gap; nlinarith, by unfold gap; nlinarith [sq_nonneg u]⟩

private lemma gap_pos {u : ℝ} (hu : u ∈ parameterInterior) : 0 < gap u := by
  obtain ⟨hl, hr⟩ := hu
  have hprod := mul_pos (show 0 < 1 - u by linarith) (show 0 < 1 + u by linarith)
  unfold gap
  nlinarith

private lemma gap_deriv (u : ℝ) : HasDerivAt gap (-2 * u) u := by
  refine ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)).congr_deriv ?_
  dsimp [id]
  ring

private lemma centeredOne_deriv (u : ℝ) : HasDerivAt centeredOne (weightOne u) u := by
  have h := ((hasDerivAt_id u).mul ((gap_deriv u).add_const 2)).div_const 2
  refine h.congr_deriv ?_
  dsimp [id, weightOne, gap]
  ring

private lemma centeredTwo_deriv (u : ℝ) : HasDerivAt centeredTwo (weightTwo u) u := by
  have hv := gap_deriv u
  have h := ((hasDerivAt_id u).mul (((hv.pow 2).add (hv.const_mul 4)).add_const 8)).div_const 8
  refine h.congr_deriv ?_
  dsimp [id, weightTwo, gap]
  ring

private lemma integral_weightOne {a b : ℝ} :
    (∫ u in a..b, weightOne u) = centeredOne b - centeredOne a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => centeredOne_deriv u)
    ((show Continuous weightOne by unfold weightOne gap; fun_prop).intervalIntegrable a b)

private lemma integral_weightTwo {a b : ℝ} :
    (∫ u in a..b, weightTwo u) = centeredTwo b - centeredTwo a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => centeredTwo_deriv u)
    ((show Continuous weightTwo by unfold weightTwo gap; fun_prop).intervalIntegrable a b)

private def parentOne : ParentDensity where
  weight := weightOne
  continuous := (show Continuous weightOne by unfold weightOne gap; fun_prop).continuousOn
  positive := by
    intro u hu
    have := gap_pos hu
    unfold weightOne
    positivity
  mass := by rw [integral_weightOne]; norm_num [centeredOne, gap]

private def parentTwo : ParentDensity where
  weight := weightTwo
  continuous := (show Continuous weightTwo by unfold weightTwo gap; fun_prop).continuousOn
  positive := by
    intro u hu
    have := gap_pos hu
    unfold weightTwo
    positivity
  mass := by rw [integral_weightTwo]; norm_num [centeredTwo, gap]

/- If h = 2F - 1 and the total first moment is zero, the truncated means
   sum to -2hM/(1 - h²), where M is the lower first moment for the weight of
   mass two. Writing hᵢ(u) = upᵢ(v), we set Mᵢ = -E(v)(1 - hᵢ²)/(2pᵢ(v))
   so that both sums equal uE(v). The equations Mᵢ' = Chᵢ' for a common
   coordinate C yield E'(v) = -rate(v)E(v)/2 and C(u) = uE(v)coordFactor(v). -/
private def denominator (v : ℝ) : ℝ := (v + 2) * (v ^ 2 + 4 * v + 5) * (v ^ 2 + 4 * v + 8)
private def rate (v : ℝ) : ℝ :=
  (v ^ 4 + 11 * v ^ 3 + 56 * v ^ 2 + 136 * v + 112) / denominator v

private def coordNumerator (v : ℝ) : ℝ :=
  v ^ 5 + 10 * v ^ 4 + 45 * v ^ 3 + 116 * v ^ 2 + 192 * v + 160

private def coordFactor (v : ℝ) : ℝ := coordNumerator v / (2 * denominator v)

private def amplitude (v : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..v, -rate s / 2)

private def coordinateValue (u : ℝ) : ℝ := u * amplitude (gap u) * coordFactor (gap u)

private def momentFactorOne (v : ℝ) : ℝ := v ^ 2 * (v + 3) / (4 * (v + 2))
private def momentFactorTwo (v : ℝ) : ℝ :=
  v ^ 2 * (v ^ 3 + 7 * v ^ 2 + 24 * v + 32) / (16 * (v ^ 2 + 4 * v + 8))

private def momentOne (u : ℝ) : ℝ := -(amplitude (gap u) * momentFactorOne (gap u))
private def momentTwo (u : ℝ) : ℝ := -(amplitude (gap u) * momentFactorTwo (gap u))

private lemma denominator_pos {v : ℝ} (hv : 0 ≤ v) : 0 < denominator v := by
  unfold denominator
  positivity

private lemma rate_continuousAt {v : ℝ} (hv : 0 ≤ v) : ContinuousAt rate v := by
  unfold rate
  exact ContinuousAt.div (by fun_prop) (by unfold denominator; fun_prop) (denominator_pos hv).ne'

private lemma amplitude_deriv {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt amplitude (amplitude v * (-rate v / 2)) v := by
  have hc {s : ℝ} (hs : 0 ≤ s) : ContinuousAt (fun s => -rate s / 2) s :=
    (rate_continuousAt hs).neg.div_const 2
  have hi : IntervalIntegrable (fun s => -rate s / 2) volume 0 v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hv]
    exact fun s hs => (hc hs.1).continuousWithinAt
  have hm : Measurable (fun s => -rate s / 2) := by unfold rate denominator; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (hc hv)).exp

private def coordFactorSlope (v : ℝ) : ℝ :=
  ((5 * v ^ 4 + 40 * v ^ 3 + 135 * v ^ 2 + 232 * v + 192) * denominator v -
    coordNumerator v *
      ((v ^ 2 + 4 * v + 5) * (v ^ 2 + 4 * v + 8) +
        (v + 2) * (2 * v + 4) * (2 * v ^ 2 + 8 * v + 13))) / (2 * denominator v ^ 2)

private lemma coordFactor_deriv {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt coordFactor (coordFactorSlope v) v := by
  have h := hasDerivAt_id v
  have hquad := (h.pow 2).add (h.const_mul 4)
  have hden := ((h.add_const 2).mul (hquad.add_const 5)).mul (hquad.add_const 8)
  have hnum := (((((h.pow 5).add ((h.pow 4).const_mul 10)).add
    ((h.pow 3).const_mul 45)).add ((h.pow 2).const_mul 116)).add
    (h.const_mul 192)).add_const 160
  have hquot := hnum.div (hden.const_mul 2)
    (mul_ne_zero (by norm_num) (denominator_pos hv).ne')
  refine hquot.congr_deriv ?_
  have d₁ : 0 < v + 2 := by positivity
  have d₂ : 0 < v ^ 2 + 4 * v + 5 := by positivity
  have d₃ : 0 < v ^ 2 + 4 * v + 8 := by positivity
  dsimp [id, coordFactorSlope, coordNumerator, denominator]
  field_simp [d₁.ne', d₂.ne', d₃.ne']
  ring

private def coordinateSlope (v : ℝ) : ℝ :=
  (1440 + 1112 * v + 113 * v ^ 2 - 42 * v ^ 3 - 3 * v ^ 4) /
    ((v + 2) * (v ^ 2 + 4 * v + 5) ^ 2 * (v ^ 2 + 4 * v + 8))

private lemma coordinateSlope_eq {v : ℝ} (hv : 0 ≤ v) :
    (1 + (1 - v) * rate v) * coordFactor v - 2 * (1 - v) * coordFactorSlope v =
      coordinateSlope v := by
  have d₁ : 0 < v + 2 := by positivity
  have d₂ : 0 < v ^ 2 + 4 * v + 5 := by positivity
  have d₃ : 0 < v ^ 2 + 4 * v + 8 := by positivity
  unfold rate coordFactor coordFactorSlope coordinateSlope coordNumerator denominator
  field_simp [d₁.ne', d₂.ne', d₃.ne']
  ring

private lemma coordinate_deriv_pos {u : ℝ} (hu : u ∈ parameterDomain) :
    ∃ d > 0, HasDerivAt coordinateValue d u := by
  let v := gap u
  have hv : v ∈ Icc (0 : ℝ) 1 := gap_bounds hu
  have hv₀ : 0 ≤ v := hv.1
  have hv₂ : v ^ 2 ≤ 1 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  have hv₃ : v ^ 3 ≤ 1 := calc
    v ^ 3 = v ^ 2 * v := by ring
    _ ≤ 1 * 1 := mul_le_mul hv₂ hv.2 hv.1 (by norm_num)
    _ = 1 := by norm_num
  have hv₄ : v ^ 4 ≤ 1 := calc
    v ^ 4 = v ^ 2 * v ^ 2 := by ring
    _ ≤ 1 * 1 := mul_le_mul hv₂ hv₂ (sq_nonneg _) (by norm_num)
    _ = 1 := by norm_num
  refine ⟨amplitude v * coordinateSlope v, ?_, ?_⟩
  · refine mul_pos (Real.exp_pos _) (div_pos ?_ ?_)
    · nlinarith [hv.1, sq_nonneg v]
    · positivity
  · have hE := (amplitude_deriv hv.1).comp u (gap_deriv u)
    have hL := (coordFactor_deriv hv.1).comp u (gap_deriv u)
    have h := ((hasDerivAt_id u).mul hE).mul hL
    have hu₂ : u ^ 2 = 1 - v := by dsimp [v, gap]; ring
    refine h.congr_deriv ?_
    dsimp only [id_eq, Function.comp_apply, Pi.mul_apply]
    rw [← coordinateSlope_eq hv.1, ← hu₂]
    ring

private def coordinate : Coordinate where
  value := coordinateValue
  continuous := fun u hu =>
    let ⟨_, _, hd⟩ := coordinate_deriv_pos hu
    hd.continuousAt.continuousWithinAt
  monotone := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro u hu
      obtain ⟨_, _, hd⟩ := coordinate_deriv_pos hu
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨_, hp, hd⟩ := coordinate_deriv_pos (Ioo_subset_Icc_self hu)
      rwa [hd.deriv]
  left := by norm_num [coordinateValue, gap, amplitude, coordFactor, coordNumerator, denominator]
  right := by norm_num [coordinateValue, gap, amplitude, coordFactor, coordNumerator, denominator]
  derivative_pos := by
    intro u hu
    obtain ⟨_, hp, hd⟩ := coordinate_deriv_pos (Ioo_subset_Icc_self hu)
    rwa [hd.deriv]

private lemma moment_deriv {m : ℝ → ℝ} {m' w u : ℝ} (hv : 0 ≤ gap u)
    (hm : HasDerivAt m m' (gap u))
    (hs : 2 * m' - rate (gap u) * m (gap u) = coordFactor (gap u) * w) :
    HasDerivAt (fun t => -(amplitude (gap t) * m (gap t))) (coordinateValue u * w) u := by
  have hE := (amplitude_deriv hv).comp u (gap_deriv u)
  have h := (hE.mul (hm.comp u (gap_deriv u))).neg
  refine h.congr_deriv ?_
  dsimp only [Function.comp_apply, coordinateValue]
  rw [show u * amplitude (gap u) * coordFactor (gap u) * w =
    u * amplitude (gap u) * (coordFactor (gap u) * w) by ring, ← hs]
  ring

private lemma momentFactorOne_deriv {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt momentFactorOne (v * (2 * v ^ 2 + 9 * v + 12) / (4 * (v + 2) ^ 2)) v := by
  have h := hasDerivAt_id v
  have hd : 0 < v + 2 := by positivity
  have hquot := ((h.pow 2).mul (h.add_const 3)).div ((h.add_const 2).const_mul 4)
    (mul_ne_zero (by norm_num) hd.ne')
  refine hquot.congr_deriv ?_
  dsimp [id]
  field_simp [hd.ne']
  ring

private lemma momentFactorTwo_deriv {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt momentFactorTwo
      (v * (3 * v ^ 5 + 30 * v ^ 4 + 148 * v ^ 3 + 416 * v ^ 2 + 704 * v + 512) /
        (16 * (v ^ 2 + 4 * v + 8) ^ 2)) v := by
  have h := hasDerivAt_id v
  have hd : 0 < v ^ 2 + 4 * v + 8 := by positivity
  have hnum := (h.pow 2).mul
    ((((h.pow 3).add ((h.pow 2).const_mul 7)).add (h.const_mul 24)).add_const 32)
  have hden := (((h.pow 2).add (h.const_mul 4)).add_const 8).const_mul 16
  have hquot := hnum.div hden (mul_ne_zero (by norm_num) hd.ne')
  refine hquot.congr_deriv ?_
  dsimp [id]
  field_simp [hd.ne']
  ring

private lemma momentOne_deriv {u : ℝ} (hu : u ∈ parameterDomain) :
    HasDerivAt momentOne (coordinateValue u * weightOne u) u := by
  let v := gap u
  have hv : 0 ≤ v := (gap_bounds hu).1
  have d₁ : 0 < v + 2 := by positivity
  have d₂ : 0 < v ^ 2 + 4 * v + 5 := by positivity
  have d₃ : 0 < v ^ 2 + 4 * v + 8 := by positivity
  refine moment_deriv hv (momentFactorOne_deriv hv) ?_
  change 2 * (v * (2 * v ^ 2 + 9 * v + 12) / (4 * (v + 2) ^ 2)) -
    rate v * momentFactorOne v = coordFactor v * (3 * v / 2)
  unfold rate momentFactorOne coordFactor coordNumerator denominator
  field_simp [d₁.ne', d₂.ne', d₃.ne']
  ring

private lemma momentTwo_deriv {u : ℝ} (hu : u ∈ parameterDomain) :
    HasDerivAt momentTwo (coordinateValue u * weightTwo u) u := by
  let v := gap u
  have hv : 0 ≤ v := (gap_bounds hu).1
  have d₁ : 0 < v + 2 := by positivity
  have d₂ : 0 < v ^ 2 + 4 * v + 5 := by positivity
  have d₃ : 0 < v ^ 2 + 4 * v + 8 := by positivity
  refine moment_deriv hv (momentFactorTwo_deriv hv) ?_
  change 2 * (v * (3 * v ^ 5 + 30 * v ^ 4 + 148 * v ^ 3 + 416 * v ^ 2 + 704 * v + 512) /
    (16 * (v ^ 2 + 4 * v + 8) ^ 2)) - rate v * momentFactorTwo v =
      coordFactor v * (v * (5 * v + 8) / 8)
  unfold rate momentFactorTwo coordFactor coordNumerator denominator
  field_simp [d₁.ne', d₂.ne', d₃.ne']
  ring

private lemma momentOne_identity {u : ℝ} (hu : u ∈ parameterDomain) :
    -2 * centeredOne u * momentOne u =
      u * amplitude (gap u) * (1 - centeredOne u ^ 2) := by
  let v := gap u
  have hv : 0 ≤ v := (gap_bounds hu).1
  have hd : 0 < v + 2 := by positivity
  have hu₂ : u ^ 2 = 1 - v := by dsimp [v, gap]; ring
  have hm : 2 * ((v + 2) / 2) * momentFactorOne v =
      1 - (1 - v) * ((v + 2) / 2) ^ 2 := by
    unfold momentFactorOne
    field_simp [hd.ne']
    ring
  calc
    _ = u * amplitude v * (2 * ((v + 2) / 2) * momentFactorOne v) := by
      unfold centeredOne momentOne
      change -2 * (u * (v + 2) / 2) * -(amplitude v * momentFactorOne v) = _
      ring
    _ = _ := by
      rw [hm, ← hu₂]
      change _ = u * amplitude v * (1 - (u * (v + 2) / 2) ^ 2)
      ring

private lemma momentTwo_identity {u : ℝ} (hu : u ∈ parameterDomain) :
    -2 * centeredTwo u * momentTwo u =
      u * amplitude (gap u) * (1 - centeredTwo u ^ 2) := by
  let v := gap u
  let p := (v ^ 2 + 4 * v + 8) / 8
  have hv : 0 ≤ v := (gap_bounds hu).1
  have hd : 0 < v ^ 2 + 4 * v + 8 := by positivity
  have hu₂ : u ^ 2 = 1 - v := by dsimp [v, gap]; ring
  have hm : 2 * p * momentFactorTwo v = 1 - (1 - v) * p ^ 2 := by
    unfold p momentFactorTwo
    field_simp [hd.ne']
    ring
  calc
    _ = u * amplitude v * (2 * p * momentFactorTwo v) := by
      change -2 * (u * (v ^ 2 + 4 * v + 8) / 8) * -(amplitude v * momentFactorTwo v) = _
      unfold p
      ring
    _ = _ := by
      rw [hm, ← hu₂]
      change _ = u * amplitude v * (1 - (u * (v ^ 2 + 4 * v + 8) / 8) ^ 2)
      unfold p
      ring

private lemma integral_of_derivative {f f' : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ parameterDomain) (hb : b ∈ parameterDomain) (hab : a ≤ b)
    (hd : ∀ t ∈ parameterDomain, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' parameterDomain) :
    (∫ t in a..b, f' t) = f b - f a := by
  have hsub : uIcc a b ⊆ parameterDomain := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha.1 hb.2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub ht))
    ((hc.mono hsub).intervalIntegrable)

private lemma regression_eq (P : ParentDensity) (h M : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt h (P.weight t) t)
    (hM : ∀ t ∈ parameterDomain, HasDerivAt M (coordinateValue t * P.weight t) t)
    (hl : h (-1) = -1) (hr : h 1 = 1) (hMl : M (-1) = 0) (hMr : M 1 = 0)
    {u : ℝ} (hu : u ∈ parameterInterior)
    (hm : -2 * h u * M u = u * amplitude (gap u) * (1 - h u ^ 2)) :
    medianRegression coordinate P u = (coordinateValue u + u * amplitude (gap u)) / 3 := by
  have hu' : u ∈ parameterDomain := Ioo_subset_Icc_self hu
  have left_mem : (-1 : ℝ) ∈ parameterDomain := by constructor <;> norm_num
  have right_mem : (1 : ℝ) ∈ parameterDomain := by constructor <;> norm_num
  have hmono : StrictMonoOn h parameterDomain := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t).deriv]
      exact P.positive t ht
  have hlo : 0 < h u + 1 := by
    have hlt := hmono left_mem hu' hu.1
    rw [hl] at hlt
    linarith
  have hhi : 0 < 1 - h u := by
    have hlt := hmono hu' right_mem hu.2
    rwa [hr, ← sub_pos] at hlt
  have hweight : ∀ t ∈ parameterDomain, HasDerivAt h (P.weight t) t := fun t _ => hd t
  have hc : ContinuousOn (fun t => coordinateValue t * P.weight t) parameterDomain :=
    coordinate.continuous.mul P.continuous
  have lowerMass : (∫ t in (-1 : ℝ)..u, P.weight t) = h u + 1 := by
    rw [integral_of_derivative left_mem hu' hu.1.le hweight P.continuous, hl, sub_neg_eq_add]
  have upperMass : (∫ t in u..(1 : ℝ), P.weight t) = 1 - h u := by
    rw [integral_of_derivative hu' right_mem hu.2.le hweight P.continuous, hr]
  have lowerMoment : (∫ t in (-1 : ℝ)..u, coordinateValue t * P.weight t) = M u := by
    rw [integral_of_derivative left_mem hu' hu.1.le hM hc, hMl, sub_zero]
  have upperMoment : (∫ t in u..(1 : ℝ), coordinateValue t * P.weight t) = -M u := by
    rw [integral_of_derivative hu' right_mem hu.2.le hM hc, hMr, zero_sub]
  have hsum : M u / (h u + 1) + -M u / (1 - h u) = u * amplitude (gap u) := by
    calc
      _ = (-2 * h u * M u) / ((h u + 1) * (1 - h u)) := by
        field_simp [hlo.ne', hhi.ne']
        ring
      _ = _ := by
        apply (div_eq_iff (mul_ne_zero hlo.ne' hhi.ne')).mpr
        rw [hm, show (h u + 1) * (1 - h u) = 1 - h u ^ 2 by ring]
  unfold medianRegression
  change (coordinateValue u +
    (∫ t in (-1 : ℝ)..u, coordinateValue t * P.weight t) / (∫ t in (-1 : ℝ)..u, P.weight t) +
    (∫ t in u..(1 : ℝ), coordinateValue t * P.weight t) / (∫ t in u..(1 : ℝ), P.weight t)) / 3 = _
  rw [lowerMass, upperMass, lowerMoment, upperMoment, add_assoc, hsum]

private lemma regression_one {u : ℝ} (hu : u ∈ parameterInterior) :
    medianRegression coordinate parentOne u = (coordinateValue u + u * amplitude (gap u)) / 3 :=
  regression_eq parentOne centeredOne momentOne centeredOne_deriv (fun _ => momentOne_deriv)
    (by norm_num [centeredOne, gap]) (by norm_num [centeredOne, gap])
    (by norm_num [momentOne, momentFactorOne, gap]) (by norm_num [momentOne, momentFactorOne, gap])
    hu (momentOne_identity (Ioo_subset_Icc_self hu))

private lemma regression_two {u : ℝ} (hu : u ∈ parameterInterior) :
    medianRegression coordinate parentTwo u = (coordinateValue u + u * amplitude (gap u)) / 3 :=
  regression_eq parentTwo centeredTwo momentTwo centeredTwo_deriv (fun _ => momentTwo_deriv)
    (by norm_num [centeredTwo, gap]) (by norm_num [centeredTwo, gap])
    (by norm_num [momentTwo, momentFactorTwo, gap]) (by norm_num [momentTwo, momentFactorTwo, gap])
    hu (momentTwo_identity (Ioo_subset_Icc_self hu))

end

end OMA.S_arxiv_1903_08047

open OMA.S_arxiv_1903_08047 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_08047.main) := by
  intro identifies
  have hequal := identifies coordinate parentOne parentTwo
    (fun _ hu => (regression_one hu).trans (regression_two hu).symm)
    (1 / 2 : ℝ) (by constructor <;> norm_num)
  change (∫ u in (-1 : ℝ)..(1 / 2), weightOne u) / 2 =
    (∫ u in (-1 : ℝ)..(1 / 2), weightTwo u) / 2 at hequal
  rw [integral_weightOne, integral_weightTwo] at hequal
  norm_num [centeredOne, centeredTwo, gap] at hequal
