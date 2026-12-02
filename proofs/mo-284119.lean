import OMAStatements.S_mo_284119

open OMA.S_mo_284119
open Real Set MeasureTheory Matrix
open scoped ENNReal

open TetraAreas

private lemma length_eq_of_sq {v : Point} {t : ℝ} (ht : 0 ≤ t)
    (h : v ⬝ᵥ v = t^2) : length v = t := by
  unfold length
  rw [h, Real.sqrt_sq ht]

private lemma length_eq_norm (u : Point) :
    length u = ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm u‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [length, dotProduct, Real.norm_eq_abs, pow_two]

private lemma length_add (x y : Point) : length (x + y) ≤ length x + length y := by
  simpa only [length_eq_norm, map_add] using
    norm_add_le ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm y)

private lemma length_add_strict (x y : Point) (z : Point)
    (hx : x ⬝ᵥ z ≠ 0) (hy : y ⬝ᵥ z = 0) (hy0 : y ≠ 0) :
    length (x + y) < length x + length y := by
  apply lt_of_le_of_ne (length_add x y)
  intro he
  simp only [length_eq_norm, map_add] at he
  have h := norm_add_eq_iff_real.mp he
  have he' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
    (EuclideanSpace.equiv (Fin 3) ℝ v) ⬝ᵥ z) h
  simp only [map_smul] at he'
  change (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm y‖ • x) ⬝ᵥ z =
    (‖(EuclideanSpace.equiv (Fin 3) ℝ).symm x‖ • y) ⬝ᵥ z at he'
  simp only [smul_dotProduct, smul_eq_mul, hy, mul_zero] at he'
  rcases mul_eq_zero.mp he' with h0 | h0
  · exact hy0 (by simpa using congrArg (EuclideanSpace.equiv (Fin 3) ℝ) (norm_eq_zero.mp h0))
  · exact hx h0

private lemma cross_sub_sub (u v w : Point) :
    (v-u) ⨯₃ (w-u) = v ⨯₃ w + w ⨯₃ u + u ⨯₃ v := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.sub_apply, Pi.add_apply] <;> ring

private lemma length_neg (x : Point) : length (-x) = length x := by
  simp [length_eq_norm]

private lemma tetra_forward {a b c d : ℝ} (h : Realizes a b c d) :
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c := by
  obtain ⟨u,v,w,hu,hA,hB,hC,hD⟩ := h
  let x := v ⨯₃ w
  let y := w ⨯₃ u
  let z := u ⨯₃ v
  let s := x+y+z
  simp only [faceArea, sub_zero, cross_sub_sub] at hA hB hC hD
  change length x / 2 = a at hA
  change length y / 2 = b at hB
  change length z / 2 = c at hC
  change length s / 2 = d at hD
  have hx : x ⬝ᵥ u ≠ 0 := by simpa [x, dotProduct_comm] using hu
  have hy : y ⬝ᵥ v ≠ 0 := by
    rw [dotProduct_comm]
    exact (triple_product_permutation u v w) ▸ hu
  have hz : z ⬝ᵥ w ≠ 0 := by
    rw [dotProduct_comm, ← triple_product_permutation v w u, ← triple_product_permutation u v w]
    exact hu
  have hyx : y ⬝ᵥ u = 0 := by simp [y, dotProduct_comm y u, dot_cross_self]
  have hzx : z ⬝ᵥ u = 0 := by simp [z, dotProduct_comm z u, dot_self_cross]
  have hzy : z ⬝ᵥ v = 0 := by simp [z, dotProduct_comm z v, dot_cross_self]
  have pos (p q : Point) (h : p ⬝ᵥ q ≠ 0) : 0 < length p := by
    rw [length_eq_norm, norm_pos_iff]
    intro hp
    apply h
    have hp' := congrArg (EuclideanSpace.equiv (Fin 3) ℝ) hp
    simp [show p = 0 by simpa using hp']
  have hs : s ⬝ᵥ u ≠ 0 := by simpa [s, add_dotProduct, hyx, hzx] using hx
  have nzero (p q : Point) (h : p ⬝ᵥ q ≠ 0) : p ≠ 0 := by
    intro hp
    simp [hp] at h
  have hsx := length_add_strict y z v hy hzy (nzero z w hz)
  have hsy := length_add_strict x z u hx hzx (nzero z w hz)
  have hsz := length_add_strict x y u hx hyx (nzero y v hy)
  have h1 := length_add (-(y+z)) s
  have h2 := length_add (-(x+z)) s
  have h3 := length_add (-(x+y)) s
  have h4 := length_add (x+y) z
  rw [show -(y+z)+s = x by dsimp [s]; abel, length_neg] at h1
  rw [show -(x+z)+s = y by dsimp [s]; abel, length_neg] at h2
  rw [show -(x+y)+s = z by dsimp [s]; abel, length_neg] at h3
  change length s ≤ _ at h4
  exact ⟨by linarith [pos x u hx], by linarith [pos y v hy],
    by linarith [pos z w hz], by linarith [pos s u hs], by linarith,
    by linarith, by linarith, by linarith⟩

private lemma cross_cofactor (x y z : Point) :
    (z ⨯₃ x) ⨯₃ (x ⨯₃ y) = (x ⬝ᵥ (y ⨯₃ z)) • x := by
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (z ⨯₃ x) y,
    ← triple_product_permutation x y z, dot_cross_self, zero_smul, sub_zero]

-- The cofactor operation inverts the passage from edges to oriented face vectors.
private lemma realize_cofactors {x y z : Point} (h : 0 < x ⬝ᵥ (y ⨯₃ z)) :
    Realizes (length x / 2) (length y / 2) (length z / 2) (length (x+y+z) / 2) := by
  let k := √(x ⬝ᵥ (y ⨯₃ z))
  have hk : 0 < k := Real.sqrt_pos.2 h
  have hk2 : k^2 = x ⬝ᵥ (y ⨯₃ z) := Real.sq_sqrt h.le
  let u : Point := k⁻¹ • (y ⨯₃ z)
  let v : Point := k⁻¹ • (z ⨯₃ x)
  let w : Point := k⁻¹ • (x ⨯₃ y)
  have aux (p q r : Point) (hp : p ⬝ᵥ (q ⨯₃ r) = k^2) :
      (k⁻¹ • (r ⨯₃ p)) ⨯₃ (k⁻¹ • (p ⨯₃ q)) = p := by
    have hsm (a b : Point) : (k⁻¹ • a) ⨯₃ b = k⁻¹ • (a ⨯₃ b) := by
      rw [map_smul, LinearMap.smul_apply]
    rw [hsm, map_smul, cross_cofactor, hp, smul_smul, smul_smul]
    have : k⁻¹ * k⁻¹ * k^2 = 1 := by field_simp
    rw [this, one_smul]
  have hx : v ⨯₃ w = x := aux x y z hk2.symm
  have hy : w ⨯₃ u = y := aux y z x (by rw [← triple_product_permutation x y z, hk2])
  have hz : u ⨯₃ v = z := aux z x y (by rw [← triple_product_permutation y z x,
    ← triple_product_permutation x y z, hk2])
  refine ⟨u,v,w,?_,?_,?_,?_,?_⟩
  · rw [hx, show u = k⁻¹ • (y ⨯₃ z) from rfl, smul_dotProduct, smul_eq_mul,
      dotProduct_comm _ x, ← hk2]
    exact mul_ne_zero (inv_ne_zero hk.ne') (pow_ne_zero _ hk.ne')
  all_goals simp only [faceArea, sub_zero, cross_sub_sub, hx, hy, hz]

private lemma planar_coordinates (A B e : ℝ) (he : 0 < e)
    (hab : |A-B| < e) (hs : e < A+B) (ha : 0 < A) (hb : 0 < B) :
    ∃ p q : ℝ, 0 < q ∧ p^2+q^2 = A^2 ∧ (e-p)^2+q^2 = B^2 := by
  let p := (e^2+A^2-B^2)/(2*e)
  have hp : 2*e*p = e^2+A^2-B^2 := by dsimp [p]; field_simp
  obtain ⟨hl, hr⟩ := abs_lt.mp hab
  have hp1 : p < A := by
    have he2 : 0 < (2:ℝ)*e := by positivity
    apply (mul_lt_mul_iff_right₀ he2).mp
    rw [hp]
    nlinarith [mul_pos (show 0 < A+B-e by linarith) (show 0 < e+B-A by linarith)]
  have hp2 : -A < p := by
    have he2 : 0 < (2:ℝ)*e := by positivity
    apply (mul_lt_mul_iff_right₀ he2).mp
    rw [hp]
    nlinarith [mul_pos (show 0 < e+A-B by linarith) (show 0 < e+A+B by positivity)]
  have hq : 0 < A^2-p^2 := by
    nlinarith [mul_pos (show 0 < A-p by linarith) (show 0 < A+p by linarith)]
  exact ⟨p, √(A^2-p^2), Real.sqrt_pos.2 hq,
    by nlinarith [Real.sq_sqrt hq.le], by nlinarith [Real.sq_sqrt hq.le]⟩

private lemma tetra_reverse {a b c d : ℝ}
    (h : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c) :
    Realizes a b c d := by
  obtain ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩ := h
  -- A common diagonal joins two triangles in perpendicular planes.
  let L := max |2*a-2*b| |2*c-2*d|
  let H := min (2*a+2*b) (2*c+2*d)
  have hLH : L < H := by
    dsimp [L,H]
    simp only [max_lt_iff, lt_min_iff, abs_lt]
    constructor <;> constructor <;> constructor <;> linarith
  let e := (L+H)/2
  have heL : L < e := by dsimp [e]; linarith
  have heH : e < H := by dsimp [e]; linarith
  have hl1 : |2*a-2*b| < e := lt_of_le_of_lt (le_max_left ..) heL
  have hl2 : |2*c-2*d| < e := lt_of_le_of_lt (le_max_right ..) heL
  have he : 0 < e := (abs_nonneg _).trans_lt hl1
  obtain ⟨p,q,hq,hp1,hp2⟩ := planar_coordinates (2*a) (2*b) e he hl1
    (heH.trans_le (min_le_left ..)) (by positivity) (by positivity)
  obtain ⟨t,j,hj,ht1,ht2⟩ := planar_coordinates (2*c) (2*d) e he hl2
    (heH.trans_le (min_le_right ..)) (by positivity) (by positivity)
  let x : Point := ![p,q,0]
  let y : Point := ![e-p,-q,0]
  let z : Point := ![-t,0,-j]
  have hxyz : x ⬝ᵥ (y ⨯₃ z) = q*j*e := by
    simp [x,y,z,cross_apply]
    ring
  have hs : x+y+z = ![e-t,0,-j] := by
    ext i
    fin_cases i <;> simp [x,y,z,Pi.add_apply]
    ring
  have hx : length x = 2*a := length_eq_of_sq (by positivity) (by simpa [x, vec3_dotProduct, pow_two] using hp1)
  have hy : length y = 2*b := length_eq_of_sq (by positivity) (by simpa [y, vec3_dotProduct, pow_two] using hp2)
  have hz : length z = 2*c := length_eq_of_sq (by positivity) (by simpa [z, vec3_dotProduct, pow_two] using ht1)
  have hw : length (x+y+z) = 2*d := length_eq_of_sq (by positivity) (by simpa [hs, vec3_dotProduct, pow_two] using ht2)
  have ht := realize_cofactors (x := x) (y := y) (z := z) (by rw [hxyz]; positivity)
  rw [hx, hy, hz, hw] at ht
  convert ht using 1 <;> ring

private lemma tetra_characterization (a b c d : ℝ) :
    Realizes a b c d ↔ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c :=
  ⟨tetra_forward, tetra_reverse⟩

open DiskCDF DiskWedge DiskOtherPieces DiskAnswer

-- The positive root of the disk boundary equation along a ray.
private noncomputable def rayEnd (r x : ℝ) : ℝ :=
  r*cos x + √(1-(r*sin x)^2)

private lemma radial_sqrt_gt {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    |r*cos x| < √(1-(r*sin x)^2) := by
  have h : r^2 < 1 := by nlinarith [mul_pos (show 0 < 1-r by linarith) (show 0 < 1+r by linarith)]
  apply (Real.lt_sqrt (abs_nonneg _)).2
  rw [sq_abs]
  nlinarith [congrArg (fun y : ℝ => r^2*y) (sin_sq_add_cos_sq x)]

private lemma rayEnd_pos {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    0 < rayEnd r x := by
  have := (abs_lt.mp (radial_sqrt_gt (x := x) hr hr')).1
  unfold rayEnd
  linarith

private lemma mul_sin_mem {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    |r*sin x| < 1 := by
  rw [abs_mul, abs_of_nonneg hr]
  exact (mul_le_of_le_one_right hr (abs_sin_le_one x)).trans_lt hr'

private lemma hasDerivAt_cap {v : ℝ} (hv : |v| < 1) :
    HasDerivAt cap (√(1-v^2)) v := by
  obtain ⟨hv1,hv2⟩ := abs_lt.mp hv
  have ht : 0 < 1-v^2 := by
    nlinarith [mul_pos (show 0 < 1-v by linarith) (show 0 < 1+v by linarith)]
  have hs := Real.sqrt_pos.2 ht
  have hd := (((hasDerivAt_id v).mul
    (((hasDerivAt_id v).pow 2).const_sub 1 |>.sqrt ht.ne')).add
      (Real.hasDerivAt_arcsin hv1.ne' hv2.ne)).div_const 2
  convert hd using 1 <;> try rfl
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

private lemma F_zero (r : ℝ) : F r 0 = 0 := by simp [F, cap]
private lemma F_pi (r : ℝ) : F r π = π/2 := by simp [F, cap]
private lemma F_radius_zero (x : ℝ) : F 0 x = x/2 := by simp [F, cap]

private lemma hasDerivAt_F_angle {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    HasDerivAt (F r) (rayEnd r x ^ 2 / 2) x := by
  have hd := (((hasDerivAt_id x).div_const 2).add
    (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).const_mul (r^2) |>.div_const 2)).add
    ((hasDerivAt_cap (mul_sin_mem (x := x) hr hr')).comp x
      ((hasDerivAt_sin x).const_mul r))
  convert hd using 1 <;> try rfl
  unfold rayEnd
  have ht : 0 ≤ 1-(r*sin x)^2 := by
    obtain ⟨hl,hh⟩ := abs_lt.1 (mul_sin_mem (x := x) hr hr')
    nlinarith [mul_pos (show 0 < 1-r*sin x by linarith) (show 0 < 1+r*sin x by linarith)]
  nlinarith [Real.sq_sqrt ht, congrArg (fun y : ℝ => r^2*y) (sin_sq_add_cos_sq x)]

private lemma hasDerivAt_F_radius {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    HasDerivAt (fun s => F s x) (sin x * rayEnd r x) r := by
  have hd := ((hasDerivAt_const r (x/2)).add
    ((((hasDerivAt_id r).pow 2).mul_const (sin x*cos x)).div_const 2)).add
    ((hasDerivAt_cap (mul_sin_mem (x := x) hr hr')).comp r
      ((hasDerivAt_id r).mul_const (sin x)))
  convert hd using 1 <;> try rfl
  unfold rayEnd
  simp only [id_eq]
  ring

private lemma F_angle_mono {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : StrictMono (F r) := by
  intro x y hxy
  apply strictMonoOn_of_deriv_pos (D := Icc x y) (convex_Icc x y) _ _ (left_mem_Icc.mpr hxy.le)
    (right_mem_Icc.mpr hxy.le) hxy
  · exact fun z _ => (hasDerivAt_F_angle hr hr' z).continuousAt.continuousWithinAt
  · intro z _
    rw [(hasDerivAt_F_angle hr hr' z).deriv]
    exact div_pos (sq_pos_of_pos (rayEnd_pos hr hr')) (by norm_num)

private lemma F_radius_mono {x r s : ℝ} (hx : 0 < x) (hx' : x < π)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < 1) : F r x < F s x := by
  apply strictMonoOn_of_deriv_pos (D := Icc r s) (convex_Icc r s) _ _
    (left_mem_Icc.mpr hrs.le) (right_mem_Icc.mpr hrs.le) hrs
  · intro z hz
    exact (hasDerivAt_F_radius (hr.trans hz.1) (hz.2.trans_lt hs) x).continuousAt.continuousWithinAt
  · intro z hz
    have hz' : z ∈ Icc r s := interior_subset hz
    rw [(hasDerivAt_F_radius (hr.trans hz'.1) (hz'.2.trans_lt hs) x).deriv]
    exact mul_pos (sin_pos_of_pos_of_lt_pi hx hx') (rayEnd_pos (hr.trans hz'.1) (hz'.2.trans_lt hs))

private lemma F_angle_le {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx : 0 < x) (hx' : x < π) :
    x/2 ≤ F r x := by
  rcases hr.eq_or_lt with h | h
  · simp [← h, F_radius_zero]
  · rw [← F_radius_zero x]
    exact (F_radius_mono hx hx' le_rfl h hr').le

private lemma F_reflect {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hx' : x ≤ π) :
    π/2 ≤ F r x + F r (π-x) := by
  have hs : 0 ≤ r*sin x := mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi hx hx')
  have hc : 0 ≤ cap (r*sin x) := by
    unfold cap
    have := arcsin_nonneg.mpr hs
    positivity
  simp only [F, sin_pi_sub, cos_pi_sub]
  linarith


private lemma radial_lintegral {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ z in Ioc (0:ℝ) t, ENNReal.ofReal z = ENNReal.ofReal (t^2/2) := by
  -- adapted from `Erdos634.SectorArea.lintegral_id_Ioo` in erdos-634.R1.H3.R1.H4.R1.H4.lean
  have hi : IntegrableOn (fun z : ℝ => z) (Ioc 0 t) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) t)] fun z : ℝ => z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz using hz.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le ht, integral_id]
  ring_nf

private def polarRegion (s : Set ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ s ∧ p.1 ∈ Ioc 0 (h p.2)}

private lemma polarRegion_meas {s : Set ℝ} (hs : MeasurableSet s) {h : ℝ → ℝ}
    (hh : Measurable h) : MeasurableSet (polarRegion s h) :=
  (hs.preimage measurable_snd).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (hh.comp measurable_snd)))

private lemma polarRegion_sub {s : Set ℝ} (hs : s ⊆ Ioo (-π) π) (h : ℝ → ℝ) :
    polarRegion s h ⊆ polarCoord.target := fun _ hp => ⟨hp.2.1, hs hp.1⟩

private lemma polarRegion_integral {s : Set ℝ} (hs : MeasurableSet s)
    {h : ℝ → ℝ} (hh : Measurable h) (hn : ∀ x ∈ s, 0 ≤ h x) :
    ∫⁻ p in polarRegion s h, ENNReal.ofReal p.1 =
      ∫⁻ x in s, ENNReal.ofReal (h x ^ 2 / 2) := by
  rw [← lintegral_indicator (polarRegion_meas hs hh), Measure.volume_eq_prod,
    lintegral_prod_symm _ ((measurable_fst.ennreal_ofReal.indicator
      (polarRegion_meas hs hh)).aemeasurable), ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, ← radial_lintegral (hn x hx), ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioc 0 (h x)
    · rw [indicator_of_mem hy, indicator_of_mem (show (y,x) ∈ polarRegion s h from ⟨hx,hy⟩)]
    · rw [indicator_of_notMem hy, indicator_of_notMem
        (show (y,x) ∉ polarRegion s h from fun hp => hy hp.2)]
  · rw [indicator_of_notMem hx]
    simp [show ∀ y : ℝ, (y,x) ∉ polarRegion s h from fun y hy => hx hy.1]

private lemma polar_image_volume {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioo (-π) π)
    {h : ℝ → ℝ} (hh : Measurable h) (hn : ∀ x ∈ s, 0 ≤ h x) (c : ℝ × ℝ) :
    volume ((fun p => polarCoord.symm p - c) '' polarRegion s h) =
      ∫⁻ x in s, ENNReal.ofReal (h x ^ 2 / 2) := by
  have hinj : InjOn (fun p => polarCoord.symm p - c) (polarRegion s h) := by
    intro x hx y hy he
    apply polarCoord.symm.injOn (polarRegion_sub hsub h hx) (polarRegion_sub hsub h hy)
    exact sub_left_inj.mp he
  rw [← setLIntegral_one, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (polarRegion_meas hs hh) (fun p _ => ((hasFDerivAt_polarCoord_symm p).sub_const c).hasFDerivWithinAt)
    hinj]
  simp only [det_fderivPolarCoordSymm, mul_one]
  rw [← polarRegion_integral hs hh hn]
  exact setLIntegral_congr_fun (polarRegion_meas hs hh) fun p hp => by rw [abs_of_pos hp.2.1]

private lemma polar_sq (ρ x : ℝ) :
    (ρ*cos x)^2+(ρ*sin x)^2 = ρ^2 := by
  calc
    _ = ρ^2*(sin x^2+cos x^2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

private lemma rayEnd_iff {r ρ x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hρ : 0 < ρ) :
    (ρ*cos x-r)^2+(ρ*sin x)^2 ≤ 1 ↔ ρ ≤ rayEnd r x := by
  have h := radial_sqrt_gt (x := x) hr hr'
  have hs := (abs_nonneg _).trans_lt h
  have hsq : (√(1-(r*sin x)^2))^2 = 1-(r*sin x)^2 := by
    apply Real.sq_sqrt
    exact (Real.sqrt_pos.mp hs).le
  have hp : 0 < ρ-r*cos x+√(1-(r*sin x)^2) := by linarith [(abs_lt.mp h).2]
  have he : (ρ*cos x-r)^2+(ρ*sin x)^2-1 =
      (ρ-r*cos x-√(1-(r*sin x)^2))*(ρ-r*cos x+√(1-(r*sin x)^2)) := by
    nlinarith [polar_sq ρ x, congrArg (fun y : ℝ => r^2*y) (sin_sq_add_cos_sq x)]
  constructor
  · intro hd
    have hle : (ρ-r*cos x-√(1-(r*sin x)^2))*(ρ-r*cos x+√(1-(r*sin x)^2)) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_left hle hp
    unfold rayEnd
    linarith
  · intro hd
    have hn : ρ-r*cos x-√(1-(r*sin x)^2) ≤ 0 := by unfold rayEnd at hd; linarith
    have := mul_nonpos_of_nonpos_of_nonneg hn hp.le
    linarith

private lemma wedge_image {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    wedge r x = (fun p => polarCoord.symm p - (r,0)) '' polarRegion (Ioo 0 x) (rayEnd r) := by
  ext z
  constructor
  · rintro ⟨hd, ρ, hρ, u, hu, rfl⟩
    exact ⟨(ρ,u), ⟨hu,hρ,(rayEnd_iff hr hr' hρ).mp hd⟩, by simp [polarCoord_symm_apply]⟩
  · rintro ⟨⟨ρ,u⟩, ⟨hu,hρ,he⟩, rfl⟩
    have hd := (rayEnd_iff hr hr' hρ).mpr he
    exact ⟨by simpa [polarCoord_symm_apply] using hd, ρ, hρ, u, hu, by simp [polarCoord_symm_apply]⟩

private lemma wedge_volume {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    volume (wedge r x) = ENNReal.ofReal (F r x) := by
  have hc : Continuous (rayEnd r) := by unfold rayEnd; fun_prop
  rw [wedge_image hr hr', polar_image_volume measurableSet_Ioo
    (fun _ hu => ⟨by linarith [hu.1, pi_pos], hu.2.trans_le hx'⟩) hc.measurable
    (fun _ _ => (rayEnd_pos hr hr').le)]
  have hi : Continuous (fun t => rayEnd r t ^ 2 / 2) := by fun_prop
  have hi' : IntegrableOn (fun t => rayEnd r t ^ 2 / 2) (Ioo 0 x) :=
    hi.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall fun _ => by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_F_angle hr hr' t)
      (hi.intervalIntegrable ..), F_zero, sub_zero]

private lemma wedge_meas {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx' : x ≤ π) :
    MeasurableSet (wedge r x) := by
  have hc : Continuous (rayEnd r) := by unfold rayEnd; fun_prop
  rw [wedge_image hr hr']
  change MeasurableSet ((fun p => (Homeomorph.addRight (-(r,0) : ℝ × ℝ)) (polarCoord.symm p)) ''
    polarRegion (Ioo 0 x) (rayEnd r))
  rw [← image_image]
  apply (Homeomorph.addRight (-(r,0) : ℝ × ℝ)).measurableEmbedding.measurableSet_image'
  have hsub : Ioo (0:ℝ) x ⊆ Ioo (-π) π := fun _ hu =>
    ⟨by linarith [hu.1, pi_pos], hu.2.trans_le hx'⟩
  rw [show polarCoord.symm '' polarRegion (Ioo 0 x) (rayEnd r) =
      polarCoord.source ∩ polarCoord ⁻¹' polarRegion (Ioo 0 x) (rayEnd r) from
    polarCoord.symm_image_eq_source_inter_preimage (polarRegion_sub hsub _)]
  exact polarCoord.open_source.measurableSet.inter
    ((polarRegion_meas measurableSet_Ioo hc.measurable).preimage
      ((by fun_prop : Measurable (fun q : ℝ × ℝ => √(q.1^2+q.2^2))).prodMk
        (Complex.measurable_arg.comp Complex.measurableEquivRealProd.symm.measurable)))


private lemma radius_cont : Continuous DiskRadialLaw.radius := by
  unfold DiskRadialLaw.radius
  fun_prop

private lemma disk_meas (r : ℝ) : MeasurableSet (DiskRadialLaw.disk r) :=
  measurableSet_Iic.preimage radius_cont.measurable

private lemma disk_volume (r : ℝ) :
    volume (DiskRadialLaw.disk r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal π := by
  let e := Complex.measurableEquivRealProd.symm
  have he := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hset : DiskRadialLaw.disk r = e ⁻¹' Metric.closedBall (0 : ℂ) r := by
    ext z
    simp [DiskRadialLaw.disk, DiskRadialLaw.radius, e, Metric.mem_closedBall, dist_zero_right,
      Complex.norm_def, Complex.normSq_apply, pow_two]
  rw [hset, he.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
  simpa using InnerProductSpace.volume_closedBall_of_dim_even (k := 1)
    (by simp [Complex.finrank_real_complex]) (0:ℂ) r

private lemma unit_disk_eq : DiskOtherPieces.disk = DiskRadialLaw.disk 1 := by
  ext z
  change z.1^2+z.2^2 ≤ 1 ↔ √(z.1^2+z.2^2) ≤ 1
  rw [Real.sqrt_le_iff]
  norm_num

private lemma disk_finite : volume DiskOtherPieces.disk ≠ ∞ := by
  rw [unit_disk_eq, disk_volume]
  finiteness

private lemma disk_area : volume.real DiskOtherPieces.disk = π := by
  rw [measureReal_def, unit_disk_eq, disk_volume]
  simp [ENNReal.toReal_ofReal pi_nonneg]

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioo 0 1)

private instance : IsFiniteMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure, Real.volume_Ioo]

private instance : IsFiniteMeasure DiskRadialLaw.areaLaw := by
  constructor
  simp [DiskRadialLaw.areaLaw, disk_volume, ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.2 pi_pos)) ENNReal.ofReal_ne_top]

private lemma disk_radial : Measure.map DiskRadialLaw.radius DiskRadialLaw.areaLaw =
    Measure.map Real.sqrt unitIntervalMeasure := by
  let : IsFiniteMeasure (Measure.map DiskRadialLaw.radius DiskRadialLaw.areaLaw) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply radius_cont.measurable measurableSet_Iic,
    Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic]
  change DiskRadialLaw.areaLaw (DiskRadialLaw.disk t) = _
  rw [DiskRadialLaw.areaLaw, Measure.smul_apply, Measure.restrict_apply (disk_meas t)]
  have hd : DiskRadialLaw.disk t ∩ DiskRadialLaw.disk 1 = DiskRadialLaw.disk (min t 1) := by
    ext z
    change (_ ≤ t ∧ _ ≤ (1:ℝ)) ↔ DiskRadialLaw.radius z ≤ min t 1
    exact le_min_iff.symm
  rw [hd, disk_volume]
  rw [smul_eq_mul, ← mul_assoc, mul_comm ((ENNReal.ofReal π)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.2 pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  unfold unitIntervalMeasure
  rw [restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply (measurableSet_Iic.preimage Real.continuous_sqrt.measurable)]
  by_cases ht : 0 ≤ t
  · have hset : Real.sqrt ⁻¹' Iic t ∩ Ioc 0 1 = Ioc 0 ((min t 1)^2) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, Real.sqrt_le_iff, ht, true_and]
      by_cases ht1 : t ≤ 1
      · rw [min_eq_left ht1]
        have hsq : t^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)]
        exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hsq⟩⟩
      · rw [min_eq_right (le_of_not_ge ht1), one_pow]
        have hsq : 1 ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ t+1 by linarith)]
        exact ⟨And.right, fun h => ⟨h.2.trans hsq,h⟩⟩
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.ofReal_pow (le_min ht zero_le_one)]
  · have hset : Real.sqrt ⁻¹' Iic t ∩ Ioc 0 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ht ((Real.sqrt_nonneg x).trans hx.1)
    rw [hset, measure_empty, min_eq_left (by linarith [lt_of_not_ge ht]),
      ENNReal.ofReal_of_nonpos (le_of_not_ge ht)]
    simp

private lemma shifted_directions (shift : ℝ×ℝ → UnitAddCircle) (hshift : Measurable shift) :
    MeasurePreserving (fun z : (ℝ×ℝ) × ℝ × ℝ =>
      (DiskRadialLaw.radius z.1, shift z.1+(z.2.1 : UnitAddCircle), shift z.1+(z.2.2 : UnitAddCircle)))
      (DiskRadialLaw.areaLaw.prod (unitIntervalMeasure.prod unitIntervalMeasure))
      ((Measure.map Real.sqrt unitIntervalMeasure).prod (volume.prod volume)) := by
  have hrad : MeasurePreserving DiskRadialLaw.radius DiskRadialLaw.areaLaw
      (Measure.map Real.sqrt unitIntervalMeasure) := ⟨radius_cont.measurable,disk_radial⟩
  have hquot : MeasurePreserving ((↑) : ℝ → UnitAddCircle) unitIntervalMeasure volume := by
    unfold unitIntervalMeasure
    rw [restrict_Ioo_eq_restrict_Ioc]
    simpa using UnitAddCircle.measurePreserving_mk 0
  refine hrad.skew_product (g := fun (z : ℝ × ℝ) (p : ℝ × ℝ) =>
    (shift z+(p.1 : UnitAddCircle), shift z+(p.2 : UnitAddCircle))) ?_ ?_
  · exact ((hshift.comp measurable_fst).add (hquot.measurable.comp measurable_snd.fst)).prodMk
      ((hshift.comp measurable_fst).add (hquot.measurable.comp measurable_snd.snd))
  · apply Filter.Eventually.of_forall
    intro z
    have hm := (measurePreserving_add_left (volume : Measure UnitAddCircle) (shift z)).comp hquot
    exact (hm.prod hm).map_eq


private def reflectPlane (z : ℝ × ℝ) : ℝ × ℝ := (z.1,-z.2)

private lemma reflect_preserving : MeasurePreserving reflectPlane volume volume := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)

private lemma wedge_subset_disk (r x : ℝ) : wedge r x ⊆ DiskOtherPieces.disk :=
  fun _ h => h.1

private lemma reflect_subset_disk (r x : ℝ) : reflectedWedge r x ⊆ DiskOtherPieces.disk := by
  intro z hz
  have h := (show reflectPlane z ∈ wedge r x from hz).1
  simpa [reflectPlane, DiskOtherPieces.disk] using h

private lemma wedge_subset_wedge (r : ℝ) {x y : ℝ} (h : x ≤ y) :
    wedge r x ⊆ wedge r y := by
  rintro z ⟨hd,ρ,hρ,u,hu,hz⟩
  exact ⟨hd,ρ,hρ,u,⟨hu.1,hu.2.trans_le h⟩,hz⟩

private lemma center_subset_disk (r : ℝ) : centerRay r ⊆ DiskOtherPieces.disk := by
  rintro z ⟨h,_,h'⟩
  simpa [DiskOtherPieces.disk, h] using h'

private lemma inward_subset_disk (r a b : ℝ) : inwardWedge r a b ⊆ DiskOtherPieces.disk :=
  union_subset (union_subset (wedge_subset_disk ..) (reflect_subset_disk ..)) (center_subset_disk _)

private lemma center_meas (r : ℝ) : MeasurableSet (centerRay r) :=
  (measurableSet_eq_fun measurable_snd measurable_const).inter
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (measurable_fst.pow_const _) measurable_const))

private lemma center_null (r : ℝ) : volume (centerRay r) = 0 := by
  apply measure_mono_null (t := (univ : Set ℝ) ×ˢ ({0} : Set ℝ))
  · exact fun _ h => ⟨mem_univ _, by simpa using h.1⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

private lemma wedge_snd_pos {r x : ℝ} (hx : x ≤ π) {z : ℝ × ℝ} (hz : z ∈ wedge r x) :
    0 < z.2 := by
  rcases hz with ⟨_,ρ,hρ,u,hu,rfl⟩
  exact mul_pos hρ (sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_le hx))

private lemma reflect_snd_neg {r x : ℝ} (hx : x ≤ π) {z : ℝ × ℝ}
    (hz : z ∈ reflectedWedge r x) : z.2 < 0 :=
  neg_pos.mp (wedge_snd_pos hx (show reflectPlane z ∈ wedge r x from hz))

private lemma wedge_area {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    volume.real (wedge r x) = F r x := by
  rw [measureReal_def, wedge_volume hr hr' hx hx', ENNReal.toReal_ofReal]
  simpa only [F_zero] using (F_angle_mono hr hr').monotone hx

private lemma reflect_meas {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx' : x ≤ π) :
    MeasurableSet (reflectedWedge r x) :=
  (wedge_meas hr hr' hx').preimage reflect_preserving.measurable

private lemma reflect_area {r x : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hx : 0 ≤ x) (hx' : x ≤ π) :
    volume.real (reflectedWedge r x) = F r x := by
  change volume.real (reflectPlane ⁻¹' wedge r x) = _
  rw [reflect_preserving.measureReal_preimage (wedge_meas hr hr' hx').nullMeasurableSet,
    wedge_area hr hr' hx hx']

private lemma finite_of_disk {s : Set (ℝ × ℝ)} (h : s ⊆ DiskOtherPieces.disk) :
    volume s ≠ ∞ :=
  ne_top_of_le_ne_top disk_finite (measure_mono h)

private lemma inward_meas {r a b : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (ha : a ≤ π) (hb : b ≤ π) :
    MeasurableSet (inwardWedge r a b) :=
  ((wedge_meas hr hr' ha).union (reflect_meas hr hr' hb)).union (center_meas _)

private lemma inward_area {r a b : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ha : 0 ≤ a) (ha' : a ≤ π) (hb : 0 ≤ b) (hb' : b ≤ π) :
    volume.real (inwardWedge r a b) = F r a + F r b := by
  have hdis : Disjoint (wedge r a) (reflectedWedge r b) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge (wedge_snd_pos ha' hz).le) (reflect_snd_neg hb' hz')
  have hd2 : Disjoint (wedge r a ∪ reflectedWedge r b) (centerRay r) := by
    apply disjoint_left.mpr
    rintro z (hz|hz) hz'
    · exact (ne_of_gt (wedge_snd_pos ha' hz)) hz'.1
    · exact (ne_of_lt (reflect_snd_neg hb' hz)) hz'.1
  rw [inwardWedge, measureReal_union hd2 (center_meas r)
    (finite_of_disk (union_subset (wedge_subset_disk ..) (reflect_subset_disk ..)))
    (finite_of_disk (center_subset_disk _)), measureReal_union hdis (reflect_meas hr hr' hb')
    (finite_of_disk (wedge_subset_disk ..)) (finite_of_disk (reflect_subset_disk ..)),
    wedge_area hr hr' ha ha', reflect_area hr hr' hb hb']
  simp [measureReal_def, center_null]

private lemma cut_characterization (r a b : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < π) :
    realizesCut r a b ↔ F r a + F r b < π/2 := by
  have ha' : a < π := by linarith
  have hb' : b < π := by linarith
  have hap : 0 < π-a := by linarith
  have hbp : 0 < π-b := by linarith
  have hap' : π-a < π := by linarith
  have hbp' : π-b < π := by linarith
  have hA := inward_area hr hr' ha.le ha'.le hb.le hb'.le
  have hB : volume.real (upperPiece r a b) = F r (π-b) - F r a := by
    rw [upperPiece, measureReal_sdiff (wedge_subset_wedge r (by linarith))
      (wedge_meas hr hr' ha'.le) (finite_of_disk (wedge_subset_disk ..)),
      wedge_area hr hr' hbp.le hbp'.le, wedge_area hr hr' ha.le ha'.le]
  have hC : volume.real (lowerPiece r a b) = F r (π-a) - F r b := by
    have hsub : reflectedWedge r b ⊆ reflectedWedge r (π-a) :=
      preimage_mono (wedge_subset_wedge r (by linarith))
    rw [lowerPiece, measureReal_sdiff hsub
      (reflect_meas hr hr' hb'.le) (finite_of_disk (reflect_subset_disk ..)),
      reflect_area hr hr' hap.le hap'.le, reflect_area hr hr' hb.le hb'.le]
  have hD : volume.real (oppositePiece r a b) = π - (F r (π-b) + F r (π-a)) := by
    rw [oppositePiece, measureReal_sdiff (inward_subset_disk ..)
      (inward_meas hr hr' hbp'.le hap'.le) disk_finite, disk_area,
      inward_area hr hr' hbp.le hbp'.le hap.le hap'.le]
  have hm := F_angle_mono hr hr'
  have hfa : 0 < F r a := by simpa only [F_zero] using hm ha
  have hfb : 0 < F r b := by simpa only [F_zero] using hm hb
  have hfap : F r (π-a) < π/2 := by simpa only [F_pi] using hm hap'
  have hfbp : F r (π-b) < π/2 := by simpa only [F_pi] using hm hbp'
  have hBpos := hm (show a < π-b by linarith)
  have hCpos := hm (show b < π-a by linarith)
  -- The two side pieces are smaller than a half-disk, and the opposite piece is
  -- at most as large as the inward piece.
  have hrefa := F_reflect hr ha.le ha'.le
  have hrefb := F_reflect hr hb.le hb'.le
  rw [realizesCut, tetra_characterization, hA, hB, hC, hD]
  constructor
  · intro h
    linarith [h.2.2.2.2.1]
  · intro h
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩


open DiskModel

private noncomputable def areaSum (f : ℝ → ℝ) (z : Sample) : ℝ :=
  F (f z.1) (π*z.2.1) + F (f z.1) (π*z.2.2)

private lemma areaSum_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (areaSum f) := by
  unfold areaSum F cap
  fun_prop

private def angularEvent (f : ℝ → ℝ) : Set Sample :=
  cube ∩ {z | areaSum f z < π/2}

private lemma cube_open : IsOpen cube :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

private lemma cube_finite : volume cube ≠ ∞ := by
  simp [cube, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]

private lemma angular_open {f : ℝ → ℝ} (hf : Continuous f) : IsOpen (angularEvent f) :=
  cube_open.inter (isOpen_lt (areaSum_cont hf) continuous_const)

private lemma angular_finite (f : ℝ → ℝ) : volume (angularEvent f) ≠ ∞ :=
  ne_top_of_le_ne_top cube_finite (measure_mono inter_subset_left)

private lemma angle_bounds {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < π*x ∧ π*x < π :=
  ⟨mul_pos pi_pos hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 pi_pos⟩

private lemma angles_sum_lt {f : ℝ → ℝ} {z : Sample}
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, f u ∈ Ico 0 1)
    (hz : z ∈ angularEvent f) : z.2.1 + z.2.2 < 1 := by
  obtain ⟨⟨hu,hx,hy⟩, hsum⟩ := hz
  obtain ⟨hr,hr'⟩ := hf z.1 hu
  obtain ⟨hx₀,hx₁⟩ := angle_bounds hx
  obtain ⟨hy₀,hy₁⟩ := angle_bounds hy
  change F (f z.1) (π*z.2.1)+F (f z.1) (π*z.2.2) < π/2 at hsum
  have h := F_angle_le hr hr' hx₀ hx₁
  have h' := F_angle_le hr hr' hy₀ hy₁
  apply (mul_lt_mul_iff_right₀ pi_pos).mp
  nlinarith

private def flipUnit (x : ℝ) := 1-x

private lemma flipUnit_mem (x : ℝ) : flipUnit x ∈ Ioo (0:ℝ) 1 ↔ x ∈ Ioo (0:ℝ) 1 := by
  simp only [flipUnit, mem_Ioo]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

private lemma flip_preserving : MeasurePreserving flipUnit volume volume := by
  unfold flipUnit
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_left (volume : Measure ℝ) 1).comp (Measure.measurePreserving_neg volume)

private def flipFirst (z : Sample) : Sample := (z.1, flipUnit z.2.1, z.2.2)
private def flipSecond (z : Sample) : Sample := (z.1, flipUnit z.2.2, z.2.1)

private lemma flipFirst_preserving : MeasurePreserving flipFirst volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod
    (flip_preserving.prod (MeasurePreserving.id (volume : Measure ℝ)))

private lemma flipSecond_preserving : MeasurePreserving flipSecond volume volume := by
  exact flipFirst_preserving.comp ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)))

private lemma flipFirst_cube (z : Sample) : flipFirst z ∈ cube ↔ z ∈ cube := by
  change (z.1 ∈ Ioo 0 1 ∧ flipUnit z.2.1 ∈ Ioo 0 1 ∧ z.2.2 ∈ Ioo 0 1) ↔
    (z.1 ∈ Ioo 0 1 ∧ z.2.1 ∈ Ioo 0 1 ∧ z.2.2 ∈ Ioo 0 1)
  rw [flipUnit_mem]

private lemma flipSecond_cube (z : Sample) : flipSecond z ∈ cube ↔ z ∈ cube := by
  change (z.1 ∈ Ioo 0 1 ∧ flipUnit z.2.2 ∈ Ioo 0 1 ∧ z.2.1 ∈ Ioo 0 1) ↔
    (z.1 ∈ Ioo 0 1 ∧ z.2.1 ∈ Ioo 0 1 ∧ z.2.2 ∈ Ioo 0 1)
  rw [flipUnit_mem]
  exact and_congr_right (fun _ => and_comm)

-- Each ordering of the two line directions gives one copy of the angular event.
private lemma physical_angular {f : ℝ → ℝ}
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, f u ∈ Ico 0 1) :
    physicalEvent f = (flipFirst ⁻¹' angularEvent f) ∪ (flipSecond ⁻¹' angularEvent f) := by
  ext z
  constructor
  · rintro ⟨hz, hxy, hc⟩
    have hz' := hz
    obtain ⟨hu, hx, hy⟩ := hz'
    obtain ⟨hr,hr'⟩ := hf z.1 hu
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · right
      have hs : π*(1-z.2.2)+π*z.2.1 < π := by
        nlinarith [mul_pos pi_pos (sub_pos.mpr hlt)]
      rw [max_eq_right hlt.le, min_eq_left hlt.le, cut_characterization _ _ _ hr hr'
        (mul_pos pi_pos (by linarith [hy.2])) (angle_bounds hx).1 hs] at hc
      exact ⟨(flipSecond_cube z).mpr hz,hc⟩
    · left
      have hs : π*(1-z.2.1)+π*z.2.2 < π := by
        nlinarith [mul_pos pi_pos (sub_pos.mpr hgt)]
      rw [max_eq_left hgt.le, min_eq_right hgt.le, cut_characterization _ _ _ hr hr'
        (mul_pos pi_pos (by linarith [hx.2])) (angle_bounds hy).1 hs] at hc
      exact ⟨(flipFirst_cube z).mpr hz,hc⟩
  · rintro (h|h)
    · have hz := (flipFirst_cube z).mp h.1
      have hz' := hz
      obtain ⟨hu,hx,hy⟩ := hz'
      obtain ⟨hr,hr'⟩ := hf z.1 hu
      have hs := angles_sum_lt hf h
      change (1-z.2.1)+z.2.2 < 1 at hs
      have hgt : z.2.2 < z.2.1 := by linarith
      have hs' : π*(1-z.2.1)+π*z.2.2 < π := by
        nlinarith [mul_pos pi_pos (sub_pos.mpr hgt)]
      refine ⟨hz,hgt.ne',?_⟩
      rw [max_eq_left hgt.le, min_eq_right hgt.le, cut_characterization _ _ _ hr hr'
        (mul_pos pi_pos (by linarith [hx.2])) (angle_bounds hy).1 hs']
      exact h.2
    · have hz := (flipSecond_cube z).mp h.1
      have hz' := hz
      obtain ⟨hu,hx,hy⟩ := hz'
      obtain ⟨hr,hr'⟩ := hf z.1 hu
      have hs := angles_sum_lt hf h
      change (1-z.2.2)+z.2.1 < 1 at hs
      have hlt : z.2.1 < z.2.2 := by linarith
      have hs' : π*(1-z.2.2)+π*z.2.1 < π := by
        nlinarith [mul_pos pi_pos (sub_pos.mpr hlt)]
      refine ⟨hz,hlt.ne,?_⟩
      rw [max_eq_right hlt.le, min_eq_left hlt.le, cut_characterization _ _ _ hr hr'
        (mul_pos pi_pos (by linarith [hy.2])) (angle_bounds hx).1 hs']
      exact h.2

private lemma chance_angular {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, f u ∈ Ico 0 1) :
    chance f = 2 * volume.real (angularEvent f) := by
  have hm := (angular_open hc).measurableSet
  have hdis : Disjoint (flipFirst ⁻¹' angularEvent f) (flipSecond ⁻¹' angularEvent f) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h := angles_sum_lt hf hz
    have h' := angles_sum_lt hf hz'
    change (1-z.2.1)+z.2.2 < 1 at h
    change (1-z.2.2)+z.2.1 < 1 at h'
    linarith
  have h1 := flipFirst_preserving.measure_preimage hm.nullMeasurableSet
  have h2 := flipSecond_preserving.measure_preimage hm.nullMeasurableSet
  rw [chance, physical_angular hf, measureReal_union hdis
    (hm.preimage flipSecond_preserving.measurable)
    (h1.trans_ne (angular_finite f)) (h2.trans_ne (angular_finite f)),
    measureReal_def, h1, measureReal_def, h2, measureReal_def]
  ring

private lemma cube_measure_prod :
    (volume : Measure Sample).restrict cube =
      unitIntervalMeasure.prod (unitIntervalMeasure.prod unitIntervalMeasure) := by
  simp only [cube, unitIntervalMeasure, Measure.prod_restrict, Measure.volume_eq_prod]

private lemma integral_angular {f : ℝ → ℝ} (hf : Continuous f) :
    integralValue f = 2 * volume.real (angularEvent f) := by
  classical
  let A : Set Sample := {z | areaSum f z < π/2}
  let g : Sample → ℝ := A.indicator 1
  have hA : MeasurableSet A := (isOpen_lt (areaSum_cont hf) continuous_const).measurableSet
  have hgr : volume.real (angularEvent f) =
      ∫ z, g z ∂(unitIntervalMeasure.prod (unitIntervalMeasure.prod unitIntervalMeasure)) := by
    rw [← cube_measure_prod, integral_indicator_one hA, measureReal_restrict_apply hA]
    congr 1
    exact inter_comm ..
  have hi : Integrable g (unitIntervalMeasure.prod (unitIntervalMeasure.prod unitIntervalMeasure)) :=
    (integrable_const (1:ℝ)).indicator hA
  have hi' (u : ℝ) : Integrable (fun p : ℝ × ℝ => g (u,p))
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    have hsec : MeasurableSet ((fun p : ℝ × ℝ => (u,p)) ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    have he : (fun p : ℝ × ℝ => g (u,p)) = ((fun p : ℝ × ℝ => (u,p)) ⁻¹' A).indicator 1 := by
      funext p
      change A.indicator (fun _ => (1:ℝ)) (u,p) =
        ((fun p : ℝ × ℝ => (u,p)) ⁻¹' A).indicator (fun _ => (1:ℝ)) p
      simp only [Set.indicator, mem_preimage]
    rw [he]
    exact (integrable_const (1:ℝ)).indicator hsec
  rw [hgr, integral_prod g hi]
  simp_rw [integral_prod _ (hi' _)]
  simp only [integralValue, unitIntervalMeasure, g, Set.indicator, A, mem_ofPred_eq, areaSum, Pi.one_apply]

private lemma sqrt_mem {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : √u ∈ Ico (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_lt hu.1.le zero_le_one).mpr (by simpa using hu.2)⟩

private lemma id_mem {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : id u ∈ Ico (0:ℝ) 1 :=
  ⟨hu.1.le,hu.2⟩

private lemma sqrt_gt_self_of_unit {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : u < √u := by
  apply (Real.lt_sqrt hu.1.le).mpr
  nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]

private lemma sqrt_event_sub : angularEvent Real.sqrt ⊆ angularEvent id := by
  rintro z ⟨hz, hs⟩
  have hz' := hz
  obtain ⟨hu,hx,hy⟩ := hz'
  have h₁ := F_radius_mono (angle_bounds hx).1 (angle_bounds hx).2 hu.1.le
    (sqrt_gt_self_of_unit hu) (sqrt_mem hu).2
  have h₂ := F_radius_mono (angle_bounds hy).1 (angle_bounds hy).2 hu.1.le
    (sqrt_gt_self_of_unit hu) (sqrt_mem hu).2
  change areaSum Real.sqrt z < π/2 at hs
  refine ⟨hz,?_⟩
  change areaSum id z < π/2
  unfold areaSum at hs ⊢
  simpa using (add_lt_add h₁ h₂).trans hs

private lemma strict_angular : volume.real (angularEvent Real.sqrt) < volume.real (angularEvent id) := by
  -- Select a cut at the area threshold for a radius strictly between the two laws.
  let G : Set Sample := angularEvent id ∩ {z | π/2 < areaSum Real.sqrt z}
  have hGopen : IsOpen G :=
    (angular_open continuous_id).inter (isOpen_lt continuous_const (areaSum_cont Real.continuous_sqrt))
  have hGne : G.Nonempty := by
    have hf : Continuous (F (3/8)) := by unfold F cap; fun_prop
    have hp : π/4 ∈ Icc (F (3/8) 0) (F (3/8) π) := by
      rw [F_zero,F_pi]
      constructor <;> linarith [pi_pos]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc pi_pos.le hf.continuousOn hp
    have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by
      intro hh
      rw [← hh, F_zero] at he
      linarith [pi_pos])
    have ht₁ : t < π := lt_of_le_of_ne ht.2 (by
      intro hh
      rw [hh,F_pi] at he
      linarith [pi_pos])
    have hx : t/π ∈ Ioo (0:ℝ) 1 := ⟨div_pos ht₀ pi_pos, (div_lt_one pi_pos).mpr ht₁⟩
    have he' : π*(t/π) = t := by field_simp
    have hrad : √(1/4:ℝ) = 1/2 := by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h₁ := F_radius_mono ht₀ ht₁ (r := 1/4) (s := 3/8)
      (by norm_num) (by norm_num) (by norm_num)
    have h₂ := F_radius_mono ht₀ ht₁ (r := 3/8) (s := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨(1/4,t/π,t/π), ⟨⟨⟨by norm_num, by norm_num⟩,hx,hx⟩,?_⟩,?_⟩
    · change F (1/4) (π*(t/π)) + F (1/4) (π*(t/π)) < π/2
      rw [he']
      linarith
    · change π/2 < F (√(1/4)) (π*(t/π)) + F (√(1/4)) (π*(t/π))
      rw [hrad,he']
      linarith
  have hGsub : G ⊆ angularEvent id \ angularEvent Real.sqrt := by
    intro z hz
    refine ⟨hz.1, fun h => ?_⟩
    have hlt : areaSum Real.sqrt z < π/2 := h.2
    have hgt : π/2 < areaSum Real.sqrt z := hz.2
    exact (lt_asymm hgt) hlt
  have hfin : volume (angularEvent id \ angularEvent Real.sqrt) ≠ ∞ :=
    ne_top_of_le_ne_top (angular_finite id) (measure_mono sdiff_subset)
  have hpos : 0 < volume (angularEvent id \ angularEvent Real.sqrt) :=
    (hGopen.measure_pos volume hGne).trans_le (measure_mono hGsub)
  have hpos' : 0 < volume.real (angularEvent id \ angularEvent Real.sqrt) :=
    ENNReal.toReal_pos hpos.ne' hfin
  rw [measureReal_sdiff sqrt_event_sub (angular_open Real.continuous_sqrt).measurableSet
    (angular_finite id)] at hpos'
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_284119.main := by
  have h₁ := chance_angular Real.continuous_sqrt (fun _ => sqrt_mem)
  have h₂ := chance_angular continuous_id (fun _ => id_mem)
  exact ⟨tetra_characterization, cut_characterization, disk_radial, shifted_directions,
    h₁.trans (integral_angular Real.continuous_sqrt).symm,
    h₂.trans (integral_angular continuous_id).symm,
    by rw [h₁,h₂]; linarith [strict_angular]⟩
