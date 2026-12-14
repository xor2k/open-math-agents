import OMAStatements.S_mo_155439

open OMA.S_mo_155439 Polynomial WeierstrassCurve
namespace Pull
set_option maxHeartbeats 2000000 in
lemma eqn {K : Type} [Field K] (f : RatFunc ℚ →+* K) (y : K)
    (a b c : ℤ) :
    (equation ⟨0, -1, a, b, c⟩).eval₂ f y =
      y^2 + a*y - (f RatFunc.X ^ 3 - f RatFunc.X ^ 2 + b*f RatFunc.X + c) := by
  rw [equation, eval₂_map]
  simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
    eval₂_X, RingHom.comp_apply, map_add, map_mul, map_pow, RatFunc.algebraMap_X]
  simp only [map_zero, map_neg, map_one, map_intCast]
  ring

lemma src :
    yCoord model ^ 2 - yCoord model =
      xCoord model ^ 3 - xCoord model ^ 2 - 10 * xCoord model - 20 := by
  have h := AdjoinRoot.eval₂_root (equation model)
  have e := eqn (AdjoinRoot.of (equation model)) (yCoord model) (-1) (-10) (-20)
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at e
  have e' := h.symm.trans e
  change 0 = yCoord model ^ 2 + -1 * yCoord model -
    (xCoord model ^ 3 - xCoord model ^ 2 + -10 * xCoord model + -20) at e'
  linear_combination -e'

lemma trans (z : RatFunc ℚ) (hz : Transcendental ℚ z) :
    Transcendental ℚ (algebraMap (RatFunc ℚ) (CurveField model) z) := by
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc ℚ) (CurveField model)).injective).mpr hz

lemma liftX {K : Type} [Field K] [Algebra ℚ K] (x : K) (hx : Transcendental ℚ x) :
    ∃ f : RatFunc ℚ →+* K, f RatFunc.X = x := by
  let g := (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp hx
  refine ⟨RatFunc.liftRingHom g (fun p hp => ?_), ?_⟩
  · exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp hp (hg (h.trans (map_zero g).symm)))
  · exact (RatFunc.liftRingHom_X g _).trans (aeval_X x)

lemma avoid {K : Type} [Field K] [Algebra ℚ K] (z : K) (hz : Transcendental ℚ z)
    (p : ℚ[X]) (a : ℚ) (ha : p.eval a ≠ 0) : aeval z p ≠ 0 := by
  intro h
  have hp := transcendental_iff_injective.mp hz (h.trans (map_zero (aeval z)).symm)
  exact ha (by rw [hp, eval_zero])

lemma poles {K : Type} [Field K] [Algebra ℚ K] (z : K) (hz : Transcendental ℚ z) :
    z - 5 ≠ 0 ∧ z - 16 ≠ 0 := by
  constructor
  · have h := avoid z hz (X - 5) 0 (by norm_num)
    rw [map_sub, aeval_X, map_ofNat] at h
    exact h
  · have h := avoid z hz (X - 16) 0 (by norm_num)
    rw [map_sub, aeval_X, map_ofNat] at h
    exact h

lemma nonconst : Transcendental ℚ (mapX (RatFunc.X : RatFunc ℚ)) := by
  letI : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  convert RatFunc.transcendental_of_ne_C (mapX (RatFunc.X : RatFunc ℚ)) ?_ using 1
  · rfl
  · exact Subsingleton.elim _ _
  rintro ⟨c, hc⟩
  let z : RatFunc ℚ := RatFunc.X
  obtain ⟨h5,h16⟩ := poles z RatFunc.transcendental_X
  apply avoid z RatFunc.transcendental_X
    ((X - C c)*(X-5)^2*(X-16)^2 + 110*(X-5)*(X-16)^2 + 121*(X-16)^2 +
      1452*(X-16)*(X-5)^2 + 14641*(X-5)^2) 5 (by norm_num)
  simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, aeval_X, aeval_C]
  change mapX z = algebraMap ℚ (RatFunc ℚ) c at hc
  rw [← hc]
  unfold mapX
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma identity {K : Type} [Field K] [CharZero K] (z : K)
    (h5 : z - 5 ≠ 0) (h16 : z - 16 ≠ 0) :
    (4*(z^3-z^2-10*z-20)+1)*mapXDerivative z ^ 2 =
      4*(mapX z ^ 3 - mapX z ^ 2 - 7820 * mapX z - 263580)+1 := by
  unfold mapXDerivative mapX
  field_simp
  ring

lemma linear {K : Type} [Field K] [Algebra ℚ K] (z w : K) (hz : Transcendental ℚ z)
    (hw : w^2-w = z^3-z^2-10*z-20) (a b : ℚ[X])
    (h : b.eval 0 ^ 2 + a.eval 0 * b.eval 0 + 20 * a.eval 0 ^ 2 ≠ 0) :
    aeval z a * w + aeval z b ≠ 0 := by
  intro he
  apply avoid z hz (b^2+a*b-a^2*(X^3-X^2-10*X-20)) 0 (by
    simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_ofNat]
    convert h using 2
    ring)
  simp only [map_sub, map_pow, map_mul, map_add, aeval_X, map_ofNat]
  rw [← hw]
  linear_combination (aeval z b + aeval z a - aeval z a * w) * he

lemma denom {K : Type} [Field K] [Algebra ℚ K] (z w : K) (hz : Transcendental ℚ z)
    (hw : w^2-w = z^3-z^2-10*z-20) :
    (-5*z+w+19)*(4*z^2-z*w-29*z+4*w+51)^2 ≠ 0 := by
  have h := linear z w hz hw 1 (-5*X+19) (by norm_num)
  have k := linear z w hz hw (4-X) (4*X^2-29*X+51) (by norm_num)
  simp only [map_one, map_neg, map_mul, map_pow, map_sub, map_add, map_ofNat, aeval_X] at h k
  apply mul_ne_zero
  · convert h using 1
    ring
  · apply pow_ne_zero
    convert k using 1
    ring

lemma imageEq (z w : CurveField model) (hz : Transcendental ℚ z)
    (hw : w^2-w = z^3-z^2-10*z-20) :
    mapY z w ^ 2 + mapY z w =
      mapX z ^ 3 - mapX z ^ 2 - 7820 * mapX z - 263580 := by
  letI : CharZero (CurveField model) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (CurveField model)).injective
  obtain ⟨h5,h16⟩ := poles z hz
  have h := identity z h5 h16
  unfold mapY
  linear_combination h / 4 + mapXDerivative z ^ 2 * hw

lemma targetEq (f : RatFunc ℚ →+* CurveField model)
    (hf : f RatFunc.X = mapX (xCoord model)) (hz : Transcendental ℚ (xCoord model)) :
    (equation target).eval₂ f (mapY (xCoord model) (yCoord model)) = 0 := by
  have e := eqn f (mapY (xCoord model) (yCoord model)) 1 (-7820) (-263580)
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at e
  refine e.trans ?_
  rw [hf]
  linear_combination imageEq _ _ hz src

end Pull

open Pull

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_155439.main := by
  have hz : Transcendental ℚ (xCoord model) := by
    apply Pull.trans
    convert (RatFunc.transcendental_X (K := ℚ)) using 1
    exact Subsingleton.elim _ _
  refine ⟨denom _ _ hz src, ?_⟩
  have hx := Pull.trans _ nonconst
  simp only [mapX, map_add, map_div₀, map_pow, map_sub, map_ofNat] at hx
  obtain ⟨f,hf⟩ := liftX (mapX (xCoord model)) hx
  have h := targetEq f hf hz
  refine ⟨(AdjoinRoot.lift f _ h).toRatAlgHom, ?_, ?_⟩
  · exact (AdjoinRoot.lift_of h).trans hf
  · exact AdjoinRoot.lift_root h
