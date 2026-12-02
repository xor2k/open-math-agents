import OMAStatements.S_mo_384121

open OMA.S_mo_384121

private lemma finite_quadratic {F : Type*} [Field F] (a b c : F)
    (h : a ≠ 0 ∨ b ≠ 0) : {x : F | a * x ^ 2 + b * x + c = 0}.Finite := by
  let p : Polynomial F :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p ≠ 0 := by
    intro hz
    rcases h with ha | hb
    · exact ha (by simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        using congrArg (fun q : Polynomial F => q.coeff 2) hz)
    · exact hb (by simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        using congrArg (fun q : Polynomial F => q.coeff 1) hz)
  simpa [p, Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hp

private def affinePoints : Set (K × K) := {p | EC.Nonsingular p.1 p.2}

private lemma weierstrass_equation {x y : K} (h : EC.Nonsingular x y) :
    y ^ 2 + 2 * x * y + 2 * y = x ^ 3 + (-1) * x ^ 2 + (-2) * x + 0 :=
  (WeierstrassCurve.Affine.equation_iff (W := EC) x y).mp h.1

private def chart : Set (K × K) :=
  affinePoints \ {p | p.1 * (p.1 + 1) = 0}

private lemma chart_infinite (e : EC.Point ≃+ (ZMod 6 × ℤ)) : chart.Infinite := by
  have ha : affinePoints.Infinite := by
    have : Infinite EC.Point := Infinite.of_injective e.symm e.symm.injective
    intro hf
    have : Finite affinePoints := hf.to_subtype
    let f : EC.Point → Option affinePoints := EC.nonsingularPointEquiv
    have : Finite EC.Point := Finite.of_injective f EC.nonsingularPointEquiv.injective
    exact not_finite EC.Point
  have he : (affinePoints ∩ {p | p.1 * (p.1 + 1) = 0}).Finite := by
    apply Set.Finite.of_finite_fibers Prod.fst
    · refine ((Set.finite_singleton (0 : K)).insert (-1)).subset ?_
      rintro _ ⟨⟨x, y⟩, ⟨_, hx⟩, rfl⟩
      change x * (x + 1) = 0 at hx
      rcases mul_eq_zero.mp hx with hx | hx
      · simp [hx]
      · simp [eq_neg_of_add_eq_zero_left hx]
    · intro x _
      let s : Set K := {y | 1 * y ^ 2 + (2 * x + 2) * y +
        (-(x ^ 3 - x ^ 2 - 2 * x)) = 0}
      refine Set.Finite.of_injOn (f := Prod.snd) (t := s) ?_ ?_
        (finite_quadratic _ _ _ (Or.inl one_ne_zero))
      · rintro ⟨u, v⟩ ⟨⟨h, _⟩, hx⟩
        change u = x at hx
        subst u
        change 1 * v ^ 2 + (2 * x + 2) * v + (-(x ^ 3 - x ^ 2 - 2 * x)) = 0
        linear_combination weierstrass_equation h
      · intro p hp q hq hy
        exact Prod.ext (hp.2.trans hq.2.symm) hy
  intro hc
  apply ha
  refine (hc.union he).subset fun p hp => ?_
  by_cases h : p.1 * (p.1 + 1) = 0
  · exact Or.inr ⟨hp, h⟩
  · exact Or.inl ⟨hp, h⟩

private noncomputable def quarticAbscissa (p : K × K) : K := p.2 / (p.1 * (p.1 + 1))

private lemma ordinate {p : K × K} (hp : p ∈ chart) :
    p.2 = quarticAbscissa p * (p.1 * (p.1 + 1)) :=
  (div_mul_cancel₀ _ hp.2).symm

private lemma chart_equation {p : K × K} (hp : p ∈ chart) :
    p.1 * (p.1 + 1) * quarticAbscissa p ^ 2 +
      2 * (p.1 + 1) * quarticAbscissa p - p.1 + 2 = 0 := by
  obtain ⟨x, y⟩ := p
  let t := quarticAbscissa (x, y)
  have hy : y = t * (x * (x + 1)) := ordinate hp
  have hE := weierstrass_equation (show EC.Nonsingular x y from hp.1)
  rw [hy] at hE
  change x * (x + 1) * t ^ 2 + 2 * (x + 1) * t - x + 2 = 0
  apply (mul_left_cancel₀ (show x * (x + 1) ≠ 0 from hp.2))
  rw [mul_zero]
  linear_combination hE

private lemma quarticAbscissas_infinite (e : EC.Point ≃+ (ZMod 6 × ℤ)) :
    (quarticAbscissa '' chart).Infinite := by
  intro h
  apply chart_infinite e
  refine Set.Finite.of_finite_fibers quarticAbscissa h fun t _ => ?_
  let s : Set K := {x | t ^ 2 * x ^ 2 + (t ^ 2 + 2 * t - 1) * x + (2 * t + 2) = 0}
  have hs : s.Finite := by
    apply finite_quadratic
    by_cases ht : t = 0
    · right
      simp [ht]
    · exact Or.inl (pow_ne_zero _ ht)
  refine Set.Finite.of_injOn (f := Prod.fst) (t := s) ?_ ?_ hs
  · intro p hp
    have ht : quarticAbscissa p = t := hp.2
    have H := chart_equation hp.1
    rw [ht] at H
    change t ^ 2 * p.1 ^ 2 + (t ^ 2 + 2 * t - 1) * p.1 + (2 * t + 2) = 0
    linear_combination H
  · intro p hp q hq hx
    have hpt : quarticAbscissa p = t := hp.2
    have hqt : quarticAbscissa q = t := hq.2
    exact Prod.ext hx (by rw [ordinate hp.1, ordinate hq.1, hpt, hqt, hx])

/-- The discriminant of the quartic in the chart `y = 1` is a square
along the image of the Weierstrass curve. -/
private lemma exists_quartic_ordinate {t : K} (ht : t ∈ quarticAbscissa '' chart) :
    ∃ z : K, quartic t 1 z = 0 := by
  obtain ⟨p, hp, rfl⟩ := ht
  let t := quarticAbscissa p
  let x := p.1
  let a := 2 * (t ^ 2 + t + 1)
  let b := (t + 1) * (t ^ 2 + 4 * t + 1)
  let w := 1 - 2 * t - (2 * x + 1) * t ^ 2
  have hD : x * (x + 1) * t ^ 2 + 2 * (x + 1) * t - x + 2 = 0 := chart_equation hp
  have hw : w ^ 2 = t ^ 4 - 4 * t ^ 3 - 6 * t ^ 2 - 4 * t + 1 := by
    dsimp only [w]
    linear_combination (4 * t ^ 2) * hD
  have hquartic (z : K) : quartic t 1 z = a * z ^ 2 + b * z + a * t := by
    unfold quartic a b
    ring
  by_cases ha : a = 0
  · exact ⟨0, by rw [hquartic, ha]; simp⟩
  · let z := ((t - 1) * w - b) / (2 * a)
    have hz : (2 * a) * z + b = (t - 1) * w := by
      dsimp only [z]
      rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ha), sub_add_cancel]
    refine ⟨z, ?_⟩
    apply mul_left_cancel₀ (show 4 * a ≠ 0 from mul_ne_zero (by norm_num) ha)
    rw [mul_zero, hquartic]
    have hs := congrArg (fun v : K => v ^ 2) hz
    change ((2 * a) * z + b) ^ 2 = ((t - 1) * w) ^ 2 at hs
    dsimp only [a, b] at hs ⊢
    linear_combination hs + (t - 1) ^ 2 * hw

theorem OMA.solution : type_of% @OMA.S_mo_384121.main := by
  classical
  rintro ⟨e⟩
  let S := quarticAbscissa '' chart
  let v (t : S) : Fin 3 → K := ![t.val, 1, (exists_quartic_ordinate t.prop).choose]
  let L (t : S) := Submodule.span K {v t}
  have hinj : Function.Injective L := by
    intro t u h
    have hm : v t ∈ L u := h ▸ Submodule.mem_span_singleton_self (v t)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc1 := congrFun hc (1 : Fin 3)
    have hc0 := congrFun hc (0 : Fin 3)
    simp [v, Pi.smul_apply, smul_eq_mul] at hc1 hc0
    exact Subtype.ext (by simpa [hc1] using hc0.symm)
  have : Infinite S := (quarticAbscissas_infinite e).to_subtype
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨t.val, 1, (exists_quartic_ordinate t.prop).choose,
    Or.inr (Or.inl one_ne_zero), (exists_quartic_ordinate t.prop).choose_spec, rfl⟩
