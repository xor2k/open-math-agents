import OMAStatements.S_mo_67512

namespace OMA.S_mo_67512_Helper

open OMA.S_mo_67512 WeierstrassCurve WeierstrassCurve.Affine

private lemma binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma valOne : (1 : ZMod 2).val = 1 := rfl

private def line {G : Type} [AddCommGroup G] (p : G) (hp : p + p = 0) :
    ZMod 2 →+ G where
  toFun a := a.val • p
  map_zero' := by simp
  map_add' := by
    intro a b
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
      simp [h, hp, valOne]

private lemma four {G : Type} [AddCommGroup G] (p q : G)
    (dbl : ∀ x : G, x + x = 0) (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q)
    (unique : ∀ x y : G, x ≠ 0 → x ≠ p → x ≠ q → y ≠ 0 → y ≠ p → y ≠ q → x = y) :
    Nonempty ((ZMod 2 × ZMod 2) ≃+ G) := by
  let f : ZMod 2 × ZMod 2 →+ G := (line p (dbl p)).coprod (line q (dbl q))
  have hs : p + q ≠ 0 := fun h => hne (add_right_cancel (h.trans (dbl q).symm))
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr ?_, ?_⟩⟩
  · rintro ⟨a, b⟩
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
      simp [f, line, valOne, hp, hq, hs]
  · intro x
    by_cases h0 : x = 0
    · exact ⟨0, (map_zero f).trans h0.symm⟩
    by_cases h1 : x = p
    · exact ⟨(1, 0), by simp [f, line, valOne, h1]⟩
    by_cases h2 : x = q
    · exact ⟨(0, 1), by simp [f, line, valOne, h2]⟩
    refine ⟨(1, 1), ?_⟩
    have hx := unique (p + q) x hs (by simp [hq]) (by simp [hp]) h0 h1 h2
    simpa [f, line, valOne] using hx

private def curve (K : Type) [CommRing K] : WeierstrassCurve K :=
  ⟨0, 0, 0, 1, 0⟩

private lemma curve_baseChange : (curve ℝ).baseChange ℂ = curve ℂ := by
  ext <;> simp [curve]

private lemma curve_isElliptic (K : Type) [Field K] [CharZero K] : (curve K).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

private lemma ns {x y : K} :
    (curve K).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + x := by
  letI : (curve K).IsElliptic := curve_isElliptic K
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular]
  simp [curve, WeierstrassCurve.Affine.equation_iff]

private lemma mem (P : (curve K).toAffine.Point) :
    P ∈ twoTorsion (curve K) ↔ P + P = 0 := by
  simp [twoTorsion, two_nsmul]

private lemma mem_some {x y : K} (h : (curve K).toAffine.Nonsingular x y) :
    Point.some x y h ∈ twoTorsion (curve K) ↔ y = 0 := by
  rw [mem, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  simp only [curve, WeierstrassCurve.Affine.negY, zero_mul, sub_zero, true_and]
  constructor
  · intro hy
    have h2 : (2 : K) * y = 0 := by linear_combination hy
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro hy
    simp [hy]

private def origin (K : Type) [Field K] [DecidableEq K] [CharZero K] :
    twoTorsion (curve K) :=
  ⟨Point.some (0 : K) 0 (ns.mpr (by norm_num)), (mem_some _).mpr rfl⟩

private lemma classify (P : twoTorsion (curve K)) (h0 : P ≠ 0) (h1 : P ≠ origin K) :
    ∃ x : K, ∃ h : (curve K).toAffine.Nonsingular x 0,
      P.val = Point.some x 0 h ∧ x ^ 2 + 1 = 0 := by
  obtain ⟨P, hp⟩ := P
  cases P with
  | zero => exact (h0 rfl).elim
  | some x y h =>
    have hy := (mem_some h).mp hp
    subst y
    refine ⟨x, h, rfl, ?_⟩
    have heq := ns.mp h
    have hx : x * (x ^ 2 + 1) = 0 := by linear_combination -heq
    apply (mul_eq_zero.mp hx).resolve_left
    intro hx0
    subst x
    exact h1 rfl

private def imag : twoTorsion (curve ℂ) :=
  ⟨Point.some Complex.I 0 (ns.mpr (by simp [pow_succ, Complex.I_mul_I])),
    (mem_some _).mpr rfl⟩

private lemma fourth (P : twoTorsion (curve ℂ)) (h0 : P ≠ 0)
    (h1 : P ≠ origin ℂ) (h2 : P ≠ imag) :
    P.val = Point.some (-Complex.I) 0 (ns.mpr (by simp [pow_succ, Complex.I_mul_I])) := by
  obtain ⟨x, h, he, hx⟩ := classify P h0 h1
  have hf : (x - Complex.I) * (x + Complex.I) = 0 := by
    rw [mul_comm, ← sq_sub_sq, Complex.I_sq, sub_neg_eq_add, hx]
  rcases mul_eq_zero.mp hf with ha | hb
  · have := sub_eq_zero.mp ha
    subst x
    exact (h2 (Subtype.ext he)).elim
  · have := eq_neg_of_add_eq_zero_left hb
    subst x
    exact he

private lemma complexBasis :
    Nonempty ((ZMod 2 × ZMod 2) ≃+ twoTorsion (curve ℂ)) := by
  apply four (origin ℂ) imag
  · intro P
    exact Subtype.ext ((mem P.val).mp P.property)
  · intro h
    have := congrArg Subtype.val h
    simp [origin] at this
  · intro h
    have := congrArg Subtype.val h
    simp [imag] at this
  · intro h
    have := congrArg Subtype.val h
    simp [origin, imag] at this
    exact Complex.I_ne_zero this.symm
  · intro x y a b c d e f
    exact Subtype.ext ((fourth x a b c).trans (fourth y d e f).symm)

private lemma realUnique (P : twoTorsion (curve ℝ)) (h0 : P ≠ 0) : P = origin ℝ := by
  by_contra h1
  obtain ⟨x, _, _, hx⟩ := classify P h0 h1
  exact (show x ^ 2 + 1 ≠ 0 by positivity) hx

end OMA.S_mo_67512_Helper

open OMA.S_mo_67512 OMA.S_mo_67512_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_67512.main := by
  refine ⟨curve ℝ, curve_isElliptic ℝ, ?_, ?_, inferInstance, ?_, ?_⟩
  · refine ⟨(origin ℝ).val, ?_⟩
    rw [addOrderOf_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · simpa [twoTorsion] using (origin ℝ).property
    · intro m hm hm0
      interval_cases m
      simp [origin]
  · rintro ⟨e⟩
    have h10 : e (1, 0) ≠ 0 := by
      intro h
      have h0 := e.injective (h.trans e.map_zero.symm)
      simp at h0
    have h01 : e (0, 1) ≠ 0 := by
      intro h
      have h0 := e.injective (h.trans e.map_zero.symm)
      simp at h0
    have h := e.injective ((realUnique _ h10).trans (realUnique _ h01).symm)
    simp at h
  · exact ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  · rw [curve_baseChange]
    exact complexBasis
