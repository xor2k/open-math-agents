import OMAStatements.S_mo_306099

open OMA.S_mo_306099

theorem mo306099_four_ne {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : (4 : k) ≠ 0 := by
  have h : (4 : k) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

theorem mo306099_sixteen_ne {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : (16 : k) ≠ 0 := by
  have h : (16 : k) = 2 ^ 4 := by norm_num
  rw [h]
  exact pow_ne_zero 4 h2

theorem mo306099_disc {k : Type} [Field k] (l : k) :
    (legendre l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  have e1 : (legendre l).a₁ = 0 := rfl
  have e2 : (legendre l).a₂ = -(1 + l) := rfl
  have e3 : (legendre l).a₃ = 0 := rfl
  have e4 : (legendre l).a₄ = l := rfl
  have e6 : (legendre l).a₆ = 0 := rfl
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, e1, e2, e3, e4, e6]
  ring

theorem mo306099_c4 {k : Type} [Field k] (l : k) :
    (legendre l).c₄ = 16 * (l ^ 2 - l + 1) := by
  have e1 : (legendre l).a₁ = 0 := rfl
  have e2 : (legendre l).a₂ = -(1 + l) := rfl
  have e3 : (legendre l).a₃ = 0 := rfl
  have e4 : (legendre l).a₄ = l := rfl
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, e1, e2, e3, e4]
  ring

/-- Coefficientwise criterion for a change of variables to produce a Legendre curve. -/
theorem mo306099_smul_eq {k : Type} [Field k] (W : WeierstrassCurve k) (U : kˣ) (r s t l : k)
    (h1 : W.a₁ + 2 * s = 0)
    (h2 : ((U⁻¹ : kˣ) : k) ^ 2 * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) = -(1 + l))
    (h3 : W.a₃ + r * W.a₁ + 2 * t = 0)
    (h4 : ((U⁻¹ : kˣ) : k) ^ 4 * (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁
      + 3 * r ^ 2 - 2 * s * t) = l)
    (h6 : W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ = 0) :
    (WeierstrassCurve.VariableChange.mk U r s t) • W = legendre l := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · show ((U⁻¹ : kˣ) : k) * (W.a₁ + 2 * s) = 0
    rw [h1, mul_zero]
  · exact h2
  · show ((U⁻¹ : kˣ) : k) ^ 3 * (W.a₃ + r * W.a₁ + 2 * t) = 0
    rw [h3, mul_zero]
  · exact h4
  · show ((U⁻¹ : kˣ) : k) ^ 6 * (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2
      - r * t * W.a₁) = 0
    rw [h6, mul_zero]

/-- What a change of variables onto a Legendre curve forces on the first two coefficients. -/
theorem mo306099_of_smul_eq {k : Type} [Field k] (W : WeierstrassCurve k)
    (C : WeierstrassCurve.VariableChange k) (l : k) (hC : C • W = legendre l) :
    W.a₁ + 2 * C.s = 0 ∧
      W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 = -(1 + l) * (C.u : k) ^ 2 := by
  have h1 : ((C.u⁻¹ : kˣ) : k) * (W.a₁ + 2 * C.s) = 0 := congrArg WeierstrassCurve.a₁ hC
  have h2 : ((C.u⁻¹ : kˣ) : k) ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) = -(1 + l) :=
    congrArg WeierstrassCurve.a₂ hC
  have hv : (C.u : k) * ((C.u⁻¹ : kˣ) : k) = 1 := C.u.mul_inv
  constructor
  · linear_combination (C.u : k) * h1 - (W.a₁ + 2 * C.s) * hv
  · linear_combination (C.u : k) ^ 2 * h2
      - (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * ((C.u : k) * ((C.u⁻¹ : kˣ) : k) + 1) * hv

/-- The parameter of the Legendre curve is determined by the curve and the two marked
abscissas. -/
theorem mo306099_formula {k : Type} [Field k] (W : WeierstrassCurve k)
    (C : WeierstrassCurve.VariableChange k) (l x1 x2 : k) (hC : C • W = legendre l)
    (hr : C.r = x1) (hx : (C.u : k) ^ 2 + C.r = x2) :
    4 * (1 + l) * (x2 - x1) = -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x1) := by
  obtain ⟨h1, h2⟩ := mo306099_of_smul_eq W C l hC
  linear_combination 4 * (1 + l) * (hr - hx) + 4 * h2 + (W.a₁ + 2 * C.s) * h1 - 12 * hr

/-- The algebraic heart: two distinct points of order two, moved to `(0, 0)` and `(1, 0)`. -/
theorem mo306099_core {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (a1 a2 a3 a4 a6 x1 y1 x2 y2 s u v : k)
    (e1 : y1 ^ 2 + a1 * x1 * y1 + a3 * y1 = x1 ^ 3 + a2 * x1 ^ 2 + a4 * x1 + a6)
    (e2 : y2 ^ 2 + a1 * x2 * y2 + a3 * y2 = x2 ^ 3 + a2 * x2 ^ 2 + a4 * x2 + a6)
    (t1 : 2 * y1 + a1 * x1 + a3 = 0) (t2 : 2 * y2 + a1 * x2 + a3 = 0)
    (hne : x1 ≠ x2) (hs : a1 + 2 * s = 0) (hu : u ^ 2 = x2 - x1) (hv : u * v = 1) :
    v ^ 4 * (a4 - s * a3 + 2 * x1 * a2 - (y1 + x1 * s) * a1 + 3 * x1 ^ 2 - 2 * s * y1)
        = -1 - (a2 - s * a1 + 3 * x1 - s ^ 2) * v ^ 2 ∧
      u ^ 2 * s + y1 = y2 := by
  have h4 : (4 : k) ≠ 0 := mo306099_four_ne h2
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hK : (x2 - x1) * (4 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) + (a1 ^ 2 + 4 * a2) * (x1 + x2)
      + 2 * (2 * a4 + a1 * a3)) = (x2 - x1) * 0 := by
    linear_combination (2 * y2 + a1 * x2 + a3) * t2 - 4 * e2 - (2 * y1 + a1 * x1 + a3) * t1
      + 4 * e1
  have K : 4 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) + (a1 ^ 2 + 4 * a2) * (x1 + x2)
      + 2 * (2 * a4 + a1 * a3) = 0 := mul_left_cancel₀ hd hK
  constructor
  · have hg : 4 * (v ^ 4 * (a4 - s * a3 + 2 * x1 * a2 - (y1 + x1 * s) * a1 + 3 * x1 ^ 2
        - 2 * s * y1)) = 4 * (-1 - (a2 - s * a1 + 3 * x1 - s ^ 2) * v ^ 2) := by
      linear_combination v ^ 4 * K
        + (-(v ^ 2) * (a1 * v ^ 2 * x1 + a1 * v ^ 2 * x2 + 2 * a3 * v ^ 2 + 2 * s * v ^ 2 * x1
            - 2 * s * v ^ 2 * x2 + 4 * s + 4 * v ^ 2 * y1)) * hs
        + 4 * v ^ 4 * (a2 + s ^ 2 + u ^ 2 + 2 * x1 + x2) * hu
        + (-4 * (u * v + 1) * (a2 * v ^ 2 + s ^ 2 * v ^ 2 + u ^ 2 * v ^ 2 + 3 * v ^ 2 * x1 + 1))
          * hv
    exact mul_left_cancel₀ h4 hg
  · have hg : 2 * (u ^ 2 * s + y1) = 2 * y2 := by
      linear_combination t1 - t2 + (x2 - x1) * hs + 2 * s * hu
    exact mul_left_cancel₀ h2 hg

/-- A nonzero point killed by two is an affine point with `2 y + a₁ x + a₃ = 0`. -/
theorem mo306099_coords {k : Type} [Field k] [DecidableEq k] (W : WeierstrassCurve k)
    (P : W.toAffine.Point) (hP0 : P ≠ 0) (hP2 : (2 : ℕ) • P = 0) :
    ∃ (x y : k) (h : W.toAffine.Nonsingular x y),
      P = WeierstrassCurve.Affine.Point.some x y h ∧ 2 * y + W.a₁ * x + W.a₃ = 0 := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x y h =>
    refine ⟨x, y, h, rfl, ?_⟩
    by_contra hne
    have hy : y ≠ W.toAffine.negY x y := by
      intro hy
      have hy2 : y = -y - W.a₁ * x - W.a₃ := hy
      apply hne
      linear_combination hy2
    have h3 : WeierstrassCurve.Affine.Point.some x y h
        + WeierstrassCurve.Affine.Point.some x y h = 0 := (two_nsmul _).symm.trans hP2
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at h3
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h3

theorem mo306099_some_eq {k : Type} [Field k] (W : WeierstrassCurve k) {x y x2 y2 : k}
    (h : W.toAffine.Nonsingular x y) (hx : x2 = x) (hy : y2 = y) :
    ∃ h2 : W.toAffine.Nonsingular x2 y2,
      WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x2 y2 h2 := by
  subst hx
  subst hy
  exact ⟨h, rfl⟩

theorem mo306099_partA {k : Type} [Field k] [DecidableEq k] (h2 : (2 : k) ≠ 0) (l : k)
    (hl0 : l ≠ 0) (hl1 : l ≠ 1) :
    (legendre l).Δ ≠ 0 ∧
      ∃ (h0 : (legendre l).toAffine.Nonsingular 0 0)
        (h1 : (legendre l).toAffine.Nonsingular 1 0),
        (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h0 = 0 ∧
        (2 : ℕ) • WeierstrassCurve.Affine.Point.some 1 0 h1 = 0 := by
  have hΔ : (legendre l).Δ ≠ 0 := by
    rw [mo306099_disc]
    exact mul_ne_zero (mul_ne_zero (mo306099_sixteen_ne h2) (pow_ne_zero 2 hl0))
      (pow_ne_zero 2 (sub_ne_zero.mpr hl1))
  have q0 : (legendre l).toAffine.Equation 0 0 :=
    (WeierstrassCurve.Affine.equation_iff 0 0).mpr (by
      show (0 : k) ^ 2 + 0 * 0 * 0 + 0 * 0 = 0 ^ 3 + -(1 + l) * 0 ^ 2 + l * 0 + 0
      ring)
  have q1 : (legendre l).toAffine.Equation 1 0 :=
    (WeierstrassCurve.Affine.equation_iff 1 0).mpr (by
      show (0 : k) ^ 2 + 0 * 1 * 0 + 0 * 0 = 1 ^ 3 + -(1 + l) * 1 ^ 2 + l * 1 + 0
      ring)
  have h0 : (legendre l).toAffine.Nonsingular 0 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp q0
  have h1 : (legendre l).toAffine.Nonsingular 1 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp q1
  refine ⟨hΔ, h0, h1, ?_, ?_⟩
  · rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
      show (0 : k) = -0 - 0 * 0 - 0
      ring)
  · rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by
      show (0 : k) = -0 - 0 * 1 - 0
      ring)

theorem mo306099_partB {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (W : WeierstrassCurve k) (P Q : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hPQ : P ≠ Q) (hP2 : (2 : ℕ) • P = 0)
    (hQ2 : (2 : ℕ) • Q = 0) :
    ∃! l : k, l ≠ 0 ∧ l ≠ 1 ∧ IsoToLegendre W P Q l := by
  obtain ⟨x1, y1, hP, rfl, t1⟩ := mo306099_coords W P hP0 hP2
  obtain ⟨x2, y2, hQ, rfl, t2⟩ := mo306099_coords W Q hQ0 hQ2
  have h4 : (4 : k) ≠ 0 := mo306099_four_ne h2
  have hne : x1 ≠ x2 := by
    intro hx
    subst hx
    have hy : y1 = y2 := mul_left_cancel₀ h2 (by linear_combination t1 - t2)
    subst hy
    exact hPQ rfl
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have huniq : ∀ l : k, IsoToLegendre W (WeierstrassCurve.Affine.Point.some x1 y1 hP)
      (WeierstrassCurve.Affine.Point.some x2 y2 hQ) l →
      4 * (1 + l) * (x2 - x1) = -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x1) := by
    intro l hl
    obtain ⟨C, hC, hP3, hQ3, eP, eQ⟩ := hl
    obtain ⟨hr, -⟩ := WeierstrassCurve.Affine.Point.some.inj eP
    obtain ⟨hx, -⟩ := WeierstrassCurve.Affine.Point.some.inj eQ
    exact mo306099_formula W C l x1 x2 hC hr.symm hx.symm
  have e1 : y1 ^ 2 + W.a₁ * x1 * y1 + W.a₃ * y1 = x1 ^ 3 + W.a₂ * x1 ^ 2 + W.a₄ * x1 + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x1 y1).mp hP.1
  have e2 : y2 ^ 2 + W.a₁ * x2 * y2 + W.a₃ * y2 = x2 ^ 3 + W.a₂ * x2 ^ 2 + W.a₄ * x2 + W.a₆ :=
    (WeierstrassCurve.Affine.equation_iff x2 y2).mp hQ.1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (x2 - x1) (n := 2) (by norm_num)
  have hu0 : u ≠ 0 := by
    intro h0
    apply hd
    linear_combination u * h0 - hu
  obtain ⟨i, hi⟩ : ∃ i : k, 2 * i = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have hs0 : W.a₁ + 2 * (-(i * W.a₁)) = 0 := by linear_combination (-W.a₁) * hi
  obtain ⟨s, hs⟩ : ∃ s : k, W.a₁ + 2 * s = 0 := ⟨_, hs0⟩
  obtain ⟨U, hU⟩ : ∃ U : kˣ, (U : k) = u := ⟨Units.mk0 u hu0, rfl⟩
  have hv : u * ((U⁻¹ : kˣ) : k) = 1 := by
    rw [← hU]
    exact U.mul_inv
  obtain ⟨c4, cy⟩ := mo306099_core h2 W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ x1 y1 x2 y2 s u
    ((U⁻¹ : kˣ) : k) e1 e2 t1 t2 hne hs hu hv
  obtain ⟨lv, hlv⟩ : ∃ lv : k,
      lv = -1 - (W.a₂ - s * W.a₁ + 3 * x1 - s ^ 2) * ((U⁻¹ : kˣ) : k) ^ 2 := ⟨_, rfl⟩
  have hC : (WeierstrassCurve.VariableChange.mk U x1 s y1) • W = legendre lv := by
    refine mo306099_smul_eq W U x1 s y1 lv hs ?_ ?_ ?_ ?_
    · rw [hlv]
      ring
    · linear_combination t1
    · rw [hlv]
      exact c4
    · linear_combination (-1 : k) * e1
  have hΔl : (legendre lv).Δ ≠ 0 := by
    rw [← hC, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hl0 : lv ≠ 0 := by
    intro h0
    apply hΔl
    rw [mo306099_disc]
    linear_combination (16 * lv * (lv - 1) ^ 2) * h0
  have hl1 : lv ≠ 1 := by
    intro h1
    apply hΔl
    rw [mo306099_disc]
    linear_combination (16 * lv ^ 2 * (lv - 1)) * h1
  have hiso : IsoToLegendre W (WeierstrassCurve.Affine.Point.some x1 y1 hP)
      (WeierstrassCurve.Affine.Point.some x2 y2 hQ) lv := by
    have hx : (U : k) ^ 2 + x1 = x2 := by
      rw [hU]
      linear_combination hu
    have hy : (U : k) ^ 2 * s + y1 = y2 := by
      rw [hU]
      exact cy
    obtain ⟨hQ4, eQ⟩ := mo306099_some_eq W hQ hx hy
    exact ⟨WeierstrassCurve.VariableChange.mk U x1 s y1, hC, hP, hQ4, rfl, eQ⟩
  refine ⟨lv, ⟨hl0, hl1, hiso⟩, ?_⟩
  rintro l2 ⟨-, -, hl2⟩
  have f1 := huniq lv hiso
  have f2 := huniq l2 hl2
  have hg : (4 * (x2 - x1)) * l2 = (4 * (x2 - x1)) * lv := by linear_combination f2 - f1
  exact mul_left_cancel₀ (mul_ne_zero h4 hd) hg

theorem mo306099_partC {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (l m : k)
    (h : ∃ C : WeierstrassCurve.VariableChange k, C • legendre m = legendre l ∧ C.r = 0 ∧
      C.t = 0 ∧ (C.u : k) ^ 2 + C.r = 1 ∧ (C.u : k) ^ 2 * C.s + C.t = 0) : l = m := by
  obtain ⟨C, hC, hr, -, hx, -⟩ := h
  have f : 4 * (1 + l) * (1 - 0) = -((0 : k) ^ 2 + 4 * (-(1 + m)) + 12 * 0) :=
    mo306099_formula (legendre m) C l 0 1 hC hr hx
  have hg : 4 * l = 4 * m := by linear_combination f
  exact mul_left_cancel₀ (mo306099_four_ne h2) hg

theorem mo306099_partD {k : Type} [Field k] (l : k) [hE : (legendre l).IsElliptic] :
    (legendre l).j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have hu : IsUnit (legendre l).Δ := (legendre l).isUnit_Δ
  have hΔ : (legendre l).Δ ≠ 0 := hu.ne_zero
  have hM : l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    intro h
    apply hΔ
    rw [mo306099_disc]
    linear_combination 16 * h
  have hD : ((hu.unit : kˣ) : k) = 16 * l ^ 2 * (l - 1) ^ 2 := by
    rw [IsUnit.unit_spec, mo306099_disc]
  have hinv : ((hu.unit : kˣ) : k) * (((hu.unit)⁻¹ : kˣ) : k) = 1 := hu.unit.mul_inv
  have hj : (legendre l).j = (((hu.unit)⁻¹ : kˣ) : k) * (legendre l).c₄ ^ 3 := rfl
  rw [hj, mo306099_c4, eq_div_iff hM]
  linear_combination (256 * (l ^ 2 - l + 1) ^ 3) * hinv
    - (256 * (l ^ 2 - l + 1) ^ 3 * (((hu.unit)⁻¹ : kˣ) : k)) * hD

/-- Rigidity: a change of variables fixing a curve with `c₄ ≠ 0` and `c₆ ≠ 0` is the identity
or the negation. No assumption on the characteristic. -/
theorem mo306099_rigid {k : Type} [Field k] (W : WeierstrassCurve k) (hc4 : W.c₄ ≠ 0)
    (hc6 : W.c₆ ≠ 0) (C : WeierstrassCurve.VariableChange k) (hC : C • W = W) :
    ((C.u : k) = 1 ∧ C.r = 0 ∧ C.s = 0 ∧ C.t = 0) ∨
      ((C.u : k) = -1 ∧ C.r = 0 ∧ C.s = -W.a₁ ∧ C.t = -W.a₃) := by
  obtain ⟨u, hu⟩ : ∃ u : k, u = (C.u : k) := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : k, v = ((C.u⁻¹ : kˣ) : k) := ⟨_, rfl⟩
  have hv : u * v = 1 := by
    rw [hu, hvd]
    exact C.u.mul_inv
  have A1 : v * (W.a₁ + 2 * C.s) = W.a₁ := by
    rw [hvd]
    exact congrArg WeierstrassCurve.a₁ hC
  have A2 : v ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) = W.a₂ := by
    rw [hvd]
    exact congrArg WeierstrassCurve.a₂ hC
  have A3 : v ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) = W.a₃ := by
    rw [hvd]
    exact congrArg WeierstrassCurve.a₃ hC
  have A4 : v ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁
      + 3 * C.r ^ 2 - 2 * C.s * C.t) = W.a₄ := by
    rw [hvd]
    exact congrArg WeierstrassCurve.a₄ hC
  have B2 : v ^ 2 * (W.b₂ + 12 * C.r) = W.b₂ := by
    rw [hvd]
    exact (WeierstrassCurve.variableChange_b₂ W C).symm.trans (congrArg WeierstrassCurve.b₂ hC)
  have B4 : v ^ 4 * (W.b₄ + C.r * W.b₂ + 6 * C.r ^ 2) = W.b₄ := by
    rw [hvd]
    exact (WeierstrassCurve.variableChange_b₄ W C).symm.trans (congrArg WeierstrassCurve.b₄ hC)
  have C4 : v ^ 4 * W.c₄ = W.c₄ := by
    rw [hvd]
    exact (WeierstrassCurve.variableChange_c₄ W C).symm.trans (congrArg WeierstrassCurve.c₄ hC)
  have C6 : v ^ 6 * W.c₆ = W.c₆ := by
    rw [hvd]
    exact (WeierstrassCurve.variableChange_c₆ W C).symm.trans (congrArg WeierstrassCurve.c₆ hC)
  have hv4 : v ^ 4 = 1 := mul_right_cancel₀ hc4 (by linear_combination C4)
  have hv6 : v ^ 6 = 1 := mul_right_cancel₀ hc6 (by linear_combination C6)
  have hv2 : v ^ 2 = 1 := by linear_combination hv6 - v ^ 2 * hv4
  have hu2 : u ^ 2 = 1 := by linear_combination (-(u ^ 2)) * hv2 + (u * v + 1) * hv
  have huv : v = u := by linear_combination u * hv2 - v * hv
  have h12 : 12 * C.r = 0 := by linear_combination B2 - (W.b₂ + 12 * C.r) * hv2
  have hb : C.r * W.b₂ + 6 * C.r ^ 2 = 0 := by
    linear_combination B4 - (W.b₄ + C.r * W.b₂ + 6 * C.r ^ 2) * hv4
  have hc4d : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
  have hr : C.r = 0 := by
    have h : C.r * W.c₄ = 0 := by
      linear_combination C.r * hc4d + (W.b₂ - 6 * C.r) * hb + (3 * C.r ^ 2 - 2 * W.b₄) * h12
    exact (mul_eq_zero.mp h).resolve_right hc4
  have E2 : C.s * (W.a₁ + C.s) = 0 := by
    linear_combination (-1 : k) * A2 + (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * hv2 + 3 * hr
  have E4 : C.s * W.a₃ + C.t * W.a₁ + 2 * C.s * C.t = 0 := by
    linear_combination (-1 : k) * A4
      + (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁
        + 3 * C.r ^ 2 - 2 * C.s * C.t) * hv4
      + (2 * W.a₂ - C.s * W.a₁ + 3 * C.r) * hr
  by_cases h2 : (2 : k) = 0
  · have hu1 : u = 1 := by
      have h : (u - 1) * (u - 1) = 0 := by linear_combination hu2 + (1 - u) * h2
      exact sub_eq_zero.mp (mul_self_eq_zero.mp h)
    have hc4a : W.c₄ = (W.a₁ ^ 2 + 4 * W.a₂) ^ 2 - 24 * (2 * W.a₄ + W.a₁ * W.a₃) := rfl
    have ha1 : W.a₁ ≠ 0 := by
      intro h
      apply hc4
      linear_combination hc4a + (W.a₁ ^ 3 + 8 * W.a₁ * W.a₂ - 24 * W.a₃) * h
        + (8 * W.a₂ ^ 2 - 24 * W.a₄) * h2
    rcases mul_eq_zero.mp E2 with hs0 | hs1
    · left
      have ht : C.t * W.a₁ = 0 := by linear_combination E4 - (W.a₃ + 2 * C.t) * hs0
      refine ⟨?_, hr, hs0, (mul_eq_zero.mp ht).resolve_right ha1⟩
      rw [← hu]
      exact hu1
    · right
      have ht : W.a₁ * (C.t + W.a₃) = 0 := by
        linear_combination (-1 : k) * E4 + (W.a₃ + 2 * C.t) * hs1
      have ht2 : C.t + W.a₃ = 0 := (mul_eq_zero.mp ht).resolve_left ha1
      refine ⟨?_, hr, ?_, ?_⟩
      · rw [← hu]
        linear_combination hu1 + h2
      · linear_combination hs1
      · linear_combination ht2
  · have hfac : (u - 1) * (u + 1) = 0 := by linear_combination hu2
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      have hu1 : u = 1 := sub_eq_zero.mp h1
      have hv1 : v = 1 := by
        rw [huv]
        exact hu1
      have hs : 2 * C.s = 0 := by linear_combination A1 - (W.a₁ + 2 * C.s) * hv1
      have ht : 2 * C.t = 0 := by
        linear_combination A3 - (W.a₃ + C.r * W.a₁ + 2 * C.t) * (v ^ 2 + v + 1) * hv1
          - W.a₁ * hr
      refine ⟨?_, hr, (mul_eq_zero.mp hs).resolve_left h2, (mul_eq_zero.mp ht).resolve_left h2⟩
      rw [← hu]
      exact hu1
    · right
      have hum : u = -1 := by linear_combination h1
      have hvm : v = -1 := by
        rw [huv]
        exact hum
      have hs : 2 * (C.s + W.a₁) = 0 := by
        linear_combination (-1 : k) * A1 + (W.a₁ + 2 * C.s) * hvm
      have ht : 2 * (C.t + W.a₃) = 0 := by
        linear_combination (-1 : k) * A3
          + (W.a₃ + C.r * W.a₁ + 2 * C.t) * (v ^ 2 - v + 1) * hvm - W.a₁ * hr
      have hs2 : C.s + W.a₁ = 0 := (mul_eq_zero.mp hs).resolve_left h2
      have ht2 : C.t + W.a₃ = 0 := (mul_eq_zero.mp ht).resolve_left h2
      refine ⟨?_, hr, ?_, ?_⟩
      · rw [← hu]
        exact hum
      · linear_combination hs2
      · linear_combination ht2

theorem mo306099_partE {k : Type} [Field k] (W : WeierstrassCurve k) [hE : W.IsElliptic]
    (hj0 : W.j ≠ 0) (hj1 : W.j ≠ 1728) (C : WeierstrassCurve.VariableChange k)
    (hC : C • W = W) :
    (∀ x y : k, (C.u : k) ^ 2 * x + C.r = x ∧
        (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = y) ∨
      (∀ x y : k, (C.u : k) ^ 2 * x + C.r = x ∧
        (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = W.toAffine.negY x y) := by
  have hc4 : W.c₄ ≠ 0 := fun h => hj0 (W.j_eq_zero h)
  have hc6 : W.c₆ ≠ 0 := by
    intro h6
    apply hj1
    have hu : IsUnit W.Δ := W.isUnit_Δ
    have hD : ((hu.unit : kˣ) : k) = W.Δ := hu.unit_spec
    have hinv : ((hu.unit : kˣ) : k) * (((hu.unit)⁻¹ : kˣ) : k) = 1 := hu.unit.mul_inv
    have hj : W.j = (((hu.unit)⁻¹ : kˣ) : k) * W.c₄ ^ 3 := rfl
    have crel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
    rw [hj]
    linear_combination (-(((hu.unit)⁻¹ : kˣ) : k)) * crel
      + ((((hu.unit)⁻¹ : kˣ) : k) * W.c₆) * h6
      + 1728 * hinv - (1728 * (((hu.unit)⁻¹ : kˣ) : k)) * hD
  rcases mo306099_rigid W hc4 hc6 C hC with ⟨hu, hr, hs, ht⟩ | ⟨hu, hr, hs, ht⟩
  · left
    intro x y
    constructor
    · linear_combination x * ((C.u : k) + 1) * hu + hr
    · linear_combination y * ((C.u : k) ^ 2 + (C.u : k) + 1) * hu + (C.u : k) ^ 2 * x * hs + ht
  · right
    intro x y
    constructor
    · linear_combination x * ((C.u : k) - 1) * hu + hr
    · show (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = -y - W.a₁ * x - W.a₃
      linear_combination (y * ((C.u : k) ^ 2 - (C.u : k) + 1) - W.a₁ * x * ((C.u : k) - 1)) * hu
        + (C.u : k) ^ 2 * x * hs + ht

/-- The negation `(x, y) ↦ (x, -y - a₁ x - a₃)` is a change of variables fixing the curve. -/
theorem mo306099_neg_aut {k : Type} [Field k] (W : WeierstrassCurve k) (U : kˣ)
    (hU : (U : k) = -1) :
    (WeierstrassCurve.VariableChange.mk U 0 (-W.a₁) (-W.a₃)) • W = W := by
  have hv : ((U⁻¹ : kˣ) : k) = -1 := by
    have h : (U : k) * ((U⁻¹ : kˣ) : k) = 1 := U.mul_inv
    linear_combination (-1 : k) * h + ((U⁻¹ : kˣ) : k) * hU
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · show ((U⁻¹ : kˣ) : k) * (W.a₁ + 2 * (-W.a₁)) = W.a₁
    linear_combination (-W.a₁) * hv
  · show ((U⁻¹ : kˣ) : k) ^ 2 * (W.a₂ - (-W.a₁) * W.a₁ + 3 * 0 - (-W.a₁) ^ 2) = W.a₂
    linear_combination W.a₂ * (((U⁻¹ : kˣ) : k) - 1) * hv
  · show ((U⁻¹ : kˣ) : k) ^ 3 * (W.a₃ + 0 * W.a₁ + 2 * (-W.a₃)) = W.a₃
    linear_combination (-W.a₃) * (((U⁻¹ : kˣ) : k) ^ 2 - ((U⁻¹ : kˣ) : k) + 1) * hv
  · show ((U⁻¹ : kˣ) : k) ^ 4 * (W.a₄ - (-W.a₁) * W.a₃ + 2 * 0 * W.a₂
      - (-W.a₃ + 0 * (-W.a₁)) * W.a₁ + 3 * 0 ^ 2 - 2 * (-W.a₁) * (-W.a₃)) = W.a₄
    linear_combination W.a₄ * (((U⁻¹ : kˣ) : k) - 1) * (((U⁻¹ : kˣ) : k) ^ 2 + 1) * hv
  · show ((U⁻¹ : kˣ) : k) ^ 6 * (W.a₆ + 0 * W.a₄ + 0 ^ 2 * W.a₂ + 0 ^ 3 - (-W.a₃) * W.a₃
      - (-W.a₃) ^ 2 - 0 * (-W.a₃) * W.a₁) = W.a₆
    linear_combination W.a₆ * (((U⁻¹ : kˣ) : k) - 1)
      * (((U⁻¹ : kˣ) : k) ^ 4 + ((U⁻¹ : kˣ) : k) ^ 2 + 1) * hv

theorem OMA.solution : type_of% @OMA.S_mo_306099.main := by
  intro k _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl0 hl1
      exact mo306099_partA h2 l hl0 hl1
    · intro W P Q hΔ hP0 hQ0 hPQ hP2 hQ2
      exact mo306099_partB h2 W P Q hΔ hP0 hQ0 hPQ hP2 hQ2
    · intro l m h
      exact mo306099_partC h2 l m h
    · intro l inst
      exact @mo306099_partD k _ l inst
  · intro W inst hj0 hj1 C hC
    exact @mo306099_partE k _ W inst hj0 hj1 C hC
  · intro W
    have hU : (((-1 : kˣ)) : k) = -1 := (Units.val_neg 1).trans (by rw [Units.val_one])
    exact mo306099_neg_aut W (-1) hU
