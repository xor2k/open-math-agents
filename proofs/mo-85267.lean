import OMAStatements.S_mo_85267

namespace OMA_Helpers

open OMA.S_mo_85267

private theorem discriminant_ne_zero : curve.Δ ≠ 0 := by
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem nonsingular_iff (x y : ℂ) :
    curve.toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero,
    WeierstrassCurve.Affine.equation_iff]
  simp [curve, sub_eq_add_neg]

private theorem neg_some {x y : ℂ} (h : curve.toAffine.Nonsingular x y)
    (h' : curve.toAffine.Nonsingular x (-y)) :
    -(WeierstrassCurve.Affine.Point.some x y h : Point) = .some x (-y) h' := by
  change WeierstrassCurve.Affine.Point.some x (curve.toAffine.negY x y)
    ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h) = .some x (-y) h'
  simp [WeierstrassCurve.Affine.negY, curve]

private theorem coordinate_neg (P : Point) : coordinate (-P) = coordinate P := by
  cases P <;> rfl

private theorem coordinate_surjective : Function.Surjective coordinate := by
  intro z
  change Option ℂ at z
  cases z with
  | none => exact ⟨.zero, rfl⟩
  | some x =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) zero_lt_two
    exact ⟨.some x y ((nonsingular_iff x y).mpr hy), rfl⟩

private theorem coordinate_eq_iff (P Q : Point) :
    coordinate P = coordinate Q ↔ relation P Q := by
  constructor
  · intro h
    cases P with
    | zero =>
      cases Q with
      | zero => exact Or.inl rfl
      | some x y hy => exact (OnePoint.infty_ne_coe x h).elim
    | some x y hy =>
      cases Q with
      | zero => exact (OnePoint.coe_ne_infty x h).elim
      | some x' y' hy' =>
        have hx : x = x' := OnePoint.coe_injective h
        subst x'
        have hs : y' ^ 2 = y ^ 2 :=
          ((nonsingular_iff x y').mp hy').trans ((nonsingular_iff x y).mp hy).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
        · subst y'
          exact Or.inl rfl
        · subst y'
          exact Or.inr (neg_some hy hy').symm
  · rintro (rfl | rfl)
    · rfl
    · exact (coordinate_neg P).symm

end OMA_Helpers

open OMA.S_mo_85267 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_85267.main := by
  refine ⟨⟨isUnit_iff_ne_zero.mpr discriminant_ne_zero⟩,
    coordinate_surjective, coordinate_eq_iff, ?_, ?_⟩
  · let f : Quot relation → OnePoint ℂ :=
      Quot.lift coordinate (fun P Q h => (coordinate_eq_iff P Q).mpr h)
    have hf : Function.Bijective f := by
      constructor
      · intro q r
        refine Quot.inductionOn q (fun P => ?_)
        refine Quot.inductionOn r (fun Q => ?_)
        intro h
        exact Quot.sound ((coordinate_eq_iff P Q).mp h)
      · intro z
        obtain ⟨P, hP⟩ := coordinate_surjective z
        exact ⟨Quot.mk relation P, hP⟩
    exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩
  · have h₀ : curve.toAffine.Nonsingular 0 0 := (nonsingular_iff 0 0).mpr (by norm_num)
    let T : Point := .some 0 0 h₀
    have hT : T ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero h₀
    have hn : -T = T := by
      have h₁ : curve.toAffine.Nonsingular 0 (-0) := by simpa only [neg_zero] using h₀
      simpa only [neg_zero, T] using (neg_some h₀ h₁)
    have hTT : T + T = 0 := by
      calc
        T + T = T + -T := congrArg (fun U => T + U) hn.symm
        _ = 0 := add_neg_cancel T
    refine ⟨T, hT, hTT, ?_, ?_⟩
    · rintro ⟨P, Q⟩
      change (P + T + T, - -Q) = (P, Q)
      rw [add_assoc, hTT, add_zero, neg_neg]
    · intro P h
      apply hT
      apply add_left_cancel (a := P.1)
      simpa only [diagonal, add_zero] using congrArg Prod.fst h
