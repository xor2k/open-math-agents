import OMAStatements.S_mo_93512

open OMA.S_mo_93512

namespace OMA.P93512

variable {M : Type} [AddCommGroup M]

theorem bz_left (B : M →+ M →+ ℤ) (z : ℤ) (v w : M) : B (z • v) w = z * B v w := by
  have h := map_zsmul (B.flip w) z v
  rw [AddMonoidHom.flip_apply, AddMonoidHom.flip_apply, smul_eq_mul] at h
  exact h

theorem bz_right (B : M →+ M →+ ℤ) (z : ℤ) (v w : M) : B w (z • v) = z * B w v := by
  rw [map_zsmul, smul_eq_mul]

/-- The isomorphism from the sum with the hyperbolic plane to the sum with the diagonal form, for a vector v of odd
square 2 k + 1. -/
def stab (B : M →+ M →+ ℤ) (v : M) (k : ℤ) (hv : B v v = 2 * k + 1) : M × (ℤ × ℤ) ≃+ M × (ℤ × ℤ) where
  toFun x := (x.1 - x.2.1 • v,
    (x.2.1 - (-(B x.1 v) + (k + 1) * x.2.1 - x.2.2), -(B x.1 v) + (k + 1) * x.2.1 - x.2.2))
  invFun y := (y.1 + (y.2.1 + y.2.2) • v,
    (y.2.1 + y.2.2, -(B y.1 v) - k * y.2.1 - (k + 1) * y.2.2))
  left_inv := by
    rintro ⟨m, α, β⟩
    have h1 : B (m - α • v) v = B m v - α * (2 * k + 1) := by
      rw [map_sub, AddMonoidHom.sub_apply, bz_left, hv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show m - α • v + (α - (-(B m v) + (k + 1) * α - β) + (-(B m v) + (k + 1) * α - β)) • v = m
      rw [sub_add_cancel α, sub_add_cancel]
    · show α - (-(B m v) + (k + 1) * α - β) + (-(B m v) + (k + 1) * α - β) = α
      ring
    · show -(B (m - α • v) v) - k * (α - (-(B m v) + (k + 1) * α - β))
        - (k + 1) * (-(B m v) + (k + 1) * α - β) = β
      rw [h1]
      ring
  right_inv := by
    rintro ⟨a, s, t⟩
    have h1 : B (a + (s + t) • v) v = B a v + (s + t) * (2 * k + 1) := by
      rw [map_add, AddMonoidHom.add_apply, bz_left, hv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show a + (s + t) • v - (s + t) • v = a
      exact add_sub_cancel_right _ _
    · show s + t - (-(B (a + (s + t) • v) v) + (k + 1) * (s + t) - (-(B a v) - k * s - (k + 1) * t)) = s
      rw [h1]
      ring
    · show -(B (a + (s + t) • v) v) + (k + 1) * (s + t) - (-(B a v) - k * s - (k + 1) * t) = t
      rw [h1]
      ring
  map_add' := by
    rintro ⟨m, α, β⟩ ⟨m2, α2, β2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show m + m2 - (α + α2) • v = m - α • v + (m2 - α2 • v)
      rw [add_smul]
      abel
    · show α + α2 - (-(B (m + m2) v) + (k + 1) * (α + α2) - (β + β2))
        = α - (-(B m v) + (k + 1) * α - β) + (α2 - (-(B m2 v) + (k + 1) * α2 - β2))
      rw [map_add, AddMonoidHom.add_apply]
      ring
    · show -(B (m + m2) v) + (k + 1) * (α + α2) - (β + β2)
        = -(B m v) + (k + 1) * α - β + (-(B m2 v) + (k + 1) * α2 - β2)
      rw [map_add, AddMonoidHom.add_apply]
      ring

theorem stab_form (B : M →+ M →+ ℤ) (hs : ∀ x y, B x y = B y x) (v : M) (k : ℤ) (hv : B v v = 2 * k + 1)
    (x y : M × (ℤ × ℤ)) :
    osum (fun x y => B x y) pm (stab B v k hv x) (stab B v k hv y) = osum (fun x y => B x y) hyp x y := by
  obtain ⟨m, α, β⟩ := x
  obtain ⟨m2, α2, β2⟩ := y
  show B (m - α • v) (m2 - α2 • v)
      + ((α - (-(B m v) + (k + 1) * α - β)) * (α2 - (-(B m2 v) + (k + 1) * α2 - β2))
        - (-(B m v) + (k + 1) * α - β) * (-(B m2 v) + (k + 1) * α2 - β2))
    = B m m2 + (α * β2 + β * α2)
  have h1 : B (m - α • v) (m2 - α2 • v) = B m m2 - α2 * B m v - α * B v m2 + α * α2 * B v v := by
    simp only [map_sub, AddMonoidHom.sub_apply, bz_left, bz_right]
    ring
  rw [h1, hs v m2, hv]
  ring

theorem iso_of_odd (B : M →+ M →+ ℤ) (hs : ∀ x y, B x y = B y x) (v : M) (hv : Odd (B v v)) :
    IsoForm (osum (fun x y => B x y) hyp) (osum (fun x y => B x y) pm) := by
  obtain ⟨k, hk⟩ := hv
  exact ⟨stab B v k hk, fun x y => stab_form B hs v k hk x y⟩

theorem not_iso_of_even (B : M → M → ℤ) (he : ∀ v, Even (B v v)) :
    ¬ IsoForm (osum B hyp) (osum B pm) := by
  rintro ⟨e, he2⟩
  have h := he2 (e.symm (0, (1, 0))) (e.symm (0, (1, 0)))
  rw [AddEquiv.apply_symm_apply] at h
  generalize e.symm (0, (1, 0)) = w at h
  obtain ⟨m, α, β⟩ := w
  obtain ⟨r, hr⟩ := he 0
  obtain ⟨q, hq⟩ := he m
  have h2 : B 0 0 + ((1 : ℤ) * 1 - 0 * 0) = B m m + (α * β + β * α) := h
  rw [hr, hq] at h2
  have h3 : (2 : ℤ) ∣ 1 := ⟨q + α * β - r, by linear_combination h2⟩
  omega

theorem not_iso_hyp_pm : ¬ IsoForm hyp pm := by
  rintro ⟨e, he2⟩
  have h := he2 (e.symm (1, 0)) (e.symm (1, 0))
  rw [AddEquiv.apply_symm_apply] at h
  generalize e.symm (1, 0) = w at h
  obtain ⟨α, β⟩ := w
  have h2 : (1 : ℤ) * 1 - 0 * 0 = α * β + β * α := h
  have h3 : (2 : ℤ) ∣ 1 := ⟨α * β, by linear_combination h2⟩
  omega

theorem iso_pos : IsoForm (osum pos hyp) (osum pos pm) := by
  have h := iso_of_odd (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ)
    (fun x y => by rw [AddMonoidHom.mul_apply, AddMonoidHom.mul_apply, mul_comm]) 1
    (by rw [AddMonoidHom.mul_apply]; exact ⟨0, by norm_num⟩)
  exact h

theorem monoid_part (S : Type) [AddCommMonoid S] (a b c : S) (h : a + c = b + c) (hab : a ≠ b) :
    (∀ ι : Type, IsEmpty (S ≃+ (ι →₀ ℕ))) ∧
      ∀ (G : Type) [AddCommGroup G] (f : S →+ G), f a = f b := by
  constructor
  · intro ι
    refine ⟨fun e => hab (e.injective ?_)⟩
    have h2 : e a + e c = e b + e c := by rw [← map_add, ← map_add, h]
    apply Finsupp.ext
    intro i
    have h3 := DFunLike.congr_fun h2 i
    simp only [Finsupp.add_apply] at h3
    omega
  · intro G _ f
    have h2 : f a + f c = f b + f c := by rw [← map_add, ← map_add, h]
    exact add_right_cancel h2

end OMA.P93512

theorem OMA.solution : type_of% @OMA.S_mo_93512.main := by
  refine ⟨?_, OMA.P93512.iso_pos, OMA.P93512.not_iso_hyp_pm, OMA.P93512.monoid_part⟩
  intro M _ B hs
  constructor
  · intro h
    by_contra hno
    have he : ∀ v, Even (B v v) := by
      intro v
      rcases Int.even_or_odd (B v v) with h1 | h1
      · exact h1
      · exact absurd ⟨v, h1⟩ hno
    exact OMA.P93512.not_iso_of_even (fun x y => B x y) he h
  · rintro ⟨v, hv⟩
    exact OMA.P93512.iso_of_odd B hs v hv
