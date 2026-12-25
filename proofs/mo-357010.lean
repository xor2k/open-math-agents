import OMAStatements.S_mo_357010

open OMA.S_mo_357010

namespace OMA.P357010

section Lifts

variable {k G A : Type} [Field k] [Group G] [CommRing A] [Algebra k A] (ρ : G →* (A ≃ₐ[k] A))
  (D : G → Derivation k A A)

theorem lift_fst (g : G) (x : A × A) : (lift ρ D g x).1 = ρ g x.1 := rfl

theorem lift_snd (g : G) (x : A × A) : (lift ρ D g x).2 = ρ g x.2 + D g (ρ g x.1) := rfl

theorem rho_mul (g h : G) (y : A) : ρ (g * h) y = ρ g (ρ h y) := by
  rw [map_mul, AlgEquiv.mul_apply]

theorem lift_mul (g : G) (x y : A × A) :
    lift ρ D g (x.1 * y.1, x.1 * y.2 + x.2 * y.1) =
      ((lift ρ D g x).1 * (lift ρ D g y).1,
        (lift ρ D g x).1 * (lift ρ D g y).2 + (lift ρ D g x).2 * (lift ρ D g y).1) := by
  refine Prod.ext ?_ ?_
  · show ρ g (x.1 * y.1) = ρ g x.1 * ρ g y.1
    exact map_mul _ _ _
  · show ρ g (x.1 * y.2 + x.2 * y.1) + D g (ρ g (x.1 * y.1)) =
      ρ g x.1 * (ρ g y.2 + D g (ρ g y.1)) + (ρ g x.2 + D g (ρ g x.1)) * ρ g y.1
    rw [map_add, map_mul, map_mul, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem lift_action_iff :
    (∀ (g h : G) (x : A × A), lift ρ D (g * h) x = lift ρ D g (lift ρ D h x)) ↔
      ∀ (g h : G) (a : A), D (g * h) a = D g a + ρ g (D h ((ρ g).symm a)) := by
  constructor
  · intro hmul g h a
    have h1 := congrArg Prod.snd (hmul g h ((ρ (g * h)).symm a, 0))
    have e0 : ρ (g * h) ((ρ (g * h)).symm a) = a := (ρ (g * h)).apply_symm_apply a
    have e1 : ρ g (ρ h ((ρ (g * h)).symm a)) = a := by
      rw [← rho_mul]
      exact e0
    have e2 : ρ h ((ρ (g * h)).symm a) = (ρ g).symm a := by
      apply (ρ g).injective
      rw [e1, AlgEquiv.apply_symm_apply]
    rw [lift_snd, lift_snd, lift_snd, lift_fst] at h1
    dsimp only at h1
    rw [map_zero, map_zero, zero_add, zero_add, e0, e1, e2] at h1
    rw [h1, add_comm]
  · intro hco g h x
    refine Prod.ext ?_ ?_
    · rw [lift_fst, lift_fst, lift_fst, rho_mul]
    · rw [lift_snd, lift_snd, lift_snd, lift_fst, hco g h, rho_mul, rho_mul,
        AlgEquiv.symm_apply_apply, map_add]
      abel

theorem shear_lift (E : Derivation k A A) (D' : G → Derivation k A A)
    (hD : ∀ (g : G) (a : A), D' g a = D g a + (E a - ρ g (E ((ρ g).symm a)))) (g : G) (x : A × A) :
    shear E (lift ρ D g (shear (-E) x)) = lift ρ D' g x := by
  refine Prod.ext ?_ ?_
  · rfl
  · show ρ g (x.2 + (-E) x.1) + D g (ρ g x.1) + E (ρ g x.1) = ρ g x.2 + D' g (ρ g x.1)
    rw [hD, AlgEquiv.symm_apply_apply, Derivation.neg_apply, map_add, map_neg]
    abel

end Lifts

section Cohomology

variable {k G M : Type} [Field k] [Group G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
  [SMulCommClass G k M]

theorem cocycle_one (c : G → M) (hc : IsCocycle c) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, one_smul] at h
  have h2 : c 1 + c 1 = c 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem invariant (H : Subgroup G) (f : G → M) (hf : IsCocycle f) (g : G) :
    ∃ m : M, ∀ h ∈ H, g • f (g⁻¹ * h * g) - f h = h • m - m := by
  refine ⟨f g, fun h _ => ?_⟩
  have h1 := hf g (g⁻¹ * h * g)
  have h2 := hf h g
  have e : g * (g⁻¹ * h * g) = h * g := by group
  rw [e, h2] at h1
  have h3 : g • f (g⁻¹ * h * g) = f h + h • f g - f g := by
    rw [h1]
    abel
  rw [h3]
  abel

/-- Subtracting a coboundary so that the cocycle vanishes on H. -/
theorem normCocycle (H : Subgroup G) [hN : H.Normal] (f : G → M) (hf : IsCocycle f) (m : M)
    (hm : ∀ h ∈ H, f h = h • m - m) :
    ∃ c : G → M, IsCocycle c ∧ (∀ g : G, f g = c g + (g • m - m)) ∧
      (∀ g : G, ∀ h ∈ H, c (g * h) = c g) ∧ (∀ g : G, ∀ h ∈ H, h • c g = c g) := by
  have hc : IsCocycle (fun g : G => f g - (g • m - m)) := by
    intro g h
    show f (g * h) - ((g * h) • m - m) = f g - (g • m - m) + g • (f h - (h • m - m))
    rw [hf g h, mul_smul, smul_sub, smul_sub]
    abel
  have hzero : ∀ h ∈ H, f h - (h • m - m) = 0 := fun h hh => by rw [hm h hh, sub_self]
  have hright : ∀ g : G, ∀ h ∈ H, f (g * h) - ((g * h) • m - m) = f g - (g • m - m) := by
    intro g h hh
    have h1 := hc g h
    have h2 : f (g * h) - ((g * h) • m - m) = f g - (g • m - m) + g • (f h - (h • m - m)) := h1
    rw [h2, hzero h hh, smul_zero, add_zero]
  refine ⟨fun g => f g - (g • m - m), hc, fun g => ?_, hright, fun g h hh => ?_⟩
  · show f g = f g - (g • m - m) + (g • m - m)
    abel
  · show h • (f g - (g • m - m)) = f g - (g • m - m)
    have h1 : f (h * g) - ((h * g) • m - m) = f h - (h • m - m) + h • (f g - (g • m - m)) := hc h g
    rw [hzero h hh, zero_add] at h1
    have hconj : g⁻¹ * h * g ∈ H := by
      have h3 := hN.conj_mem h hh g⁻¹
      rwa [inv_inv] at h3
    have h4 := hright g (g⁻¹ * h * g) hconj
    have e : g * (g⁻¹ * h * g) = h * g := by group
    rw [e] at h4
    rw [← h1, h4]

theorem tame (H : Subgroup G) (hidx : (H.index : k) ≠ 0) (c : G → M) (hc : IsCocycle c)
    (hH : ∀ g : G, ∀ h ∈ H, c (g * h) = c g) : ∃ m : M, ∀ g : G, c g = g • m - m := by
  classical
  haveI hfi : H.FiniteIndex := ⟨fun h0 => hidx (by rw [h0]; simp)⟩
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcard : ((Fintype.card (G ⧸ H) : ℕ) : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact hidx
  let cbar : G ⧸ H → M := fun x => Quotient.liftOn' x c (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    have h1 := hH a (a⁻¹ * b) hab
    rw [mul_inv_cancel_left] at h1
    exact h1.symm)
  obtain ⟨S, hS⟩ : ∃ S : M, S = ∑ x : G ⧸ H, cbar x := ⟨_, rfl⟩
  have key : ∀ g : G, S = Fintype.card (G ⧸ H) • c g + g • S := by
    intro g
    have h1 : ∑ x : G ⧸ H, cbar (g • x) = ∑ x : G ⧸ H, cbar x :=
      Equiv.sum_comp (MulAction.toPerm g) cbar
    have h2 : ∀ x : G ⧸ H, cbar (g • x) = c g + g • cbar x := by
      intro x
      induction x using Quotient.inductionOn' with
      | h y => exact hc g y
    calc S = ∑ x : G ⧸ H, cbar (g • x) := by rw [hS, h1]
      _ = ∑ x : G ⧸ H, (c g + g • cbar x) := Finset.sum_congr rfl (fun x _ => h2 x)
      _ = Fintype.card (G ⧸ H) • c g + g • S := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hS, Finset.smul_sum]
  refine ⟨-(((Fintype.card (G ⧸ H) : ℕ) : k)⁻¹ • S), fun g => ?_⟩
  have h4 : ((Fintype.card (G ⧸ H) : ℕ) : k) • c g = S - g • S := by
    rw [Nat.cast_smul_eq_nsmul, eq_sub_iff_add_eq]
    exact (key g).symm
  have h5 : c g = ((Fintype.card (G ⧸ H) : ℕ) : k)⁻¹ • (S - g • S) := by
    rw [← h4, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  rw [smul_neg, smul_comm g (((Fintype.card (G ⧸ H) : ℕ) : k)⁻¹) S, h5, smul_sub]
  abel

end Cohomology

end OMA.P357010

open OMA.P357010

theorem OMA.solution : type_of% @OMA.S_mo_357010.main := by
  refine ⟨?_, ?_⟩
  · intro k G A _ _ _ _ ρ D
    exact ⟨lift_mul ρ D, lift_action_iff ρ D, shear_lift ρ D⟩
  · intro k G M _ _ _ _ _ _ H _ f hf
    refine ⟨invariant H f hf, ?_, ?_⟩
    · constructor
      · rintro ⟨m, hm⟩
        obtain ⟨c, h1, h2, h3, h4⟩ := normCocycle H f hf m hm
        exact ⟨m, c, h1, h2, h3, h4⟩
      · rintro ⟨m, c, h1, h2, h3, -⟩
        refine ⟨m, fun h hh => ?_⟩
        have h5 := h3 1 h hh
        rw [one_mul, cocycle_one c h1] at h5
        rw [h2 h, h5, zero_add]
    · intro hidx hres
      obtain ⟨m, hm⟩ := hres
      obtain ⟨c, h1, h2, h3, -⟩ := normCocycle H f hf m hm
      obtain ⟨m', hm'⟩ := tame (k := k) H hidx c h1 h3
      refine ⟨m' + m, fun g => ?_⟩
      rw [h2 g, hm' g, smul_add]
      abel
