import OMAStatements.S_mo_90011
import Mathlib

namespace OMA.P_mo_90011

open AlgebraicGeometry CategoryTheory OMA.S_mo_90011

private lemma x_ne_zero (k : Type u) [Field k] : (MvPolynomial.X 0 : poly2 k) ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval (fun _ => (1 : k))) h; simp at this

private lemma y_ne_zero (k : Type u) [Field k] : (MvPolynomial.X 1 : poly2 k) ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval (fun _ => (1 : k))) h; simp at this

private lemma xy_ne_zero (k : Type u) [Field k] :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k) ≠ 0 :=
  mul_ne_zero (x_ne_zero k) (y_ne_zero k)

set_option maxHeartbeats 800000 in
private lemma locXY_to_laurent (k : Type u) [Field k] :
    ∃ φ : locXY k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ),
      Function.Injective φ ∧
      (∀ p : poly2 k, ∀ e : ℤ × ℤ, (φ (algebraMap (poly2 k) (locXY k) p)).coeff e =
        if 0 ≤ e.1 ∧ 0 ≤ e.2 then
          MvPolynomial.coeff (Finsupp.single 0 e.1.toNat + Finsupp.single 1 e.2.toNat) p
        else 0) ∧
      (∀ a : locX k, ∀ e : ℤ × ℤ, e.2 < 0 → (φ (mapXtoXY k a)).coeff e = 0) ∧
      (∀ b : locY k, ∀ e : ℤ × ℤ, e.1 < 0 → (φ (mapYtoXY k b)).coeff e = 0) ∧
      (∀ (n : ℕ) (m : ℕ), ∃ z : locXY k,
        φ z = AddMonoidAlgebra.single (-(n : ℤ), -(m : ℤ)) (1 : k) ∧
        ∀ r : poly2 k,
          φ (r • z) = φ (algebraMap (poly2 k) (locXY k) r) *
            AddMonoidAlgebra.single (-(n : ℤ), -(m : ℤ)) (1 : k)) := by
  let ψ0 : poly2 k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ) :=
    MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : k)
      else AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : k)
  letI : Algebra (poly2 k) (AddMonoidAlgebra k (ℤ × ℤ)) := ψ0.toRingHom.toAlgebra
  have hunit_x : IsUnit (ψ0 (MvPolynomial.X 0)) := by
    rw [show ψ0 (MvPolynomial.X 0) = AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : k) by
      simp [ψ0]]
    exact ⟨⟨AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (-1, 0) 1,
      by rw [AddMonoidAlgebra.single_mul_single]; simp only [add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]; rfl,
      by rw [AddMonoidAlgebra.single_mul_single]; simp only [neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]; rfl⟩, rfl⟩
  have hunit_y : IsUnit (ψ0 (MvPolynomial.X 1)) := by
    rw [show ψ0 (MvPolynomial.X 1) = AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : k) by
      simp [ψ0]]
    exact ⟨⟨AddMonoidAlgebra.single (0, 1) 1, AddMonoidAlgebra.single (0, -1) 1,
      by rw [AddMonoidAlgebra.single_mul_single]; simp only [add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]; rfl,
      by rw [AddMonoidAlgebra.single_mul_single]; simp only [neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]; rfl⟩, rfl⟩
  have hunit_xy : ∀ z : Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k),
      IsUnit (ψ0.toRingHom z.1) := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    change IsUnit (ψ0 ((MvPolynomial.X 0 * MvPolynomial.X 1) ^ n))
    rw [map_pow, map_mul]
    exact (hunit_x.mul hunit_y).pow n
  let φ : locXY k →ₐ[poly2 k] AddMonoidAlgebra k (ℤ × ℤ) :=
    { IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k))
        hunit_xy with
      commutes' := fun p => by
        exact IsLocalization.lift_eq hunit_xy p }
  have hψ_mon : ∀ d : Fin 2 →₀ ℕ,
      ψ0 (MvPolynomial.monomial d (1 : k)) = AddMonoidAlgebra.single ((d 0 : ℤ), (d 1 : ℤ)) (1 : k) := by
    intro d
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow]
    simp only [ψ0, MvPolynomial.aeval_X, Fin.isValue, ↓reduceIte, one_ne_zero,
      AddMonoidAlgebra.single_pow, one_pow]
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext <;> simp
  have hψ_coeff : ∀ (p : poly2 k) (e : ℤ × ℤ),
      (ψ0 p).coeff e =
        if 0 ≤ e.1 ∧ 0 ≤ e.2 then
          MvPolynomial.coeff (Finsupp.single 0 e.1.toNat + Finsupp.single 1 e.2.toNat) p
        else 0 := by
    intro p e
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ d : Fin 2 →₀ ℕ,
        (ψ0 (MvPolynomial.monomial d (MvPolynomial.coeff d p))).coeff e =
          if ((d 0 : ℤ), (d 1 : ℤ)) = e then MvPolynomial.coeff d p else 0 := by
      intro d
      have : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
          MvPolynomial.C (MvPolynomial.coeff d p) * MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [this, map_mul, hψ_mon, show ψ0 (MvPolynomial.C (MvPolynomial.coeff d p)) =
        AddMonoidAlgebra.single (0 : ℤ × ℤ) (MvPolynomial.coeff d p) by
          simp [ψ0, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
            AddMonoidAlgebra.smul_single]]
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single]
      simp [Finsupp.single_apply]
    simp_rw [hterm]
    by_cases hnn : 0 ≤ e.1 ∧ 0 ≤ e.2
    · rw [if_pos hnn]
      let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 e.1.toNat + Finsupp.single 1 e.2.toNat
      have hd₀ : ((d₀ 0 : ℤ), (d₀ 1 : ℤ)) = e := by
        ext <;> simp [d₀, hnn.1, hnn.2]
      by_cases hmem : d₀ ∈ p.support
      · rw [Finset.sum_eq_single d₀]
        · rw [if_pos hd₀]
        · intro d _ hne
          rw [if_neg]; intro heq
          apply hne; ext i; fin_cases i
          · have hfst := congrArg Prod.fst heq; dsimp at hfst
            change d 0 = d₀ 0; simp only [d₀, Finsupp.add_apply, Finsupp.single_apply,
              if_true, if_neg (by decide : (1 : Fin 2) ≠ 0), add_zero]; omega
          · have hsnd := congrArg Prod.snd heq; dsimp at hsnd
            change d 1 = d₀ 1; simp only [d₀, Finsupp.add_apply, Finsupp.single_apply,
              if_true, if_neg (by decide : (0 : Fin 2) ≠ 1), zero_add]; omega
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · symm; exact not_not.mp (mt MvPolynomial.mem_support_iff.mpr hmem)
        · intro d hd
          rw [if_neg]; intro heq
          apply hmem
          have hd_eq : d = d₀ := by
            ext i; fin_cases i
            · have hfst := congrArg Prod.fst heq; dsimp at hfst
              change d 0 = d₀ 0; simp only [d₀, Finsupp.add_apply, Finsupp.single_apply,
                if_true, if_neg (by decide : (1 : Fin 2) ≠ 0), add_zero]; omega
            · have hsnd := congrArg Prod.snd heq; dsimp at hsnd
              change d 1 = d₀ 1; simp only [d₀, Finsupp.add_apply, Finsupp.single_apply,
                if_true, if_neg (by decide : (0 : Fin 2) ≠ 1), zero_add]; omega
          rwa [← hd_eq]
    · rw [if_neg hnn]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg]; intro heq; apply hnn
      rw [← heq]; exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  have hψ_inj : Function.Injective ψ0 := by
    intro p q hpq
    ext d
    have h := congrArg (fun z : AddMonoidAlgebra k (ℤ × ℤ) => z.coeff ((d 0 : ℤ), (d 1 : ℤ))) hpq
    rw [hψ_coeff, hψ_coeff, if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩,
      if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩] at h
    convert h using 2 <;> (ext i; fin_cases i <;> simp)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hp⟩ :=
      IsLocalization.surj (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k)) z
    have h0 : ψ0 p = 0 := by
      have := congrArg φ hp
      rw [map_mul, hz, zero_mul] at this
      have hlift : φ (algebraMap (poly2 k) (locXY k) p) = ψ0 p := IsLocalization.lift_eq hunit_xy p
      rw [hlift] at this
      exact this.symm
    have hp0 : p = 0 := hψ_inj (by rwa [map_zero])
    rw [hp0, map_zero] at hp
    have hu := IsLocalization.map_units (R := poly2 k)
      (M := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k)) (locXY k)
      ⟨_, Submonoid.pow_mem _ (Submonoid.mem_powers (MvPolynomial.X 0 * MvPolynomial.X 1)) n⟩
    exact hu.mul_left_eq_zero.mp hp
  have hmul_single_neg : ∀ (n m : ℕ) (z : AddMonoidAlgebra k (ℤ × ℤ)) (e : ℤ × ℤ),
      (z * AddMonoidAlgebra.single (-(n : ℤ), -(m : ℤ)) (1 : k)).coeff e =
        z.coeff (e.1 + n, e.2 + m) := by
    intro n m z e
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
    congr 1; ext <;> simp [sub_eq_add_neg]
  have hinv_x : ∀ n : ℕ, ∃ z : locXY k,
      φ z = AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k) := by
    intro n
    have hunit : IsUnit (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 ^ n)) := by
      rw [map_pow]
      have hxy := IsLocalization.map_units (R := poly2 k)
        (M := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k)) (locXY k)
        ⟨_, Submonoid.mem_powers _⟩
      rw [map_mul] at hxy
      exact (isUnit_of_mul_isUnit_left hxy).pow n
    obtain ⟨w, hw⟩ := hunit
    refine ⟨((w⁻¹ : (locXY k)ˣ) : locXY k), ?_⟩
    have hmul : φ ((w⁻¹ : (locXY k)ˣ) : locXY k) * AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k) = 1 := by
      have h1 : φ (w : locXY k) = AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k) := by
        rw [hw]
        have hlift : φ (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 ^ n)) = ψ0 (MvPolynomial.X 0 ^ n) :=
          IsLocalization.lift_eq hunit_xy _
        rw [hlift, map_pow]
        simp [ψ0, AddMonoidAlgebra.single_pow]
      rw [← h1, ← map_mul, Units.inv_mul, map_one]
    calc φ ((w⁻¹ : (locXY k)ˣ) : locXY k)
        = φ ((w⁻¹ : (locXY k)ˣ) : locXY k) * (AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k) *
            AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k)) := by
          rw [AddMonoidAlgebra.single_mul_single]; simp only [Prod.mk_add_mk, add_neg_cancel, zero_add, add_zero, mul_one]; rw [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, ← AddMonoidAlgebra.one_def, mul_one]
      _ = (φ ((w⁻¹ : (locXY k)ˣ) : locXY k) * AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k)) *
            AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k) := by ring
      _ = AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k) := by rw [hmul, one_mul]
  have hinv_y : ∀ m : ℕ, ∃ z : locXY k,
      φ z = AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k) := by
    intro m
    have hunit : IsUnit (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1 ^ m)) := by
      rw [map_pow]
      have hxy := IsLocalization.map_units (R := poly2 k)
        (M := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k)) (locXY k)
        ⟨_, Submonoid.mem_powers _⟩
      rw [map_mul] at hxy
      exact (isUnit_of_mul_isUnit_right hxy).pow m
    obtain ⟨w, hw⟩ := hunit
    refine ⟨((w⁻¹ : (locXY k)ˣ) : locXY k), ?_⟩
    have hmul : φ ((w⁻¹ : (locXY k)ˣ) : locXY k) * AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k) = 1 := by
      have h1 : φ (w : locXY k) = AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k) := by
        rw [hw]
        have hlift : φ (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1 ^ m)) = ψ0 (MvPolynomial.X 1 ^ m) :=
          IsLocalization.lift_eq hunit_xy _
        rw [hlift, map_pow]
        simp [ψ0, AddMonoidAlgebra.single_pow]
      rw [← h1, ← map_mul, Units.inv_mul, map_one]
    calc φ ((w⁻¹ : (locXY k)ˣ) : locXY k)
        = φ ((w⁻¹ : (locXY k)ˣ) : locXY k) * (AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k) *
            AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k)) := by
          rw [AddMonoidAlgebra.single_mul_single]; simp only [Prod.mk_add_mk, add_neg_cancel, zero_add, add_zero, mul_one]; rw [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, ← AddMonoidAlgebra.one_def, mul_one]
      _ = (φ ((w⁻¹ : (locXY k)ˣ) : locXY k) * AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k)) *
            AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k) := by ring
      _ = AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k) := by rw [hmul, one_mul]
  refine ⟨φ.restrictScalars k, hφ_inj, fun p e => by
      change (φ (algebraMap (poly2 k) (locXY k) p)).coeff e = _
      rw [show φ (algebraMap (poly2 k) (locXY k) p) = ψ0 p from IsLocalization.lift_eq hunit_xy p]
      exact hψ_coeff p e, ?_, ?_, ?_⟩
  · intro a e he2
    obtain ⟨⟨p, ⟨_, ⟨n, rfl⟩⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.X 0 : poly2 k)) a
    have hφa : φ (mapXtoXY k a) = ψ0 p * AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k) := by
      have h1 := congrArg (fun x => φ (mapXtoXY k x)) hp
      rw [map_mul, map_mul] at h1
      have h2 : φ (mapXtoXY k (algebraMap (poly2 k) (locX k) (MvPolynomial.X 0 ^ n))) =
          AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k) := by
        rw [show mapXtoXY k (algebraMap (poly2 k) (locX k) (MvPolynomial.X 0 ^ n)) =
            algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 ^ n) from IsLocalization.lift_eq _ _]
        rw [show φ (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 ^ n)) = ψ0 (MvPolynomial.X 0 ^ n) from
          IsLocalization.lift_eq hunit_xy _, map_pow]
        simp [ψ0, AddMonoidAlgebra.single_pow]
      have h3 : φ (mapXtoXY k (algebraMap (poly2 k) (locX k) p)) = ψ0 p := by
        rw [show mapXtoXY k (algebraMap (poly2 k) (locX k) p) =
            algebraMap (poly2 k) (locXY k) p from IsLocalization.lift_eq _ _]
        exact IsLocalization.lift_eq hunit_xy p
      rw [h2, h3] at h1
      calc φ (mapXtoXY k a)
          = φ (mapXtoXY k a) * (AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k) *
              AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k)) := by
            rw [AddMonoidAlgebra.single_mul_single]; simp only [Prod.mk_add_mk, add_neg_cancel, zero_add, add_zero, mul_one]; rw [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, ← AddMonoidAlgebra.one_def, mul_one]
        _ = (φ (mapXtoXY k a) * AddMonoidAlgebra.single ((n : ℤ), (0 : ℤ)) (1 : k)) *
              AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k) := by ring
        _ = ψ0 p * AddMonoidAlgebra.single (-(n : ℤ), (0 : ℤ)) (1 : k) := by rw [h1]
    change (φ (mapXtoXY k a)).coeff e = 0
    rw [hφa, show (0 : ℤ) = -((0 : ℕ) : ℤ) by simp, hmul_single_neg, hψ_coeff, if_neg (by omega)]
  · intro b e he1
    obtain ⟨⟨p, ⟨_, ⟨m, rfl⟩⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.X 1 : poly2 k)) b
    have hφb : φ (mapYtoXY k b) = ψ0 p * AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k) := by
      have h1 := congrArg (fun x => φ (mapYtoXY k x)) hp
      rw [map_mul, map_mul] at h1
      have h2 : φ (mapYtoXY k (algebraMap (poly2 k) (locY k) (MvPolynomial.X 1 ^ m))) =
          AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k) := by
        rw [show mapYtoXY k (algebraMap (poly2 k) (locY k) (MvPolynomial.X 1 ^ m)) =
            algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1 ^ m) from IsLocalization.lift_eq _ _]
        rw [show φ (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1 ^ m)) = ψ0 (MvPolynomial.X 1 ^ m) from
          IsLocalization.lift_eq hunit_xy _, map_pow]
        simp [ψ0, AddMonoidAlgebra.single_pow]
      have h3 : φ (mapYtoXY k (algebraMap (poly2 k) (locY k) p)) = ψ0 p := by
        rw [show mapYtoXY k (algebraMap (poly2 k) (locY k) p) =
            algebraMap (poly2 k) (locXY k) p from IsLocalization.lift_eq _ _]
        exact IsLocalization.lift_eq hunit_xy p
      rw [h2, h3] at h1
      calc φ (mapYtoXY k b)
          = φ (mapYtoXY k b) * (AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k) *
              AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k)) := by
            rw [AddMonoidAlgebra.single_mul_single]; simp only [Prod.mk_add_mk, add_neg_cancel, zero_add, add_zero, mul_one]; rw [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, ← AddMonoidAlgebra.one_def, mul_one]
        _ = (φ (mapYtoXY k b) * AddMonoidAlgebra.single ((0 : ℤ), (m : ℤ)) (1 : k)) *
              AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k) := by ring
        _ = ψ0 p * AddMonoidAlgebra.single ((0 : ℤ), -(m : ℤ)) (1 : k) := by rw [h1]
    change (φ (mapYtoXY k b)).coeff e = 0
    rw [hφb, show (0 : ℤ) = -((0 : ℕ) : ℤ) by simp, hmul_single_neg, hψ_coeff, if_neg (by omega)]
  · intro n m
    obtain ⟨zx, hzx⟩ := hinv_x n
    obtain ⟨zy, hzy⟩ := hinv_y m
    refine ⟨zx * zy, ?_, fun r => ?_⟩
    · change φ (zx * zy) = _
      rw [map_mul, hzx, hzy, AddMonoidAlgebra.single_mul_single]; simp
    · change φ (r • (zx * zy)) =
        φ (algebraMap (poly2 k) (locXY k) r) * _
      rw [Algebra.smul_def, map_mul, map_mul, hzx, hzy, AddMonoidAlgebra.single_mul_single]; simp

private lemma not_finite_loc_away {S : Type u} [CommRing S] [IsDomain S]
    (f : S) (hf0 : f ≠ 0) (hnu : ¬ IsUnit f) :
    ¬ Module.Finite S (Localization.Away f) := by
  intro hfin
  obtain ⟨T, hT⟩ := hfin.fg_top
  have hden : ∀ x : Localization.Away f, ∃ n : ℕ, ∃ s : S,
      x * algebraMap S (Localization.Away f) (f ^ n) = algebraMap S (Localization.Away f) s := by
    intro x
    obtain ⟨⟨s, ⟨_, ⟨n, rfl⟩⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) x
    exact ⟨n, s, hs⟩
  let deg : Localization.Away f → ℕ := fun x => (hden x).choose
  let N : ℕ := T.sup deg
  have hinv_mem : ∀ x ∈ Submodule.span S (T : Set (Localization.Away f)),
      ∃ s : S, x * algebraMap S (Localization.Away f) (f ^ N) = algebraMap S (Localization.Away f) s := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro t ht
      have hle : deg t ≤ N := Finset.le_sup (f := deg) ht
      obtain ⟨s, hs⟩ := (hden t).choose_spec
      refine ⟨s * f ^ (N - deg t), ?_⟩
      calc t * algebraMap S (Localization.Away f) (f ^ N)
          = t * algebraMap S (Localization.Away f) (f ^ (deg t + (N - deg t))) := by
            congr 2; rw [Nat.add_sub_of_le hle]
        _ = (t * algebraMap S (Localization.Away f) (f ^ deg t)) *
              algebraMap S (Localization.Away f) (f ^ (N - deg t)) := by
            rw [pow_add, map_mul, mul_assoc]
        _ = algebraMap S (Localization.Away f) (s * f ^ (N - deg t)) := by
            rw [hs, map_mul]
    · exact ⟨0, by simp⟩
    · intro a b _ _ ⟨sa, hsa⟩ ⟨sb, hsb⟩
      exact ⟨sa + sb, by rw [add_mul, hsa, hsb, map_add]⟩
    · intro r a _ ⟨sa, hsa⟩
      exact ⟨r * sa, by
        rw [Algebra.smul_def, mul_assoc, hsa, map_mul]⟩
  have hunit : IsUnit (algebraMap S (Localization.Away f) (f ^ (N + 1))) :=
    IsLocalization.map_units (Localization.Away f) ⟨_, Submonoid.pow_mem _ (Submonoid.mem_powers f) (N + 1)⟩
  obtain ⟨w, hw⟩ := hunit
  have hmem : ((w⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) ∈ Submodule.span S (T : Set (Localization.Away f)) := by
    rw [hT]; exact Submodule.mem_top
  obtain ⟨s, hs⟩ := hinv_mem ((w⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) hmem
  have hmul : f * s = 1 := by
    apply IsLocalization.injective (Localization.Away f)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf0))
    rw [map_mul, map_one, ← hs, ← mul_assoc]
    have : algebraMap S (Localization.Away f) f * ((w⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) *
        algebraMap S (Localization.Away f) (f ^ N) =
        (w : Localization.Away f) * ((w⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) := by
      rw [hw, pow_succ, map_mul]; ring
    rw [this, Units.mul_inv]
  exact hnu ⟨⟨f, s, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

end OMA.P_mo_90011

open AlgebraicGeometry CategoryTheory in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_90011.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    let X := OMA.S_mo_90011.punctA2 k
    let R := OMA.S_mo_90011.poly2 k
    have hxne := OMA.P_mo_90011.x_ne_zero k
    have hyne := OMA.P_mo_90011.y_ne_zero k
    have hxyne := OMA.P_mo_90011.xy_ne_zero k
    have hnot_proper_iota : ¬ AlgebraicGeometry.IsProper X.ι := by
      intro hp
      have hcl : IsClosedMap X.ι.base := by
        have := hp
        exact X.ι.isClosedMap
      have hrange_cl : IsClosed (Set.range X.ι.base) := by
        simpa using hcl Set.univ isClosed_univ
      let m0 : Ideal R := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}
      have hm0_max : m0.IsMaximal := by
        let ev0 : R →+* k := MvPolynomial.eval₂Hom (RingHom.id k) 0
        have hsurj : Function.Surjective ev0 := fun c => ⟨MvPolynomial.C c, by
          change MvPolynomial.eval₂ (RingHom.id k) 0 (MvPolynomial.C c) = c
          exact MvPolynomial.eval₂_C _ _ c⟩
        have hker : RingHom.ker ev0 = m0 := by
          apply le_antisymm
          · intro p hp
            rw [RingHom.mem_ker] at hp
            rw [MvPolynomial.as_sum p]
            refine sum_mem fun d hd => ?_
            have hd0 : d ≠ 0 := by
              intro h; subst h
              have hc : MvPolynomial.coeff 0 p = 0 := by
                have := hp
                change MvPolynomial.eval₂ (RingHom.id k) 0 p = 0 at this
                rw [MvPolynomial.eval₂_eq', Finset.sum_eq_single 0] at this
                · simpa using this
                · intro d' _ hd'
                  have hne' : ∃ i, d' i ≠ 0 := by
                    by_contra h; push Not at h; exact hd' (Finsupp.ext h)
                  obtain ⟨i, hi⟩ := hne'
                  rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
                · intro h0s
                  simp [not_not.mp (mt MvPolynomial.mem_support_iff.mpr h0s)]
              exact (MvPolynomial.mem_support_iff.mp hd) hc
            have hpos : ∃ i : Fin 2, d i ≠ 0 := by
              by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
            obtain ⟨i, hi⟩ := hpos
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
            fin_cases i
            · change d 0 ≠ 0 at hi
              rw [show d 0 = 1 + (d 0 - 1) by have := Nat.pos_of_ne_zero hi; omega, pow_add, pow_one]
              exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
                (Ideal.subset_span (by simp))))
            · change d 1 ≠ 0 at hi
              rw [show d 1 = 1 + (d 1 - 1) by have := Nat.pos_of_ne_zero hi; omega, pow_add, pow_one]
              exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
                (Ideal.subset_span (by simp))))
          · rw [Ideal.span_le]
            rintro _ (rfl | rfl)
            · change MvPolynomial.eval₂ (RingHom.id k) 0 (MvPolynomial.X 0) = 0
              exact MvPolynomial.eval₂_X _ _ 0
            · change MvPolynomial.eval₂ (RingHom.id k) 0 (MvPolynomial.X 1) = 0
              exact MvPolynomial.eval₂_X _ _ 1
        rw [← hker]
        exact RingHom.ker_isMaximal_of_surjective ev0 hsurj
      let pt0 : PrimeSpectrum R := ⟨m0, hm0_max.isPrime⟩
      have hnot_mem : pt0 ∉ Set.range X.ι.base := by
        rw [X.range_ι]
        rintro (hx | hy)
        · exact hx (Ideal.subset_span (by simp))
        · exact hy (Ideal.subset_span (by simp))
      have hgen_mem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ Set.range X.ι.base := by
        rw [X.range_ι]
        exact Or.inl (by change MvPolynomial.X 0 ≠ 0; exact hxne)
      obtain ⟨s, hs_sub, hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.open_iff_eq_sUnion.mp
        hrange_cl.isOpen_compl
      have hpt : pt0 ∈ (Set.range X.ι.base)ᶜ := hnot_mem
      rw [hs] at hpt
      obtain ⟨w, hws, hfm⟩ := hpt
      obtain ⟨f, rfl⟩ := hs_sub hws
      have hgen_in : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ (Set.range X.ι.base)ᶜ := by
        rw [hs]
        refine ⟨PrimeSpectrum.basicOpen f, hws, ?_⟩
        intro hf0
        exact hfm (by change f ∈ m0; rw [Ideal.mem_bot.mp hf0]; exact m0.zero_mem)
      exact hgen_in hgen_mem
    obtain ⟨φ, hφ_inj, hφ_poly, hφ_X, hφ_Y, hφ_neg⟩ := OMA.P_mo_90011.locXY_to_laurent k
    have hhartogs_alg : Function.Bijective (fun p : R =>
        (⟨(algebraMap R (OMA.S_mo_90011.locX k) p,
           algebraMap R (OMA.S_mo_90011.locY k) p),
          by change OMA.S_mo_90011.mapXtoXY k (algebraMap R _ p) -
              OMA.S_mo_90011.mapYtoXY k (algebraMap R _ p) = 0
             simp [OMA.S_mo_90011.mapXtoXY, OMA.S_mo_90011.mapYtoXY]⟩ : OMA.S_mo_90011.cechH0 k)) := by
      constructor
      · intro p q hpq
        have h1 : algebraMap R (OMA.S_mo_90011.locX k) p = algebraMap R (OMA.S_mo_90011.locX k) q := by
          simpa using congrArg (fun z => z.1.1) hpq
        exact IsLocalization.injective (OMA.S_mo_90011.locX k)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hxne)) h1
      · rintro ⟨⟨a, b⟩, hab'⟩
        have hab : OMA.S_mo_90011.mapXtoXY k a = OMA.S_mo_90011.mapYtoXY k b :=
          sub_eq_zero.mp (by simpa [OMA.S_mo_90011.cechH0] using hab')
        let z := φ (OMA.S_mo_90011.mapXtoXY k a)
        have hsupp_nn : ∀ e : ℤ × ℤ, e ∈ z.coeff.support → 0 ≤ e.1 ∧ 0 ≤ e.2 := by
          intro e he
          have hne : z.coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
          constructor
          · by_contra hlt; push Not at hlt
            apply hne; dsimp only [z]; rw [hab]; exact hφ_Y b e hlt
          · by_contra hlt; push Not at hlt
            apply hne; exact hφ_X a e hlt
        let p : R := ∑ e ∈ z.coeff.support,
          MvPolynomial.monomial (Finsupp.single 0 e.1.toNat + Finsupp.single 1 e.2.toNat) (z.coeff e)
        have hφp : φ (algebraMap R (OMA.S_mo_90011.locXY k) p) = z := by
          ext e
          rw [hφ_poly]
          by_cases hnn : 0 ≤ e.1 ∧ 0 ≤ e.2
          · rw [if_pos hnn]
            change MvPolynomial.coeff _ (∑ e' ∈ z.coeff.support, _) = _
            rw [MvPolynomial.coeff_sum]
            simp_rw [MvPolynomial.coeff_monomial]
            by_cases he : e ∈ z.coeff.support
            · rw [Finset.sum_eq_single e]
              · simp
              · intro e' he' hne
                rw [if_neg]; intro heq; apply hne
                have hnn' := hsupp_nn e' he'
                ext
                · have := congrArg (fun d => d 0) heq; simp at this; omega
                · have := congrArg (fun d => d 1) heq; simp at this; omega
              · intro h; exact absurd he h
            · rw [Finset.sum_eq_zero]
              · symm; exact not_not.mp (mt Finsupp.mem_support_iff.mpr he)
              · intro e' he'
                rw [if_neg]; intro heq; apply he
                have hnn' := hsupp_nn e' he'
                convert he' using 1; ext
                · have := congrArg (fun d => d 0) heq; simp at this; omega
                · have := congrArg (fun d => d 1) heq; simp at this; omega
          · rw [if_neg hnn]
            symm; exact not_not.mp fun hne => hnn (hsupp_nn e (Finsupp.mem_support_iff.mpr hne))
        have hloc_eq : algebraMap R (OMA.S_mo_90011.locXY k) p = OMA.S_mo_90011.mapXtoXY k a :=
          hφ_inj hφp
        have hinj_x : Function.Injective (OMA.S_mo_90011.mapXtoXY k) := by
          rw [injective_iff_map_eq_zero]
          intro u hu
          obtain ⟨⟨r, ⟨_, ⟨n, rfl⟩⟩⟩, hr⟩ :=
            IsLocalization.surj (Submonoid.powers (MvPolynomial.X 0 : R)) u
          have hr0 : algebraMap R (OMA.S_mo_90011.locXY k) r = 0 := by
            have := congrArg (OMA.S_mo_90011.mapXtoXY k) hr
            rw [map_mul, hu, zero_mul, show OMA.S_mo_90011.mapXtoXY k (algebraMap R _ r) =
              algebraMap R (OMA.S_mo_90011.locXY k) r from IsLocalization.lift_eq _ _] at this
            exact this.symm
          have hr0' : r = 0 := IsLocalization.injective (OMA.S_mo_90011.locXY k)
            (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hxyne)) (by rwa [map_zero])
          rw [hr0', map_zero] at hr
          have hu0 := IsLocalization.map_units (R := R) (M := Submonoid.powers (MvPolynomial.X 0 : R))
            (OMA.S_mo_90011.locX k) ⟨_, Submonoid.pow_mem _ (Submonoid.mem_powers (MvPolynomial.X 0 : R)) n⟩
          exact hu0.mul_left_eq_zero.mp hr
        have hinj_y : Function.Injective (OMA.S_mo_90011.mapYtoXY k) := by
          rw [injective_iff_map_eq_zero]
          intro u hu
          obtain ⟨⟨r, ⟨_, ⟨m, rfl⟩⟩⟩, hr⟩ :=
            IsLocalization.surj (Submonoid.powers (MvPolynomial.X 1 : R)) u
          have hr0 : algebraMap R (OMA.S_mo_90011.locXY k) r = 0 := by
            have := congrArg (OMA.S_mo_90011.mapYtoXY k) hr
            rw [map_mul, hu, zero_mul, show OMA.S_mo_90011.mapYtoXY k (algebraMap R _ r) =
              algebraMap R (OMA.S_mo_90011.locXY k) r from IsLocalization.lift_eq _ _] at this
            exact this.symm
          have hr0' : r = 0 := IsLocalization.injective (OMA.S_mo_90011.locXY k)
            (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hxyne)) (by rwa [map_zero])
          rw [hr0', map_zero] at hr
          have hu0 := IsLocalization.map_units (R := R) (M := Submonoid.powers (MvPolynomial.X 1 : R))
            (OMA.S_mo_90011.locY k) ⟨_, Submonoid.pow_mem _ (Submonoid.mem_powers (MvPolynomial.X 1 : R)) m⟩
          exact hu0.mul_left_eq_zero.mp hr
        refine ⟨p, Subtype.ext (Prod.ext ?_ ?_)⟩
        · apply hinj_x; simpa using hloc_eq
        · apply hinj_y; simpa [hab] using hloc_eq
    have hH0_fin : Module.Finite R (OMA.S_mo_90011.cechH0 k) := by
      let f : R →ₗ[R] OMA.S_mo_90011.cechH0 k :=
        { toFun := fun p => ⟨(algebraMap R _ p, algebraMap R _ p), by
            change OMA.S_mo_90011.mapXtoXY k _ - OMA.S_mo_90011.mapYtoXY k _ = 0; simp⟩
          map_add' := fun _ _ => by ext <;> simp
          map_smul' := fun _ _ => by ext <;> simp [Algebra.smul_def] }
      have hsurj : Function.Surjective f := fun y =>
        let ⟨p, hp⟩ := hhartogs_alg.2 y
        ⟨p, by simpa [f] using hp⟩
      exact Module.Finite.of_surjective f hsurj
    have hH1_not_fin : ¬ Module.Finite R (OMA.S_mo_90011.locXY k ⧸
        ((OMA.S_mo_90011.mapXtoXY k).toLinearMap.range ⊔
         (OMA.S_mo_90011.mapYtoXY k).toLinearMap.range)) := by
      intro hfin
      obtain ⟨T, hT⟩ := hfin.fg_top
      have hrep : ∀ q : OMA.S_mo_90011.locXY k ⧸
          ((OMA.S_mo_90011.mapXtoXY k).toLinearMap.range ⊔
           (OMA.S_mo_90011.mapYtoXY k).toLinearMap.range),
          ∃ z : OMA.S_mo_90011.locXY k, Submodule.Quotient.mk z = q :=
        Submodule.mkQ_surjective _
      have hbound : ∀ t : T, ∃ N : ℕ, ∀ e : ℤ × ℤ, e.1 < -(N : ℤ) →
          (φ (hrep t.1).choose).coeff e = 0 := by
        intro t
        refine ⟨(φ (hrep t.1).choose).coeff.support.sup (fun e => (-e.1).toNat), fun e he => ?_⟩
        by_contra hne
        have hle := Finset.le_sup (f := fun e : ℤ × ℤ => (-e.1).toNat)
          (Finsupp.mem_support_iff.mpr hne)
        omega
      let N : ℕ := T.attach.sup (fun t => (hbound t).choose)
      let xPow : R := MvPolynomial.X 0 ^ N
      have hxPow_single : φ (algebraMap R (OMA.S_mo_90011.locXY k) xPow) =
          AddMonoidAlgebra.single ((N : ℤ), (0 : ℤ)) (1 : k) := by
        ext e'
        rw [hφ_poly, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hcx : ∀ d : Fin 2 →₀ ℕ, MvPolynomial.coeff d (MvPolynomial.X 0 ^ N : R) =
            if Finsupp.single 0 N = d then 1 else 0 := fun d => by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases hnn : 0 ≤ e'.1 ∧ 0 ≤ e'.2
        · rw [if_pos hnn, hcx]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; ext
            · have := congrArg (fun d => d 0) h1; simp at this; omega
            · have := congrArg (fun d => d 1) h1; simp at this; omega
          · exfalso; apply h1; ext i
            rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
            · have hfst := congrArg Prod.fst h2; dsimp at hfst; simp [Finsupp.single_apply]; omega
            · have hsnd := congrArg Prod.snd h2; dsimp at hsnd; simp [Finsupp.single_apply]; omega
          · rfl
        · rw [if_neg hnn, if_neg]
          intro h2; apply hnn; rw [← h2]; exact ⟨Int.natCast_nonneg _, le_refl (0 : ℤ)⟩
      have hxPow_vanish : ∀ w ∈ Submodule.span R (↑T : Set (OMA.S_mo_90011.locXY k ⧸ (OMA.S_mo_90011.mapXtoXY k).toLinearMap.range ⊔ (OMA.S_mo_90011.mapYtoXY k).toLinearMap.range)),
          ∃ z : OMA.S_mo_90011.locXY k,
            Submodule.Quotient.mk z = xPow • w ∧
            ∀ e : ℤ × ℤ, e.1 < 0 → (φ z).coeff e = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro t ht
          let z0 := (hrep t).choose
          have hz0 : Submodule.Quotient.mk z0 = t := (hrep t).choose_spec
          have hN_t : (hbound ⟨t, ht⟩).choose ≤ N :=
            Finset.le_sup (f := fun t' : T => (hbound t').choose) (Finset.mem_attach T ⟨t, ht⟩)
          refine ⟨xPow • z0, by rw [← hz0, Submodule.Quotient.mk_smul], fun e he => ?_⟩
          have hmul : φ (xPow • z0) =
              φ (algebraMap R (OMA.S_mo_90011.locXY k) xPow) * φ z0 := by
            rw [Algebra.smul_def, map_mul]
          rw [hmul, hxPow_single, mul_comm, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
          exact (hbound ⟨t, ht⟩).choose_spec (e - ((N : ℤ), (0 : ℤ))) (by
            change e.1 - (N : ℤ) < -(hbound ⟨t, ht⟩).choose; omega)
        · exact ⟨0, by simp, fun _ _ => by simp⟩
        · intro a b _ _ ⟨za, hza, hva⟩ ⟨zb, hzb, hvb⟩
          exact ⟨za + zb, by rw [smul_add, ← hza, ← hzb]; rfl,
            fun e he => by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hva e he, hvb e he, add_zero]⟩
        · intro r a _ ⟨za, hza, hva⟩
          refine ⟨r • za, by rw [smul_comm, ← hza, Submodule.Quotient.mk_smul], fun e he => ?_⟩
          have hmul : φ (r • za) = φ (algebraMap R (OMA.S_mo_90011.locXY k) r) * φ za := by
            rw [Algebra.smul_def, map_mul]
          rw [hmul, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
          refine Finset.sum_eq_zero fun m₁ _ => ?_
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun m₂ _ => ?_
          split_ifs with hsum
          · by_cases h1 : m₁.1 < 0
            · rw [hφ_poly, if_neg (by omega), zero_mul]
            · rw [hva m₂ (by have := congrArg Prod.fst hsum; dsimp at *; omega), mul_zero]
          · rfl
      obtain ⟨zBad, hzBad, hzBad_smul⟩ := hφ_neg (N + 1) 1
      have hmem : (Submodule.Quotient.mk zBad : _) ∈
          Submodule.span R (↑T : Set (OMA.S_mo_90011.locXY k ⧸
            (OMA.S_mo_90011.mapXtoXY k).toLinearMap.range ⊔
            (OMA.S_mo_90011.mapYtoXY k).toLinearMap.range)) := by
        rw [hT]; exact Submodule.mem_top
      obtain ⟨zGood, hzGood, hvan⟩ := hxPow_vanish _ hmem
      have hdiff_mem : xPow • zBad - zGood ∈
          (OMA.S_mo_90011.mapXtoXY k).toLinearMap.range ⊔
          (OMA.S_mo_90011.mapYtoXY k).toLinearMap.range := by
        have hq : Submodule.Quotient.mk (xPow • zBad - zGood) =
            (0 : OMA.S_mo_90011.locXY k ⧸
              ((OMA.S_mo_90011.mapXtoXY k).toLinearMap.range ⊔
               (OMA.S_mo_90011.mapYtoXY k).toLinearMap.range)) := by
          rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hzGood, sub_self]
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      rw [Submodule.mem_sup] at hdiff_mem
      obtain ⟨_, ⟨ax, rfl⟩, _, ⟨by_, rfl⟩, hab⟩ := hdiff_mem
      have hcoeff_lhs : (φ (xPow • zBad - zGood)).coeff (-1, -1) = 1 := by
        rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hvan (-1, -1) (by norm_num), sub_zero, hzBad_smul, hxPow_single]
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single]
        simp only [Prod.mk_add_mk, mul_one, zero_add]
        have heq_p : ((N : ℤ) + -(↑(N + 1) : ℤ), -(↑(1 : ℕ) : ℤ)) = (-1, -1) := by ext <;> push_cast <;> omega
        rw [heq_p]; simp
      have hcoeff_rhs : (φ ((OMA.S_mo_90011.mapXtoXY k).toLinearMap ax + (OMA.S_mo_90011.mapYtoXY k).toLinearMap by_)).coeff (-1, -1) = 0 := by
        change (φ (OMA.S_mo_90011.mapXtoXY k ax + OMA.S_mo_90011.mapYtoXY k by_)).coeff (-1, -1) = 0
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hφ_X ax (-1, -1) (by norm_num),
          hφ_Y by_ (-1, -1) (by norm_num), add_zero]
      have h10 : (1 : k) = 0 := by
        rw [← hcoeff_lhs, ← hab, hcoeff_rhs]
      exact one_ne_zero h10
    have hbij_gamma : Function.Bijective (OMA.S_mo_90011.resToPunctA2 k).hom := by
      let R' : CommRingCat := CommRingCat.of R
      let xR : R' := (MvPolynomial.X 0 : R)
      let yR : R' := (MvPolynomial.X 1 : R)
      let U0 : (OMA.S_mo_90011.A2 k).Opens := PrimeSpectrum.basicOpen xR
      let U1 : (OMA.S_mo_90011.A2 k).Opens := PrimeSpectrum.basicOpen yR
      let Uxy : (OMA.S_mo_90011.A2 k).Opens := PrimeSpectrum.basicOpen (xR * yR)
      have hU01 : U0 ⊓ U1 = Uxy := (PrimeSpectrum.basicOpen_mul xR yR).symm
      let iso0 : U0.toScheme ≅ Spec (CommRingCat.of (OMA.S_mo_90011.locX k)) :=
        basicOpenIsoSpecAway (R := R') xR
      let iso1 : U1.toScheme ≅ Spec (CommRingCat.of (OMA.S_mo_90011.locY k)) :=
        basicOpenIsoSpecAway (R := R') yR
      let iso01 : Uxy.toScheme ≅ Spec (CommRingCat.of (OMA.S_mo_90011.locXY k)) :=
        basicOpenIsoSpecAway (R := R') (xR * yR)
      let e0 : CommRingCat.of (OMA.S_mo_90011.locX k) ≅ Γ(OMA.S_mo_90011.A2 k, U0) :=
        (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso iso0.op ≪≫ U0.topIso
      let e1 : CommRingCat.of (OMA.S_mo_90011.locY k) ≅ Γ(OMA.S_mo_90011.A2 k, U1) :=
        (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso iso1.op ≪≫ U1.topIso
      let e01 : CommRingCat.of (OMA.S_mo_90011.locXY k) ≅ Γ(OMA.S_mo_90011.A2 k, Uxy) :=
        (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso iso01.op ≪≫ Uxy.topIso
      have hcomp_res : ∀ (f : R') (U : (OMA.S_mo_90011.A2 k).Opens)
          (_hU : U = PrimeSpectrum.basicOpen f) (iso : U.toScheme ≅ Spec (CommRingCat.of (Localization.Away f)))
          (hiso : iso.inv ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
          (e : CommRingCat.of (Localization.Away f) ≅ Γ(OMA.S_mo_90011.A2 k, U))
          (he : e.inv = U.topIso.inv ≫ iso.inv.appTop ≫ (Scheme.ΓSpecIso _).hom),
          (Scheme.ΓSpecIso R').inv ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ e.inv =
            CommRingCat.ofHom (algebraMap R (Localization.Away f)) := by
        intro f U _ iso hiso e he
        rw [he, ← Category.assoc, ← Category.assoc]
        have h1 : (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv =
            U.ι.appTop := by
          simp only [Scheme.Opens.ι_appTop, ← Functor.map_comp]; congr 1
        rw [Category.assoc (Scheme.ΓSpecIso R').inv, h1, Category.assoc,
          ← Category.assoc U.ι.appTop, ← Scheme.Hom.comp_appTop, hiso,
          ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      have hres0 : (OMA.S_mo_90011.resToPunctA2 k) ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_sup_left : U0 ≤ X)).op ≫ e0.inv =
          CommRingCat.ofHom (algebraMap R (OMA.S_mo_90011.locX k)) := by
        have hmc : (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_top : X ≤ ⊤)).op ≫
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_sup_left : U0 ≤ X)).op =
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_top : U0 ≤ ⊤)).op :=
          (Functor.map_comp _ _ _).symm
        rw [OMA.S_mo_90011.resToPunctA2, Category.assoc, ← Category.assoc _ _ e0.inv, hmc]
        exact hcomp_res xR U0 rfl iso0 (by
          rw [← basicOpenIsoSpecAway_hom_SpecMap (R := R') xR, Iso.inv_hom_id_assoc]) e0 rfl
      have hres1 : (OMA.S_mo_90011.resToPunctA2 k) ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_sup_right : U1 ≤ X)).op ≫ e1.inv =
          CommRingCat.ofHom (algebraMap R (OMA.S_mo_90011.locY k)) := by
        have hmc : (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_top : X ≤ ⊤)).op ≫
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_sup_right : U1 ≤ X)).op =
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (le_top : U1 ≤ ⊤)).op :=
          (Functor.map_comp _ _ _).symm
        rw [OMA.S_mo_90011.resToPunctA2, Category.assoc, ← Category.assoc _ _ e1.inv, hmc]
        exact hcomp_res yR U1 rfl iso1 (by
          rw [← basicOpenIsoSpecAway_hom_SpecMap (R := R') yR, Iso.inv_hom_id_assoc]) e1 rfl
      have hxy_le0 : Uxy ≤ U0 := by rw [← hU01]; exact inf_le_left
      have hxy_le1 : Uxy ≤ U1 := by rw [← hU01]; exact inf_le_right
      have hmap0 : e0.hom ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op ≫ e01.inv =
          CommRingCat.ofHom (OMA.S_mo_90011.mapXtoXY k).toRingHom := by
        have hloc := basicOpenIsoSpecAway_inv_homOfLE (R := R') xR yR (xR * yR) rfl
        have htop : U0.topIso.hom ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op ≫ Uxy.topIso.inv =
            ((OMA.S_mo_90011.A2 k).homOfLE hxy_le0).appTop := by
          simp only [Scheme.homOfLE_appTop, ← Functor.map_comp_assoc, ← Functor.map_comp]; congr 1
        change ((Scheme.ΓSpecIso _).inv ≫ iso0.hom.appTop ≫ U0.topIso.hom) ≫
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op ≫
            (Uxy.topIso.inv ≫ iso01.inv.appTop ≫ (Scheme.ΓSpecIso _).hom) = _
        have hassoc : ((Scheme.ΓSpecIso _).inv ≫ iso0.hom.appTop ≫ U0.topIso.hom) ≫
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op ≫
            (Uxy.topIso.inv ≫ iso01.inv.appTop ≫ (Scheme.ΓSpecIso _).hom) =
            (Scheme.ΓSpecIso _).inv ≫ iso0.hom.appTop ≫
              (U0.topIso.hom ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op ≫ Uxy.topIso.inv) ≫
              iso01.inv.appTop ≫ (Scheme.ΓSpecIso _).hom := by simp only [Category.assoc]
        have hloc' : iso01.inv ≫ (OMA.S_mo_90011.A2 k).homOfLE hxy_le0 =
            Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight xR yR)) ≫ iso0.inv := hloc
        have hmid : iso0.hom.appTop ≫ (iso01.inv ≫ (OMA.S_mo_90011.A2 k).homOfLE hxy_le0).appTop =
            (Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight xR yR))).appTop := by
          rw [hloc', ← Scheme.Hom.comp_appTop, Category.assoc, iso0.inv_hom_id, Category.comp_id]
        rw [hassoc, htop, ← Category.assoc _ iso01.inv.appTop, ← Scheme.Hom.comp_appTop,
          ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, hmid]
        rw [show (Scheme.ΓSpecIso _).inv ≫ (Spec.map _).appTop ≫ (Scheme.ΓSpecIso _).hom =
          CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight xR yR) by
            rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
              Iso.inv_hom_id, Category.comp_id]]
        apply CommRingCat.hom_ext
        apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : R))
        refine RingHom.ext fun r => ?_
        have hl := IsLocalization.Away.awayToAwayRight_eq
          (S := OMA.S_mo_90011.locX k) (P := OMA.S_mo_90011.locXY k) xR yR r
        have hr : (OMA.S_mo_90011.mapXtoXY k) (algebraMap R (OMA.S_mo_90011.locX k) r) =
            algebraMap R (OMA.S_mo_90011.locXY k) r :=
          (OMA.S_mo_90011.mapXtoXY k).commutes r
        exact hl.trans hr.symm
      have hmap1 : e1.hom ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op ≫ e01.inv =
          CommRingCat.ofHom (OMA.S_mo_90011.mapYtoXY k).toRingHom := by
        have hloc := basicOpenIsoSpecAway_inv_homOfLE (R := R') yR xR (xR * yR) (mul_comm xR yR)
        have htop : U1.topIso.hom ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op ≫ Uxy.topIso.inv =
            ((OMA.S_mo_90011.A2 k).homOfLE hxy_le1).appTop := by
          simp only [Scheme.homOfLE_appTop, ← Functor.map_comp_assoc, ← Functor.map_comp]; congr 1
        change ((Scheme.ΓSpecIso _).inv ≫ iso1.hom.appTop ≫ U1.topIso.hom) ≫
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op ≫
            (Uxy.topIso.inv ≫ iso01.inv.appTop ≫ (Scheme.ΓSpecIso _).hom) = _
        have hassoc : ((Scheme.ΓSpecIso _).inv ≫ iso1.hom.appTop ≫ U1.topIso.hom) ≫
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op ≫
            (Uxy.topIso.inv ≫ iso01.inv.appTop ≫ (Scheme.ΓSpecIso _).hom) =
            (Scheme.ΓSpecIso _).inv ≫ iso1.hom.appTop ≫
              (U1.topIso.hom ≫ (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op ≫ Uxy.topIso.inv) ≫
              iso01.inv.appTop ≫ (Scheme.ΓSpecIso _).hom := by simp only [Category.assoc]
        have : IsLocalization.Away (yR * xR) (OMA.S_mo_90011.locXY k) := by
          rw [mul_comm]; infer_instance
        have hloc' : iso01.inv ≫ (OMA.S_mo_90011.A2 k).homOfLE hxy_le1 =
            Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight yR xR)) ≫ iso1.inv := hloc
        have hmid : iso1.hom.appTop ≫ (iso01.inv ≫ (OMA.S_mo_90011.A2 k).homOfLE hxy_le1).appTop =
            (Spec.map (CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight yR xR))).appTop := by
          rw [hloc', ← Scheme.Hom.comp_appTop, Category.assoc, iso1.inv_hom_id, Category.comp_id]
        rw [hassoc, htop, ← Category.assoc _ iso01.inv.appTop, ← Scheme.Hom.comp_appTop,
          ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom, hmid]
        rw [show (Scheme.ΓSpecIso _).inv ≫ (Spec.map _).appTop ≫ (Scheme.ΓSpecIso _).hom =
          CommRingCat.ofHom (IsLocalization.Away.awayToAwayRight yR xR) by
            rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
              Iso.inv_hom_id, Category.comp_id]]
        apply CommRingCat.hom_ext
        apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : R))
        refine RingHom.ext fun r => ?_
        have hl := IsLocalization.Away.awayToAwayRight_eq
          (S := OMA.S_mo_90011.locY k) (P := OMA.S_mo_90011.locXY k) yR xR r
        have hr : (OMA.S_mo_90011.mapYtoXY k) (algebraMap R (OMA.S_mo_90011.locY k) r) =
            algebraMap R (OMA.S_mo_90011.locXY k) r :=
          (OMA.S_mo_90011.mapYtoXY k).commutes r
        exact hl.trans hr.symm
      constructor
      · intro p q hpq
        have hres := congrArg (fun s => e0.inv ((OMA.S_mo_90011.A2 k).presheaf.map
          (homOfLE (le_sup_left : U0 ≤ X)).op s)) hpq
        have h0 : algebraMap R (OMA.S_mo_90011.locX k) p = algebraMap R (OMA.S_mo_90011.locX k) q := by
          have hp := congrArg (fun f => f p) hres0
          have hq := congrArg (fun f => f q) hres0
          exact hp.symm.trans (hres.trans hq)
        exact IsLocalization.injective (OMA.S_mo_90011.locX k)
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hxne)) h0
      · intro s
        let s0 : OMA.S_mo_90011.locX k := e0.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_left).op s)
        let s1 : OMA.S_mo_90011.locY k := e1.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_right).op s)
        have hagree : OMA.S_mo_90011.mapXtoXY k s0 = OMA.S_mo_90011.mapYtoXY k s1 := by
          have hL : OMA.S_mo_90011.mapXtoXY k s0 =
              e01.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (hxy_le0.trans le_sup_left)).op s) := by
            have := congrArg (fun f => f s0) hmap0
            have hcomp : e01.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op (e0.hom s0)) =
                OMA.S_mo_90011.mapXtoXY k s0 := this
            rw [← hcomp]
            change e01.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le0).op
              (e0.hom (e0.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_left).op s)))) = _
            rw [Iso.inv_hom_id_apply]
            have hc := congrArg (fun f => f s) ((OMA.S_mo_90011.A2 k).presheaf.map_comp
              (homOfLE (le_sup_left : U0 ≤ X)).op (homOfLE hxy_le0).op)
            exact congrArg e01.inv hc.symm
          have hR : OMA.S_mo_90011.mapYtoXY k s1 =
              e01.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE (hxy_le1.trans le_sup_right)).op s) := by
            have := congrArg (fun f => f s1) hmap1
            have hcomp : e01.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op (e1.hom s1)) =
                OMA.S_mo_90011.mapYtoXY k s1 := this
            rw [← hcomp]
            change e01.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE hxy_le1).op
              (e1.hom (e1.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_right).op s)))) = _
            rw [Iso.inv_hom_id_apply]
            have hc := congrArg (fun f => f s) ((OMA.S_mo_90011.A2 k).presheaf.map_comp
              (homOfLE (le_sup_right : U1 ≤ X)).op (homOfLE hxy_le1).op)
            exact congrArg e01.inv hc.symm
          rw [hL, hR]
        obtain ⟨p, hp⟩ := hhartogs_alg.2 ⟨(s0, s1), by
          change OMA.S_mo_90011.mapXtoXY k s0 - OMA.S_mo_90011.mapYtoXY k s1 = 0
          rw [hagree, sub_self]⟩
        refine ⟨p, ?_⟩
        have hs0 : (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_left).op
            ((OMA.S_mo_90011.resToPunctA2 k).hom p) =
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_left).op s := by
          apply e0.symm.commRingCatIsoToRingEquiv.injective
          have h1 : e0.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_left).op
              ((OMA.S_mo_90011.resToPunctA2 k).hom p)) = algebraMap R (OMA.S_mo_90011.locX k) p :=
            congrArg (fun f => f p) hres0
          have h2 : algebraMap R (OMA.S_mo_90011.locX k) p = s0 := congrArg (fun z => z.1.1) hp
          exact h1.trans h2
        have hs1 : (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_right).op
            ((OMA.S_mo_90011.resToPunctA2 k).hom p) =
            (OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_right).op s := by
          apply e1.symm.commRingCatIsoToRingEquiv.injective
          have h1 : e1.inv ((OMA.S_mo_90011.A2 k).presheaf.map (homOfLE le_sup_right).op
              ((OMA.S_mo_90011.resToPunctA2 k).hom p)) = algebraMap R (OMA.S_mo_90011.locY k) p :=
            congrArg (fun f => f p) hres1
          have h2 : algebraMap R (OMA.S_mo_90011.locY k) p = s1 := congrArg (fun z => z.1.2) hp
          exact h1.trans h2
        exact (OMA.S_mo_90011.A2 k).sheaf.eq_of_locally_eq₂
          (homOfLE (le_sup_left : U0 ≤ X)) (homOfLE (le_sup_right : U1 ≤ X)) le_rfl _ _ hs0 hs1
    have hnot_proper_toSpec : ¬ AlgebraicGeometry.IsProper X.toSpecΓ := by
      intro hp
      let eΓ : CommRingCat.of R ≅ Γ(OMA.S_mo_90011.A2 k, X) :=
        (RingEquiv.ofBijective _ hbij_gamma).toCommRingCatIso
      have hfac : X.toSpecΓ ≫ Spec.map eΓ.hom = X.ι := by
        delta Scheme.Opens.toSpecΓ
        rw [Category.assoc, ← Spec.map_comp]
        have heq_hom : eΓ.hom ≫ X.topIso.inv =
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ X.ι.appTop := by
          change (OMA.S_mo_90011.resToPunctA2 k) ≫ X.topIso.inv = _
          rw [OMA.S_mo_90011.resToPunctA2, Category.assoc]
          congr 1
        rw [show Spec.map (eΓ.hom ≫ X.topIso.inv) =
          Spec.map X.ι.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv by
          rw [heq_hom, Spec.map_comp]]
        rw [← Category.assoc, ← Scheme.toSpecΓ_naturality X.ι, Category.assoc,
          toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
      have hproper_iso : AlgebraicGeometry.IsProper (Spec.map eΓ.hom) := inferInstance
      exact hnot_proper_iota (hfac ▸ inferInstance)
    exact ⟨hnot_proper_iota, hbij_gamma, hnot_proper_toSpec, hH0_fin, hH1_not_fin⟩
  · intro k _ hfin
    obtain ⟨T, hT⟩ := hfin.fg_top
    let N : ℕ := T.sup Polynomial.natDegree
    have hdeg_le : ∀ p ∈ Submodule.span k (T : Set (Polynomial k)), p.natDegree ≤ N := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro t ht; exact Finset.le_sup (f := Polynomial.natDegree) ht
      · simp
      · intro a b _ _ ha hb; exact le_trans (Polynomial.natDegree_add_le a b) (max_le ha hb)
      · intro r a _ ha; exact le_trans (Polynomial.natDegree_smul_le r a) ha
    have hmem : (Polynomial.X : Polynomial k) ^ (N + 1) ∈ Submodule.span k (T : Set (Polynomial k)) := by
      rw [hT]; exact Submodule.mem_top
    have := hdeg_le _ hmem
    rw [Polynomial.natDegree_X_pow] at this
    omega
  · intro S _ _ f hf0 hnu
    refine ⟨OMA.P_mo_90011.not_finite_loc_away f hf0 hnu, fun hp => ?_⟩
    have hcl : IsClosedMap (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))).base :=
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))).isClosedMap
    have hrange_cl : IsClosed (Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))).base) := by
      rw [← Set.image_univ]; exact hcl Set.univ isClosed_univ
    have hrange_eq : Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))).base =
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum S)) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
    have hrange_cl' : IsClosed (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum S)) :=
      hrange_eq ▸ hrange_cl
    obtain ⟨m, hm_max, hfm⟩ := Ideal.exists_le_maximal (Ideal.span {f}) (by
      rw [ne_eq, Ideal.span_singleton_eq_top]; exact hnu)
    have hf_m : f ∈ m := hfm (Ideal.subset_span (Set.mem_singleton f))
    let pt : PrimeSpectrum S := ⟨m, hm_max.isPrime⟩
    have hmem_cl : pt ∈ closure (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum S)) := by
      rw [mem_closure_iff]
      intro O hO hptO
      obtain ⟨_, ⟨s, rfl⟩, hpts, hsO⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (hO.mem_nhds hptO)
      have hs0 : s ≠ 0 := fun h0 => hpts (by rw [h0]; exact m.zero_mem)
      exact ⟨⟨⊥, Ideal.isPrime_bot⟩, hsO (show s ∉ (⊥ : Ideal S) from by simpa using hs0),
        show f ∉ (⊥ : Ideal S) from by simpa using hf0⟩
    exact (hrange_cl'.closure_subset_iff.mpr Set.Subset.rfl hmem_cl) hf_m
