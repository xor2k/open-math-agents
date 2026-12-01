import OMAStatements.S_mo_93538

open scoped BigOperators

private theorem integralUnit_of_fifth_power_eq_one {K : Type*} [Field K]
    {x : K} (hx : x ^ 5 = 1) : OMA.S_mo_93538.integralUnit x := by
  refine ⟨?_, IsIntegral.of_pow (by decide : 0 < 5) ?_,
    IsIntegral.of_pow (by decide : 0 < 5) ?_⟩
  · intro h
    simp [h] at hx
  · rw [hx]
    exact isIntegral_one
  · rw [inv_pow, hx, inv_one]
    exact isIntegral_one

/-- All fifth roots of unity are permuted by multiplication by a primitive root
after complex conjugation. The automorphism that squares the primitive root
takes it outside its orbit under complex conjugation. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93538.main) := by
  classical
  intro main
  let K := CyclotomicField 5 ℚ
  let G := K ≃ₐ[ℚ] K
  let I := rootsOfUnity 5 K
  let : NeZero (5 : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {5} ℚ K
  let : FiniteDimensional ℚ K := inferInstanceAs (FiniteDimensional ℚ (CyclotomicField 5 ℚ))
  let : Fintype I := Fintype.ofFinite I
  let ζ := IsCyclotomicExtension.zeta 5 ℚ K
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ K
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by decide)
  have aut_ext {f g : G} (h : f ζ = g ζ) : f = g := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply (hζ.powerBasis ℚ).algHom_ext
    simpa only [IsPrimitiveRoot.powerBasis_gen, AlgEquiv.coe_toAlgHom] using h
  let τ : G := IsCyclotomicExtension.fromZetaAut hζ.inv hirr
  have hτ : τ ζ = ζ⁻¹ := IsCyclotomicExtension.fromZetaAut_spec hζ.inv hirr
  have hτ_move : τ ζ ≠ ζ := by
    rw [hτ]
    intro h
    apply hζ.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by decide)
    simpa only [pow_two, inv_mul_cancel₀ hζ0] using congrArg (· * ζ) h.symm
  have hτ_sq : τ ^ (2 : ℕ) = 1 := by
    apply aut_ext
    rw [pow_two, AlgEquiv.mul_apply, hτ, map_inv₀, hτ, inv_inv, AlgEquiv.one_apply]
  have hτ_order : orderOf τ = 2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime hτ_sq (fun h => hτ_move (by rw [h, AlgEquiv.one_apply]))
  have hζ_sq_primitive := hζ.pow_of_coprime 2 (by decide)
  let σ : G := IsCyclotomicExtension.fromZetaAut hζ_sq_primitive hirr
  have hσ : σ ζ = ζ ^ 2 := IsCyclotomicExtension.fromZetaAut_spec hζ_sq_primitive hirr
  let d : I → K := fun i => i.val.val
  let i₀ : I := rootsOfUnity.mkOfPowEq ζ hζ.pow_eq_one
  have hd₀ : d i₀ = ζ := rfl
  have hd_pow (i : I) : d i ^ 5 = 1 :=
    (mem_rootsOfUnity' 5 i.val).mp i.property
  have hd_inj : Function.Injective d := rootsOfUnity.coe_injective
  let act (f : G) (i : I) : I :=
    rootsOfUnity.mkOfPowEq (f (d i)) (by rw [← map_pow, hd_pow, map_one])
  let perm (f : G) : Equiv.Perm I :=
    { toFun := act f
      invFun := act f.symm
      left_inv := fun i => hd_inj (f.symm_apply_apply (d i))
      right_inv := fun i => hd_inj (f.apply_symm_apply (d i)) }
  let ρ : G →* Equiv.Perm I :=
    { toFun := perm
      map_one' := by
        apply Equiv.ext
        intro i
        exact hd_inj (AlgEquiv.one_apply (d i))
      map_mul' := fun f g => by
        apply Equiv.ext
        intro i
        exact hd_inj (AlgEquiv.mul_apply f g (d i)) }
  have hρ : Function.Injective ρ := by
    intro f g h
    apply aut_ext
    exact congrArg (fun p : Equiv.Perm I => d (p i₀)) h
  have hgen : Algebra.adjoin ℚ (Set.range d) = ⊤ := by
    have hsingle : ({ζ} : Set K) ⊆ Set.range d := by
      rw [Set.singleton_subset_iff]
      exact ⟨i₀, hd₀⟩
    apply top_unique
    rw [← IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ]
    exact Algebra.adjoin_mono hsingle
  have hcomm (f g : G) : f * g = g * f := by
    let e := IsCyclotomicExtension.autEquivPow K hirr
    apply e.injective
    simp only [map_mul, mul_comm]
  have hnorm : (∏ m ∈ Finset.range (orderOf τ), (τ ^ (m + 1)) (d i₀)) = 1 := by
    rw [hτ_order, hd₀]
    simp [Finset.prod_range_succ, hτ_sq, hτ]
    exact inv_mul_cancel₀ hζ0
  have hp : ∃ p : Equiv.Perm I, ∀ i,
      d i₀ * τ (d i) = d (p i) ∨ d i₀ * τ (d i) = -d (p i) :=
    ⟨Equiv.mulLeft i₀ * perm τ, fun i => Or.inl rfl⟩
  obtain ⟨m, hm⟩ :=
    main K I d i₀ τ hgen hcomm ⟨ρ, hρ⟩
      (fun i => (integralUnit_of_fifth_power_eq_one (hd_pow i)).2.1)
      (fun i f => integralUnit_of_fifth_power_eq_one (by
        rw [div_pow, ← map_pow, hd_pow, map_one, div_one]))
      (integralUnit_of_fifth_power_eq_one (hd_pow i₀))
      (hd₀ ▸ hτ_move) (Or.inl hnorm) hp σ
  have hmod := zpow_mod_orderOf τ m
  rw [hτ_order] at hmod
  change τ ^ (m % 2 : ℤ) = τ ^ m at hmod
  rw [hd₀, hσ, ← hmod] at hm
  rcases Int.emod_two_eq_zero_or_one m with hm₀ | hm₁
  · rw [hm₀, zpow_zero, AlgEquiv.one_apply] at hm
    have : ζ = 1 := mul_right_cancel₀ hζ0 (by simpa only [pow_two, one_mul] using hm)
    exact hζ.ne_one (by decide) this
  · rw [hm₁, zpow_one, hτ] at hm
    apply hζ.pow_ne_one_of_pos_of_lt (by decide : 3 ≠ 0) (by decide)
    simpa only [pow_succ ζ 2, inv_mul_cancel₀ hζ0] using congrArg (· * ζ) hm
