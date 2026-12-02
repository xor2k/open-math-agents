import OMAStatements.S_mo_111881

/-!
# Nonextendible automorphisms of arbitrarily high jet order

We prove:
1. `ℚ[[x,y,z]]/(x - z²) ≃+* ℚ[[z,y]]` via the substitution `x ↦ z², y ↦ y, z ↦ z`.
2. The coordinate map `ℚ[[x,y]] → ℚ[[x,y,z]]/(x - z²)` is injective.
3. For each `N : ℕ`, taking `d = 2 * N + 3`, the automorphism `α(x) = x + y^d`, `α(y) = y`
   satisfies `α(a) - a ∈ m^(N + 1)` and does not extend to `ℚ[[x,y,z]]/(x - z²)` because
   an extension would produce a square root of `z² + y^d` in `ℚ[[z,y]]`, whose `y`-series
   has odd valuation `d`.
-/

namespace MO111881Proof

open MvPowerSeries OMA.S_mo_111881

/-! ### Exponent helpers -/

noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] lemma exp2_apply_0 (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]
@[simp] lemma exp2_apply_1 (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]

lemma eq_exp2 (e : Fin 2 →₀ ℕ) : e = exp2 (e 0) (e 1) := by
  ext i
  fin_cases i <;> simp [exp2]

lemma exp2_inj {a b a' b' : ℕ} : exp2 a b = exp2 a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun u => u 0) h, by simpa using congrArg (fun u => u 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] lemma exp3_apply_0 (a b c : ℕ) : exp3 a b c 0 = a := by simp [exp3]
@[simp] lemma exp3_apply_1 (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]
@[simp] lemma exp3_apply_2 (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]

lemma eq_exp3 (e : Fin 3 →₀ ℕ) : e = exp3 (e 0) (e 1) (e 2) := by
  ext i
  fin_cases i <;> simp [exp3]

lemma finsupp_prod_fin2 {R : Type*} [CommSemiring R] (e : Fin 2 →₀ ℕ) (f : Fin 2 → R) :
    e.prod (fun s k => (f s) ^ k) = (f 0) ^ (e 0) * (f 1) ^ (e 1) := by
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two]

lemma finsupp_prod_fin3 {R : Type*} [CommSemiring R] (e : Fin 3 →₀ ℕ) (f : Fin 3 → R) :
    e.prod (fun s k => (f s) ^ k) = (f 0) ^ (e 0) * (f 1) ^ (e 1) * (f 2) ^ (e 2) := by
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three, mul_assoc]

/-! ### Quotient Isomorphism `Ambient ≃+* CoordinateSeries` -/

noncomputable def sub3to2 : Fin 3 → CoordinateSeries := ![X 0 ^ 2, X 1, X 0]

lemma hsub3to2 : HasSubst sub3to2 := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [sub3to2, constantCoeff_X]

noncomputable def ψ : AmbientSeries →ₐ[ℚ] CoordinateSeries := MvPowerSeries.substAlgHom hsub3to2

lemma hker : ∀ a ∈ relationIdeal, ψ.toRingHom a = 0 := by
  intro a ha
  have hle : relationIdeal ≤ RingHom.ker ψ.toRingHom := by
    rw [relationIdeal, Ideal.span_le]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow]
    dsimp [ψ]
    rw [substAlgHom_X, substAlgHom_X]
    simp [sub3to2]
  exact hle ha

noncomputable def φ : Ambient →+* CoordinateSeries :=
  Ideal.Quotient.lift relationIdeal ψ.toRingHom hker

@[simp] lemma φ_mk (g : AmbientSeries) : φ (Ideal.Quotient.mk relationIdeal g) = ψ g := rfl

noncomputable def ren2to3 : CoordinateSeries →ₐ[ℚ] AmbientSeries :=
  MvPowerSeries.rename (![2, 1] : Fin 2 → Fin 3)

noncomputable def ι : CoordinateSeries →+* Ambient :=
  (Ideal.Quotient.mk relationIdeal).comp ren2to3.toRingHom

lemma φ_comp_ι (f : CoordinateSeries) : φ (ι f) = f := by
  change φ (Ideal.Quotient.mk relationIdeal (ren2to3 f)) = f
  rw [φ_mk]
  dsimp [ψ, ren2to3]
  rw [substAlgHom_apply, MvPowerSeries.rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp _) hsub3to2]
  have hfun : (fun i : Fin 2 => subst sub3to2 ((X (R := ℚ) ∘ (![2, 1] : Fin 2 → Fin 3)) i)) =
      (X : Fin 2 → CoordinateSeries) := by
    funext i
    fin_cases i
    · change subst sub3to2 (X (2 : Fin 3)) = X (0 : Fin 2)
      rw [subst_X hsub3to2]; rfl
    · change subst sub3to2 (X (1 : Fin 3)) = X (1 : Fin 2)
      rw [subst_X hsub3to2]; rfl
  rw [hfun, MvPowerSeries.subst_self]
  rfl

noncomputable def sub3to3 : Fin 3 → AmbientSeries := ![X 2 ^ 2, X 1, X 2]

lemma hsub3to3 : HasSubst sub3to3 := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [sub3to3, constantCoeff_X]

lemma ren_psi_eq_subst (g : AmbientSeries) : ren2to3 (ψ g) = subst sub3to3 g := by
  dsimp [ren2to3, ψ]
  rw [substAlgHom_apply, MvPowerSeries.rename_eq_subst,
    subst_comp_subst_apply hsub3to2 (HasSubst.X_comp _)]
  have hfun : (fun i : Fin 3 => subst (X ∘ (![2, 1] : Fin 2 → Fin 3)) (sub3to2 i)) = sub3to3 := by
    funext i
    fin_cases i
    · simp [sub3to2, sub3to3, subst_pow (HasSubst.X_comp _), subst_X (HasSubst.X_comp _)]
    · simp [sub3to2, sub3to3, subst_X (HasSubst.X_comp _)]
    · simp [sub3to2, sub3to3, subst_X (HasSubst.X_comp _)]
  rw [hfun]

lemma prod_sub3to3 (d : Fin 3 →₀ ℕ) :
    d.prod (fun s k => (sub3to3 s) ^ k) = monomial (exp3 0 (d 1) (2 * d 0 + d 2)) (1 : ℚ) := by
  rw [finsupp_prod_fin3]
  have hs0 : sub3to3 0 = X 2 ^ 2 := rfl
  have hs1 : sub3to3 1 = X 1 := rfl
  have hs2 : sub3to3 2 = X 2 := rfl
  have hp0 : (X (2 : Fin 3) ^ 2 : AmbientSeries) ^ d 0 = monomial (Finsupp.single 2 (2 * d 0)) 1 := by
    rw [← pow_mul, X_pow_eq]
  rw [hs0, hs1, hs2, hp0, X_pow_eq, X_pow_eq, monomial_mul_monomial,
    monomial_mul_monomial, one_mul, one_mul]
  refine congrArg (fun x => monomial x (1 : ℚ)) ?_
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [exp3]

lemma coeff_subst_sub3to3_of_ne_zero (g : AmbientSeries) {e : Fin 3 →₀ ℕ} (he : e 0 ≠ 0) :
    coeff e (subst sub3to3 g) = 0 := by
  rw [coeff_subst hsub3to3 g e]
  refine finsum_eq_zero_of_forall_eq_zero (fun d => ?_)
  rw [prod_sub3to3]
  have hne : e ≠ exp3 0 (d 1) (2 * d 0 + d 2) := by
    intro h
    have h0 := congrArg (fun u => u 0) h
    simp at h0
    exact he h0
  rw [coeff_monomial_ne hne, smul_zero]

lemma coeff_subst_sub3to3_of_eq_zero (g : AmbientSeries) {e : Fin 3 →₀ ℕ} (he : e 0 = 0) :
    coeff e (subst sub3to3 g) =
      ∑ m ∈ Finset.range (e 2 / 2 + 1), coeff (exp3 m (e 1) (e 2 - 2 * m)) g := by
  rw [coeff_subst hsub3to3 g e]
  let S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range (e 2 / 2 + 1)).image (fun m => exp3 m (e 1) (e 2 - 2 * m))
  have hsupp : Function.support
      (fun d => coeff d g • coeff e (d.prod fun s k => (sub3to3 s) ^ k)) ⊆ S := by
    intro d hd
    rw [Function.mem_support, prod_sub3to3] at hd
    by_cases hde : e = exp3 0 (d 1) (2 * d 0 + d 2)
    · have hd1 : d 1 = e 1 := by simpa using (congrArg (fun u => u 1) hde).symm
      have hd2 : 2 * d 0 + d 2 = e 2 := by simpa using (congrArg (fun u => u 2) hde).symm
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext i
      fin_cases i
      · simp [exp3]
      · simp [exp3, hd1]
      · simp [exp3]; omega
    · exfalso
      apply hd
      rw [coeff_monomial_ne hde, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_lt : m < e 2 / 2 + 1 := Finset.mem_range.mp hm
    rw [prod_sub3to3]
    have h_exp : exp3 0 (e 1) (2 * m + (e 2 - 2 * m)) = e := by
      ext i
      fin_cases i <;> simp [exp3, he]
      omega
    simp only [exp3_apply_0, exp3_apply_1, exp3_apply_2]
    rw [h_exp, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro m1 _ m2 _ h
    simpa using congrArg (fun u => u 0) h

lemma sub_subst_mem_relationIdeal (g : AmbientSeries) :
    g - subst sub3to3 g ∈ relationIdeal := by
  let q : AmbientSeries := fun e =>
    ∑ m ∈ Finset.range (e 2 / 2 + 1), coeff (exp3 (e 0 + 1 + m) (e 1) (e 2 - 2 * m)) g
  have hq_coeff : ∀ e : Fin 3 →₀ ℕ, coeff e q =
      ∑ m ∈ Finset.range (e 2 / 2 + 1), coeff (exp3 (e 0 + 1 + m) (e 1) (e 2 - 2 * m)) g :=
    fun _ => rfl
  have hq : g - subst sub3to3 g = (X 0 - X 2 ^ 2) * q := by
    ext e
    rw [sub_mul, map_sub, map_sub]
    have hX0 : (X (0 : Fin 3) : AmbientSeries) = monomial (Finsupp.single 0 1) 1 := by
      simpa using X_pow_eq (0 : Fin 3) 1
    have hX2 : (X (2 : Fin 3) : AmbientSeries) ^ 2 = monomial (Finsupp.single 2 2) 1 :=
      X_pow_eq (2 : Fin 3) 2
    rw [hX0, hX2, coeff_monomial_mul, coeff_monomial_mul, one_mul, one_mul]
    simp_rw [Finsupp.single_le_iff]
    by_cases he0 : e 0 = 0
    · rw [coeff_subst_sub3to3_of_eq_zero g he0]
      have h0_not : ¬ (1 ≤ e 0) := by omega
      rw [if_neg h0_not]
      by_cases he2 : e 2 < 2
      · have h2_not : ¬ (2 ≤ e 2) := by omega
        rw [if_neg h2_not, sub_zero]
        have hdiv : e 2 / 2 = 0 := Nat.div_eq_of_lt he2
        rw [hdiv, zero_add, Finset.sum_range_one, mul_zero, tsub_zero, ← he0, ← eq_exp3 e,
          sub_self]
      · have h2_le : 2 ≤ e 2 := by omega
        rw [if_pos h2_le, zero_sub, hq_coeff]
        let e2 : Fin 3 →₀ ℕ := e - Finsupp.single (2 : Fin 3) 2
        have he2_sub0 : e2 0 = 0 := by simp [e2, he0]
        have he2_sub1 : e2 1 = e 1 := by simp [e2]
        have he2_sub2 : e2 2 = e 2 - 2 := by simp [e2]
        change coeff e g - ∑ m ∈ Finset.range (e 2 / 2 + 1), coeff (exp3 m (e 1) (e 2 - 2 * m)) g =
          -(∑ m ∈ Finset.range (e2 2 / 2 + 1), coeff (exp3 (e2 0 + 1 + m) (e2 1) (e2 2 - 2 * m)) g)
        rw [he2_sub0, he2_sub1, he2_sub2, zero_add]
        have hdiv_eq : (e 2 - 2) / 2 + 1 = e 2 / 2 := by omega
        rw [hdiv_eq, Finset.sum_range_succ']
        have hm0 : coeff (exp3 0 (e 1) (e 2 - 2 * 0)) g = coeff e g := by
          rw [mul_zero, tsub_zero, ← he0, ← eq_exp3 e]
        rw [hm0]
        have hsum_eq : ∑ m ∈ Finset.range (e 2 / 2),
            coeff (exp3 (m + 1) (e 1) (e 2 - 2 * (m + 1))) g =
            ∑ m ∈ Finset.range (e 2 / 2),
              coeff (exp3 (1 + m) (e 1) (e 2 - 2 - 2 * m)) g := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [add_comm m 1, show e 2 - 2 * (1 + m) = e 2 - 2 - 2 * m by omega]
        rw [hsum_eq]
        ring
    · have h0_le : 1 ≤ e 0 := by omega
      rw [coeff_subst_sub3to3_of_ne_zero g he0, sub_zero, if_pos h0_le, hq_coeff]
      let e0 : Fin 3 →₀ ℕ := e - Finsupp.single (0 : Fin 3) 1
      have he0_sub0 : e0 0 = e 0 - 1 := by simp [e0]
      have he0_sub1 : e0 1 = e 1 := by simp [e0]
      have he0_sub2 : e0 2 = e 2 := by simp [e0]
      change coeff e g =
        (∑ m ∈ Finset.range (e0 2 / 2 + 1), coeff (exp3 (e0 0 + 1 + m) (e0 1) (e0 2 - 2 * m)) g) -
          if 2 ≤ e 2 then coeff (e - Finsupp.single 2 2) q else 0
      rw [he0_sub0, he0_sub1, he0_sub2]
      by_cases he2 : e 2 < 2
      · have h2_not : ¬ (2 ≤ e 2) := by omega
        rw [if_neg h2_not, sub_zero]
        have hdiv : e 2 / 2 = 0 := Nat.div_eq_of_lt he2
        rw [hdiv, zero_add, Finset.sum_range_one, add_zero, show e 0 - 1 + 1 = e 0 by omega,
          mul_zero, tsub_zero, ← eq_exp3 e]
      · have h2_le : 2 ≤ e 2 := by omega
        rw [if_pos h2_le, hq_coeff]
        let e2 : Fin 3 →₀ ℕ := e - Finsupp.single (2 : Fin 3) 2
        have he2_sub0 : e2 0 = e 0 := by simp [e2]
        have he2_sub1 : e2 1 = e 1 := by simp [e2]
        have he2_sub2 : e2 2 = e 2 - 2 := by simp [e2]
        change coeff e g =
          (∑ m ∈ Finset.range (e 2 / 2 + 1), coeff (exp3 (e 0 - 1 + 1 + m) (e 1) (e 2 - 2 * m)) g) -
            ∑ m ∈ Finset.range (e2 2 / 2 + 1), coeff (exp3 (e2 0 + 1 + m) (e2 1) (e2 2 - 2 * m)) g
        rw [he2_sub0, he2_sub1, he2_sub2]
        have hdiv_eq : (e 2 - 2) / 2 + 1 = e 2 / 2 := by omega
        rw [hdiv_eq, Finset.sum_range_succ']
        have hm0 : coeff (exp3 (e 0 - 1 + 1 + 0) (e 1) (e 2 - 2 * 0)) g = coeff e g := by
          rw [add_zero, show e 0 - 1 + 1 = e 0 by omega, mul_zero, tsub_zero, ← eq_exp3 e]
        rw [hm0]
        have hsum_eq : ∑ m ∈ Finset.range (e 2 / 2),
            coeff (exp3 (e 0 - 1 + 1 + (m + 1)) (e 1) (e 2 - 2 * (m + 1))) g =
            ∑ m ∈ Finset.range (e 2 / 2),
              coeff (exp3 (e 0 + 1 + m) (e 1) (e 2 - 2 - 2 * m)) g := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [show e 0 - 1 + 1 + (m + 1) = e 0 + 1 + m by omega,
            show e 2 - 2 * (m + 1) = e 2 - 2 - 2 * m by omega]
        rw [hsum_eq]
        ring
  rw [hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_singleton _))

lemma ι_comp_φ (x : Ambient) : ι (φ x) = x := by
  refine Quotient.inductionOn x (fun g => ?_)
  change Ideal.Quotient.mk relationIdeal (ren2to3 (φ (Ideal.Quotient.mk relationIdeal g))) =
    Ideal.Quotient.mk relationIdeal g
  rw [φ_mk, Ideal.Quotient.eq, ren_psi_eq_subst]
  have hmem := sub_subst_mem_relationIdeal g
  simpa [neg_sub] using Submodule.neg_mem relationIdeal hmem

noncomputable def φEquiv : Ambient ≃+* CoordinateSeries where
  toFun := φ
  invFun := ι
  left_inv := ι_comp_φ
  right_inv := φ_comp_ι
  map_mul' := map_mul φ
  map_add' := map_add φ

@[simp] lemma φEquiv_apply (x : Ambient) : φEquiv x = φ x := rfl

/-! ### Injectivity of `coordinates` -/

noncomputable def sub2to2 : Fin 2 → CoordinateSeries := ![X 0 ^ 2, X 1]

lemma hsub2to2 : HasSubst sub2to2 := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp [sub2to2, constantCoeff_X]

lemma φ_coordinates (a : CoordinateSeries) : φ (coordinates a) = subst sub2to2 a := by
  change φ (Ideal.Quotient.mk relationIdeal (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) a)) =
    subst sub2to2 a
  rw [φ_mk]
  dsimp [ψ]
  rw [substAlgHom_apply, MvPowerSeries.rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp _) hsub3to2]
  have hfun : (fun i : Fin 2 => subst sub3to2 ((X (R := ℚ) ∘ Fin.castLE (by decide : 2 ≤ 3)) i)) =
      sub2to2 := by
    funext i
    fin_cases i
    · change subst sub3to2 (X (0 : Fin 3)) = X (0 : Fin 2) ^ 2
      rw [subst_X hsub3to2]; rfl
    · change subst sub3to2 (X (1 : Fin 3)) = X (1 : Fin 2)
      rw [subst_X hsub3to2]; rfl
  rw [hfun]

lemma prod_sub2to2 (d : Fin 2 →₀ ℕ) :
    d.prod (fun s k => (sub2to2 s) ^ k) = monomial (exp2 (2 * d 0) (d 1)) (1 : ℚ) := by
  rw [finsupp_prod_fin2]
  have hs0 : sub2to2 0 = X 0 ^ 2 := rfl
  have hs1 : sub2to2 1 = X 1 := rfl
  rw [hs0, hs1, ← pow_mul, X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
  rfl

lemma coeff_φ_coordinates (a : CoordinateSeries) (m j : ℕ) :
    coeff (exp2 (2 * m) j) (φ (coordinates a)) = coeff (exp2 m j) a := by
  rw [φ_coordinates, coeff_subst hsub2to2]
  rw [finsum_eq_single _ (exp2 m j)]
  · rw [prod_sub2to2]
    simp [smul_eq_mul]
  · intro d hd
    rw [prod_sub2to2]
    have hne : exp2 (2 * m) j ≠ exp2 (2 * d 0) (d 1) := by
      intro heq
      rw [exp2_inj] at heq
      apply hd
      rw [eq_exp2 d, ← heq.2, show d 0 = m by omega]
    rw [coeff_monomial_ne hne, smul_zero]

lemma coordinates_injective : Function.Injective coordinates := by
  intro a b h
  ext e
  rw [eq_exp2 e, ← coeff_φ_coordinates a (e 0) (e 1), ← coeff_φ_coordinates b (e 0) (e 1), h]

/-! ### Non-extendible Automorphisms of Arbitrarily High Jet Order -/

noncomputable def aFwd (d : ℕ) : Fin 2 → CoordinateSeries := ![X 0 + X 1 ^ d, X 1]
noncomputable def aInv (d : ℕ) : Fin 2 → CoordinateSeries := ![X 0 - X 1 ^ d, X 1]

lemma haFwd {d : ℕ} (hd : 0 < d) : HasSubst (aFwd d) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i
  · simp [aFwd, constantCoeff_X, hd.ne']
  · simp [aFwd, constantCoeff_X]

lemma haInv {d : ℕ} (hd : 0 < d) : HasSubst (aInv d) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i
  · simp [aInv, constantCoeff_X, hd.ne']
  · simp [aInv, constantCoeff_X]

noncomputable def αEquiv (d : ℕ) (hd : 0 < d) : CoordinateSeries ≃+* CoordinateSeries where
  toFun := (substAlgHom (haFwd hd)).toRingHom
  invFun := (substAlgHom (haInv hd)).toRingHom
  left_inv a := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    rw [subst_comp_subst_apply (haFwd hd) (haInv hd)]
    have hfun : (fun i : Fin 2 => subst (aInv d) (aFwd d i)) = X := by
      funext i
      fin_cases i
      · have ha0 : aFwd d 0 = X 0 + X 1 ^ d := rfl
        have hb0 : aInv d 0 = X 0 - X 1 ^ d := rfl
        have hb1 : aInv d 1 = X 1 := rfl
        change subst (aInv d) (aFwd d 0) = X 0
        rw [ha0, subst_add (haInv hd), subst_pow (haInv hd), subst_X (haInv hd),
          subst_X (haInv hd), hb0, hb1, sub_add_cancel]
      · have ha1 : aFwd d 1 = X 1 := rfl
        have hb1 : aInv d 1 = X 1 := rfl
        change subst (aInv d) (aFwd d 1) = X 1
        rw [ha1, subst_X (haInv hd), hb1]
    rw [hfun, MvPowerSeries.subst_self]; rfl
  right_inv a := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
    rw [subst_comp_subst_apply (haInv hd) (haFwd hd)]
    have hfun : (fun i : Fin 2 => subst (aFwd d) (aInv d i)) = X := by
      funext i
      fin_cases i
      · have hb0 : aInv d 0 = X 0 - X 1 ^ d := rfl
        have ha0 : aFwd d 0 = X 0 + X 1 ^ d := rfl
        have ha1 : aFwd d 1 = X 1 := rfl
        change subst (aFwd d) (aInv d 0) = X 0
        rw [hb0, subst_sub (haFwd hd), subst_pow (haFwd hd), subst_X (haFwd hd),
          subst_X (haFwd hd), ha0, ha1, add_sub_cancel_right]
      · have hb1 : aInv d 1 = X 1 := rfl
        have ha1 : aFwd d 1 = X 1 := rfl
        change subst (aFwd d) (aInv d 1) = X 1
        rw [hb1, subst_X (haFwd hd), ha1]
    rw [hfun, MvPowerSeries.subst_self]; rfl
  map_mul' := map_mul (substAlgHom (haFwd hd)).toRingHom
  map_add' := map_add (substAlgHom (haFwd hd)).toRingHom

lemma αEquiv_apply {d : ℕ} (hd : 0 < d) (a : CoordinateSeries) :
    αEquiv d hd a = substAlgHom (haFwd hd) a := rfl

lemma coeff_prod_aFwd_of_lt {d : ℕ} (e p : Fin 2 →₀ ℕ) (he : e 1 < d) :
    coeff e (p.prod (fun s k => (aFwd d s) ^ k)) = if p = e then 1 else 0 := by
  rw [finsupp_prod_fin2]
  have ha0 : aFwd d 0 = X 0 + X 1 ^ d := rfl
  have ha1 : aFwd d 1 = X 1 := rfl
  rw [ha0, ha1, add_comm (X 0) (X 1 ^ d), add_pow, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
    have hp_eq : Finsupp.single (0 : Fin 2) (p 0) + Finsupp.single (1 : Fin 2) (p 1) = p :=
      (eq_exp2 p).symm
    rw [hp_eq]
    by_cases hpe : p = e
    · subst hpe; simp
    · have hep : e ≠ p := fun h => hpe h.symm
      rw [coeff_monomial_ne hep, if_neg hpe]
  · intro k _ hk0
    have hmul_eq : (X (1 : Fin 2) ^ d) ^ k * X 0 ^ (p 0 - k) * ((p 0).choose k : CoordinateSeries) *
        X 1 ^ p 1 = monomial (exp2 (p 0 - k) (d * k + p 1)) (((p 0).choose k : ℚ)) := by
      have hnat : ((p 0).choose k : CoordinateSeries) = monomial 0 (((p 0).choose k : ℚ)) := rfl
      rw [← pow_mul, X_pow_eq, X_pow_eq, X_pow_eq, hnat,
        monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
        one_mul, mul_one, one_mul]
      refine congrArg (fun x => monomial x (((p 0).choose k : ℚ))) ?_
      apply Finsupp.ext
      intro i
      fin_cases i <;> simp [exp2]
    rw [hmul_eq]
    have hne : e ≠ exp2 (p 0 - k) (d * k + p 1) := by
      intro heq
      have h1 := congrArg (fun u => u 1) heq
      simp only [exp2_apply_1] at h1
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      nlinarith
    exact coeff_monomial_ne hne (((p 0).choose k : ℚ))
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))

lemma coeff_αEquiv_of_lt {d : ℕ} (hd : 0 < d) (a : CoordinateSeries) (e : Fin 2 →₀ ℕ)
    (he : e 1 < d) : coeff e (αEquiv d hd a) = coeff e a := by
  rw [αEquiv_apply, substAlgHom_apply, coeff_subst (haFwd hd)]
  rw [finsum_eq_single _ e]
  · rw [coeff_prod_aFwd_of_lt e e he, if_pos rfl, smul_eq_mul, mul_one]
  · intro p hp
    rw [coeff_prod_aFwd_of_lt e p he, if_neg hp, smul_zero]

lemma sub_mem_maximalIdeal_pow (N : ℕ) (a : CoordinateSeries) :
    αEquiv (2 * N + 3) (by omega) a - a ∈
      (IsLocalRing.maximalIdeal CoordinateSeries) ^ (N + 1) := by
  set d : ℕ := 2 * N + 3
  have hd : 0 < d := by omega
  set f : CoordinateSeries := αEquiv d hd a - a
  let q : CoordinateSeries := fun e => coeff (e + Finsupp.single 1 d) f
  have hf_eq : f = X 1 ^ d * q := by
    ext e
    rw [X_pow_eq, coeff_monomial_mul, one_mul]
    simp_rw [Finsupp.single_le_iff]
    by_cases hde : d ≤ e 1
    · rw [if_pos hde]
      have hadd : e - Finsupp.single 1 d + Finsupp.single 1 d = e := by
        ext i
        fin_cases i <;> simp; omega
      change coeff e f = coeff (e - Finsupp.single 1 d + Finsupp.single 1 d) f
      rw [hadd]
    · rw [if_neg hde]
      have he_lt : e 1 < d := by omega
      change coeff e (αEquiv d hd a - a) = 0
      rw [map_sub, coeff_αEquiv_of_lt hd a e he_lt, sub_self]
  have hX1 : (X (1 : Fin 2) : CoordinateSeries) ∈ IsLocalRing.maximalIdeal CoordinateSeries := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_X]
    exact not_isUnit_zero
  have hpow : (X (1 : Fin 2) : CoordinateSeries) ^ (N + 1) ∈
      (IsLocalRing.maximalIdeal CoordinateSeries) ^ (N + 1) :=
    Ideal.pow_mem_pow hX1 (N + 1)
  have hf_eq' : f = X 1 ^ (N + 1) * (X 1 ^ (N + 2) * q) := by
    rw [hf_eq, ← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hf_eq']
  exact Ideal.mul_mem_right (X 1 ^ (N + 2) * q) _ hpow

lemma no_extension (N : ℕ) :
    ¬ ∃ β : Ambient ≃+* Ambient, ∀ a : CoordinateSeries,
      β (coordinates a) = coordinates (αEquiv (2 * N + 3) (by omega) a) := by
  set d : ℕ := 2 * N + 3
  have hd : 0 < d := by omega
  let α := αEquiv d hd
  rintro ⟨β, hβ⟩
  let f : CoordinateSeries := φEquiv (β (φEquiv.symm (X 0)))
  have hX0 : φEquiv (coordinates (X 0)) = X 0 ^ 2 := by
    rw [φEquiv_apply, φ_coordinates, subst_X hsub2to2]; rfl
  have hX1 : φEquiv (coordinates (X 1)) = X 1 := by
    rw [φEquiv_apply, φ_coordinates, subst_X hsub2to2]; rfl
  have hX0_symm : φEquiv.symm (X 0 ^ 2) = coordinates (X 0) := by
    rw [← hX0, φEquiv.symm_apply_apply]
  have hαX0 : α (X 0) = X 0 + X 1 ^ d := by
    dsimp [α]
    rw [αEquiv_apply, substAlgHom_X]; rfl
  have hf_sq : f ^ 2 = X 0 ^ 2 + X 1 ^ d := by
    calc
      f ^ 2 = φEquiv (β (φEquiv.symm (X 0) ^ 2)) := by
        dsimp [f]; rw [← map_pow, ← map_pow]
      _ = φEquiv (β (φEquiv.symm (X 0 ^ 2))) := by rw [← map_pow]
      _ = φEquiv (β (coordinates (X 0))) := by rw [hX0_symm]
      _ = φEquiv (coordinates (α (X 0))) := by rw [hβ]
      _ = φEquiv (coordinates (X 0 + X 1 ^ d)) := by rw [hαX0]
      _ = X 0 ^ 2 + X 1 ^ d := by
        rw [map_add, map_pow, map_add, map_pow, hX0, hX1]
  let c : ℕ → ℚ := fun k => coeff (Finsupp.single 1 k) f
  have hconv : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), c i * c (n - i) = if n = d then 1 else 0 := by
    intro n
    have hL : coeff (Finsupp.single 1 n) (f ^ 2) =
        ∑ i ∈ Finset.range (n + 1), c i * c (n - i) := by
      rw [sq, MvPowerSeries.coeff_mul]
      refine Finset.sum_nbij'
        (fun q => q.1 1)
        (fun i => (Finsupp.single 1 i, Finsupp.single 1 (n - i)))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        rw [Finset.mem_range]
        have hq1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hq1
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add,
          show i + (n - i) = n by omega]
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hq0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
          one_ne_zero, ↓reduceIte] at hq0
        have hq1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hq1
        have hq10 : q.1 0 = 0 := by omega
        have hq20 : q.2 0 = 0 := by omega
        ext1
        · ext j; fin_cases j <;> simp [hq10]
        · ext j; fin_cases j <;> [simp [hq20]; (simp; omega)]
      · intro i _; simp
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        have hq0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue,
          one_ne_zero, ↓reduceIte] at hq0
        have hq1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hq
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hq1
        have hq10 : q.1 0 = 0 := by omega
        have hq20 : q.2 0 = 0 := by omega
        have hq1_eq : q.1 = Finsupp.single 1 (q.1 1) := by ext j; fin_cases j <;> simp [hq10]
        have hq2_eq : q.2 = Finsupp.single 1 (n - q.1 1) := by
          ext j; fin_cases j <;> [simp [hq20]; (simp; omega)]
        dsimp [c]
        rw [← hq1_eq, ← hq2_eq]
    have hR : coeff (Finsupp.single 1 n) (X 0 ^ 2 + X 1 ^ d : CoordinateSeries) =
        if n = d then 1 else 0 := by
      rw [map_add, X_pow_eq, X_pow_eq]
      have hne : Finsupp.single (1 : Fin 2) n ≠ Finsupp.single (0 : Fin 2) 2 := by
        intro h
        have h0 := congrArg (fun u => u 0) h
        simp at h0
      rw [coeff_monomial_ne hne, zero_add]
      by_cases hnd : n = d
      · subst hnd; simp [coeff_monomial_same]
      · have hne2 : Finsupp.single (1 : Fin 2) n ≠ Finsupp.single (1 : Fin 2) d := by
          intro h
          have h1 := congrArg (fun u => u 1) h
          simp at h1
          exact hnd h1
        rw [coeff_monomial_ne hne2, if_neg hnd]
    rw [← hL, ← hR, hf_sq]
  have hc_zero : ∀ k : ℕ, k ≤ N + 1 → c k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have h2k := hconv (2 * k)
      rw [if_neg (by omega)] at h2k
      have hsum : ∑ i ∈ Finset.range (2 * k + 1), c i * c (2 * k - i) = c k * c k := by
        rw [Finset.sum_eq_single k]
        · simp [show 2 * k - k = k by omega]
        · intro i hi hne
          rw [Finset.mem_range] at hi
          have hlt : i < k ∨ 2 * k - i < k := by omega
          rcases hlt with hik | hjk
          · rw [ih i hik (by omega), zero_mul]
          · rw [ih (2 * k - i) hjk (by omega), mul_zero]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.mpr (by omega))
      rw [hsum] at h2k
      exact mul_self_eq_zero.mp h2k
  have hd_eq := hconv d
  rw [if_pos rfl] at hd_eq
  have hd_zero : ∑ i ∈ Finset.range (d + 1), c i * c (d - i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hle : i ≤ N + 1 ∨ d - i ≤ N + 1 := by omega
    rcases hle with hi1 | hj1
    · rw [hc_zero i hi1, zero_mul]
    · rw [hc_zero (d - i) hj1, mul_zero]
  rw [hd_zero] at hd_eq
  exact zero_ne_one hd_eq

end MO111881Proof

/-- Solution to mo-111881: establishes embedding of `ℚ[[x,y]]`, ambient isomorphism
`ℚ[[x,y,z]]/(x - z²) ≃+* ℚ[[z,y]]`, and nonextendible automorphisms of arbitrary jet order. -/
theorem OMA.solution : type_of% @OMA.S_mo_111881.main := by
  refine ⟨MO111881Proof.coordinates_injective, ⟨MO111881Proof.φEquiv⟩, fun N => ?_⟩
  exact ⟨MO111881Proof.αEquiv (2 * N + 3) (by omega),
    MO111881Proof.sub_mem_maximalIdeal_pow N,
    MO111881Proof.no_extension N⟩
