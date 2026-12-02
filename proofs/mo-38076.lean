import OMAStatements.S_mo_38076

open Polynomial

namespace OMA.Mo38076

noncomputable section

/-- Expand polynomials in the parameter about the specialization point. -/
private def expansion {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    (s : K) : K[X] →+* PowerSeries L :=
  (Polynomial.coeToPowerSeries.algHom L).toRingHom.comp
    (Polynomial.aeval (X + C s : K[X])).toRingHom

private theorem expansion_C {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s a : K) : expansion L s (C a) = PowerSeries.C (algebraMap K L a) := by
  simp [expansion, Polynomial.coeToPowerSeries.algHom_apply]

private theorem expansion_X {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : K) : expansion L s X = PowerSeries.X + PowerSeries.C (algebraMap K L s) := by
  simp [expansion, Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_add]

private theorem expansion_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : K) : Function.Injective (expansion L s) := by
  have h₁ : Function.Injective (Polynomial.coeToPowerSeries.algHom L : K[X] →ₐ[K] PowerSeries L) := by
    intro p q hpq
    simp only [Polynomial.coeToPowerSeries.algHom_apply] at hpq
    exact Polynomial.coe_injective K (PowerSeries.map_injective _ (algebraMap K L).injective hpq)
  have h₂ : Function.Injective (aeval (X + C s) : K[X] →ₐ[K] K[X]).toRingHom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    change aeval (X + C s : K[X]) p = 0 at hp
    rw [← comp_eq_aeval, comp_X_add_C_eq_zero_iff] at hp
    exact hp
  exact h₁.comp h₂

private theorem expansion_residue {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : K) :
    PowerSeries.constantCoeff.comp (expansion L s) =
      (algebraMap K L).comp (evalRingHom s) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [expansion_C, PowerSeries.constantCoeff_C]
  · simp [expansion_X, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]

/-- A simple root of the reduction lifts after normalizing the leading coefficient. -/
private theorem liftRoot {L : Type*} [Field L] (p : (PowerSeries L)[X])
    (hlc : IsUnit p.leadingCoeff) {x : L}
    (hx : (p.map PowerSeries.constantCoeff).IsRoot x)
    (hd : (p.map PowerSeries.constantCoeff).derivative.eval x ≠ 0) :
    ∃ y, p.IsRoot y ∧ PowerSeries.constantCoeff y = x := by
  let I := IsLocalRing.maximalIdeal (PowerSeries L)
  let : IsAdicComplete I (PowerSeries L) := by
    dsimp [I]
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let c : (PowerSeries L)ˣ := hlc.unit⁻¹
  let a := PowerSeries.C x
  have heval (q : (PowerSeries L)[X]) :
      PowerSeries.constantCoeff (q.eval a) = (q.map PowerSeries.constantCoeff).eval x := by
    rw [← Polynomial.eval₂_at_apply, eval_map]
    simp [a, PowerSeries.constantCoeff_C]
  have hroot : (C (c : PowerSeries L) * p).eval a ∈ I := by
    rw [show I = RingHom.ker (PowerSeries.constantCoeff (R := L)) from
      PowerSeries.ker_coeff_eq_max_ideal.symm, RingHom.mem_ker, eval_mul, eval_C,
      map_mul, heval, IsRoot.def.mp hx, mul_zero]
  have hderiv : IsUnit ((C (c : PowerSeries L) * p).derivative.eval a) := by
    rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    refine c.isUnit.mul (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
    rw [heval, ← derivative_map]
    exact isUnit_iff_ne_zero.mpr hd
  have hmonic : (C (c : PowerSeries L) * p).Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [← hlc.unit_spec]
    exact Units.inv_mul hlc.unit
  obtain ⟨y, hy, hy'⟩ := HenselianRing.is_henselian (I := I) _ hmonic a hroot
    (hderiv.map (Ideal.Quotient.mk I))
  refine ⟨y, ?_, ?_⟩
  · rw [IsRoot.def, eval_mul, eval_C, mul_eq_zero] at hy
    exact hy.resolve_left c.ne_zero
  · change y - a ∈ IsLocalRing.maximalIdeal (PowerSeries L) at hy'
    rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, map_sub, sub_eq_zero] at hy'
    simpa [a, PowerSeries.constantCoeff_C] using hy'

private def laurentMap {L : Type*} [Field L] (g : L →+* L) :
    LaurentSeries L →+* LaurentSeries L where
  toFun y := y.map g
  map_zero' := HahnSeries.map_zero g.toMonoidWithZeroHom.toZeroHom
  map_one' := HahnSeries.map_one g.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add g.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul g.toNonUnitalRingHom

/-- Act on Laurent series by acting on each coefficient. -/
private def laurentEquiv {L : Type*} [Field L] (g : L ≃+* L) :
    LaurentSeries L ≃+* LaurentSeries L :=
  { laurentMap g.toRingHom with
    invFun := laurentMap g.symm.toRingHom
    left_inv := fun y => HahnSeries.ext (funext fun n => g.symm_apply_apply (y.coeff n))
    right_inv := fun y => HahnSeries.ext (funext fun n => g.apply_symm_apply (y.coeff n)) }

private theorem laurentEquiv_coeff {L : Type*} [Field L] (g : L ≃+* L)
    (y : LaurentSeries L) (n : ℤ) :
    (laurentEquiv g y).coeff n = g (y.coeff n) := rfl

private theorem laurentEquiv_C {L : Type*} [Field L] (g : L ≃+* L) (a : L) :
    laurentEquiv g (HahnSeries.C a : LaurentSeries L) = HahnSeries.C (g a) :=
  HahnSeries.map_C a g.toRingHom

private theorem laurentEquiv_parameter {L : Type*} [Field L] (g : L ≃+* L) :
    laurentEquiv g (HahnSeries.single 1 1 : LaurentSeries L) = HahnSeries.single 1 1 := by
  change (HahnSeries.single 1 1 : LaurentSeries L).map
    g.toRingHom.toMonoidWithZeroHom.toZeroHom = _
  rw [HahnSeries.map_single]
  change HahnSeries.single (1 : ℤ) (g 1) = _
  rw [map_one]

private theorem laurentEquiv_fixes_expansion {K L : Type*} [Field K] [Field L]
    [Algebra K L] (s : K) (g : L ≃ₐ[K] L) (p : K[X]) :
    laurentEquiv g.toRingEquiv (algebraMap (PowerSeries L) (LaurentSeries L) (expansion L s p)) =
      algebraMap (PowerSeries L) (LaurentSeries L) (expansion L s p) := by
  let j := (algebraMap (PowerSeries L) (LaurentSeries L)).comp (expansion L s)
  change laurentEquiv g.toRingEquiv (j p) = j p
  have he : (laurentEquiv g.toRingEquiv).toRingHom.comp j = j := by
    apply Polynomial.ringHom_ext
    · intro a
      change laurentEquiv g.toRingEquiv (↑(expansion L s (C a))) = ↑(expansion L s (C a))
      rw [expansion_C, PowerSeries.coe_C, laurentEquiv_C]
      exact congrArg HahnSeries.C (g.commutes a)
    · change laurentEquiv g.toRingEquiv (↑(expansion L s X)) = ↑(expansion L s X)
      rw [expansion_X, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C,
        map_add, laurentEquiv_parameter, laurentEquiv_C]
      exact congrArg (fun a : L => HahnSeries.single (1 : ℤ) (1 : L) + HahnSeries.C a)
        (g.commutes s)
  exact RingHom.congr_fun he p

private theorem constantCoeff_in_laurent {L : Type*} [Field L] (y : PowerSeries L) :
    (algebraMap (PowerSeries L) (LaurentSeries L) y).coeff 0 = PowerSeries.constantCoeff y := by
  change (y : LaurentSeries L).coeff (0 : ℕ) = _
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]

end

end OMA.Mo38076

open OMA.Mo38076 in
theorem OMA.solution : type_of% @OMA.S_mo_38076.main := by
  classical
  intro K _ f s₀ f₀ fK hdeg hsep
  let L := f₀.SplittingField
  let E := LaurentSeries L
  let j := (algebraMap (PowerSeries L) E).comp (expansion L s₀)
  have hj : Function.Injective j :=
    (FaithfulSMul.algebraMap_injective (PowerSeries L) E).comp (expansion_injective s₀)
  let : Algebra (RatFunc K) E := (IsFractionRing.lift hj).toAlgebra
  have halg (p : K[X]) :
      algebraMap (RatFunc K) E (algebraMap K[X] (RatFunc K) p) = j p :=
    IsFractionRing.lift_algebraMap hj p
  let P := f.map (expansion L s₀)
  have hred : P.map PowerSeries.constantCoeff = f₀.map (algebraMap K L) := by
    simp only [P, f₀, Polynomial.map_map, expansion_residue]
  have hPdeg : P.natDegree = f₀.natDegree :=
    (natDegree_map_eq_of_injective (expansion_injective s₀) f).trans hdeg.symm
  have hunit : IsUnit P.leadingCoeff := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    change PowerSeries.constantCoeff (P.coeff P.natDegree) ≠ 0
    rw [← coeff_map, hred, hPdeg, coeff_map, coeff_natDegree]
    simpa only [map_zero] using
      (algebraMap K L).injective.ne (leadingCoeff_ne_zero.mpr hsep.ne_zero)
  have hexpand : fK.map (algebraMap (RatFunc K) E) = P.map (algebraMap (PowerSeries L) E) := by
    simp only [fK, P, Polynomial.map_map]
    congr 1
    exact RingHom.ext halg
  have hfK : fK ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective K)).mpr
    intro hf
    exact hsep.ne_zero (by simp [f₀, hf])
  have hlift (x : f₀.rootSet L) :
      ∃ y : PowerSeries L, P.IsRoot y ∧ PowerSeries.constantCoeff y = x.val := by
    have hx := (mem_rootSet.mp x.property).2
    have hd := hsep.aeval_derivative_ne_zero hx
    apply liftRoot P hunit
    · simpa only [hred, IsRoot.def, eval_map, ← aeval_def] using hx
    · simpa only [hred, derivative_map, eval_map, ← aeval_def] using hd
  choose y hy using hlift
  let liftToRoots (x : f₀.rootSet L) : fK.rootSet E :=
    ⟨algebraMap (PowerSeries L) E (y x), mem_rootSet.mpr ⟨hfK, by
      rw [aeval_def, ← eval_map, hexpand, eval_map, eval₂_at_apply, IsRoot.def.mp (hy x).1,
        map_zero]⟩⟩
  have hLift_inj : Function.Injective liftToRoots := by
    intro x x' h
    have h' : y x = y x' :=
      (FaithfulSMul.algebraMap_injective (PowerSeries L) E) (congrArg Subtype.val h)
    apply Subtype.ext
    rw [← (hy x).2, ← (hy x').2, h']
  have hsplit : (fK.map (algebraMap (RatFunc K) E)).Splits := by
    rw [splits_iff_card_roots]
    apply le_antisymm (card_roots' _)
    calc
      _ = f₀.natDegree := by
        rw [natDegree_map, show fK.natDegree = f.natDegree from
          natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K) f, hdeg]
      _ = Nat.card (f₀.rootSet L) := by
        rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep (SplittingField.splits f₀)]
      _ ≤ Nat.card (fK.rootSet E) := Nat.card_le_card_of_injective liftToRoots hLift_inj
      _ ≤ _ := by
        rw [Nat.card_coe_set_eq, rootSet_def, Set.ncard_coe_finset]
        exact Multiset.toFinset_card_le _
  let : Fact ((fK.map (algebraMap (RatFunc K) E)).Splits) := ⟨hsplit⟩
  let act : f₀.Gal →* (E ≃ₐ[RatFunc K] E) :=
    { toFun := fun g =>
        AlgEquiv.ofRingEquiv (f := laurentEquiv g.toRingEquiv) fun r => by
          have he : (laurentEquiv g.toRingEquiv).toRingHom.comp (algebraMap (RatFunc K) E) =
              algebraMap (RatFunc K) E := by
            apply IsFractionRing.ringHom_ext (A := K[X])
            intro p
            simp only [RingHom.comp_apply, halg]
            exact laurentEquiv_fixes_expansion s₀ g p
          exact RingHom.congr_fun he r
      map_one' := by
        apply AlgEquiv.ext
        intro z
        apply HahnSeries.ext
        rfl
      map_mul' := fun g h => by
        apply AlgEquiv.ext
        intro z
        apply HahnSeries.ext
        rfl }
  refine ⟨(Gal.restrict fK E).comp act, ?_⟩
  intro g h he
  apply Gal.ext f₀
  intro x hx
  let r := liftToRoots ⟨x, hx⟩
  have haction : act g r.val = act h r.val := by
    rw [← Gal.restrict_smul, ← Gal.restrict_smul]
    exact congrArg (fun σ : fK.Gal => ((σ • r : fK.rootSet E) : E)) he
  have hcoeff := congrArg (fun z : E => z.coeff 0) haction
  change (laurentEquiv g.toRingEquiv r.val).coeff 0 =
    (laurentEquiv h.toRingEquiv r.val).coeff 0 at hcoeff
  rw [laurentEquiv_coeff, laurentEquiv_coeff] at hcoeff
  change g ((algebraMap (PowerSeries L) E (y ⟨x, hx⟩)).coeff 0) =
    h ((algebraMap (PowerSeries L) E (y ⟨x, hx⟩)).coeff 0) at hcoeff
  rwa [constantCoeff_in_laurent, (hy ⟨x, hx⟩).2] at hcoeff
