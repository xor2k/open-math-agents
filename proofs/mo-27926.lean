import OMAStatements.S_mo_27926

/-!
In `𝔽₂(u,v)`, let `K` be the field of squares invariant under the variable swap.
The substitution `v ↦ v + ε` into the dual numbers fixes `K(u)` and moves `v`.
Since `v² ∈ K(u)`, the element `v` is inseparable over `K(u)`.
In the algebraic closure, the separable closure of `K(u)` contains `u` and the separable
closure of `K`, yet the variable swap sends `u` outside it.
-/

namespace MO27926

open IntermediateField Polynomial

private abbrev R := MvPolynomial Bool (ZMod 2)
private abbrev F := FractionRing R

private local instance : CharP F 2 :=
  charP_of_injective_ringHom
    (f := (algebraMap R F).comp (MvPolynomial.C : ZMod 2 →+* R))
    ((IsFractionRing.injective R F).comp (MvPolynomial.C_injective Bool (ZMod 2))) 2

private noncomputable def coordinate (i : Bool) : F :=
  algebraMap R F (MvPolynomial.X i)

private noncomputable def swapVariables : F ≃+* F :=
  IsFractionRing.ringEquivOfRingEquiv
    (MvPolynomial.renameEquiv (ZMod 2) (Equiv.swap false true)).toRingEquiv

private theorem swapVariables_coordinate (i : Bool) :
    swapVariables (coordinate i) = coordinate (!i) := by
  cases i <;> simp [swapVariables, coordinate,
    MvPolynomial.renameEquiv_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

private theorem swapVariables_involutive : Function.Involutive swapVariables := by
  have h : swapVariables.symm = swapVariables := by
    rw [swapVariables, IsFractionRing.ringEquivOfRingEquiv_symm, AlgEquiv.toRingEquiv_symm,
      MvPolynomial.renameEquiv_symm, Equiv.symm_swap]
  intro x
  rw [← h]
  exact swapVariables.symm_apply_apply x

/-- The ground field consists of the squares fixed by the variable swap. -/
private noncomputable def ground : Subfield F :=
  (frobenius F 2).fieldRange ⊓ swapVariables.toRingHom.eqLocusField (RingHom.id F)

private theorem trace_sq_mem_ground (x : F) : x ^ 2 + (swapVariables x) ^ 2 ∈ ground := by
  refine ⟨⟨x + swapVariables x, map_add (frobenius F 2) _ _⟩, ?_⟩
  change swapVariables (x ^ 2 + (swapVariables x) ^ 2) = _
  rw [map_add, map_pow, map_pow, swapVariables_involutive x, add_comm]
  rfl

private theorem norm_sq_mem_ground (x : F) : x ^ 2 * (swapVariables x) ^ 2 ∈ ground := by
  refine ⟨⟨x * swapVariables x, map_mul (frobenius F 2) _ _⟩, ?_⟩
  change swapVariables (x ^ 2 * (swapVariables x) ^ 2) = _
  rw [map_mul, map_pow, map_pow, swapVariables_involutive x, mul_comm]
  rfl

private theorem ground_isAlgebraic : Algebra.IsAlgebraic ground F := by
  constructor
  intro x
  let a : ground := ⟨_, trace_sq_mem_ground x⟩
  let b : ground := ⟨_, norm_sq_mem_ground x⟩
  refine ⟨X ^ 4 - C a * X ^ 2 + C b, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun p : ground[X] => p.coeff 4) h
    simp [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow] at hc
  · simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C]
    change x ^ 4 - (x ^ 2 + (swapVariables x) ^ 2) * x ^ 2 +
      x ^ 2 * (swapVariables x) ^ 2 = 0
    ring

/-- Leave the first variable fixed and add a square-zero infinitesimal to the second. -/
private noncomputable def perturbPolynomial : R →+* DualNumber F :=
  MvPolynomial.eval₂Hom
    ((TrivSqZeroExt.inlHom F F).comp ((algebraMap R F).comp MvPolynomial.C))
    (fun i => TrivSqZeroExt.inl (coordinate i) + if i then DualNumber.eps else 0)

private theorem fst_perturbPolynomial (p : R) : (perturbPolynomial p).fst = algebraMap R F p := by
  have h : (TrivSqZeroExt.fstHom F F F).toRingHom.comp perturbPolynomial = algebraMap R F := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [perturbPolynomial]
    · intro i
      cases i <;> simp [perturbPolynomial, coordinate]
  exact RingHom.congr_fun h p

private noncomputable def perturb : F →+* DualNumber F :=
  IsLocalization.lift (M := nonZeroDivisors R) (g := perturbPolynomial) fun p => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_perturbPolynomial, isUnit_iff_ne_zero]
    exact fun h => nonZeroDivisors.ne_zero p.property
      ((IsFractionRing.injective R F) (by simpa only [map_zero] using h))

private theorem fst_perturb (x : F) : (perturb x).fst = x := by
  have h : (TrivSqZeroExt.fstHom F F F).toRingHom.comp perturb = RingHom.id F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    apply RingHom.ext
    intro p
    change (perturb (algebraMap R F p)).fst = algebraMap R F p
    rw [perturb, IsLocalization.lift_eq, fst_perturbPolynomial]
  exact RingHom.congr_fun h x

private theorem perturb_coordinate (i : Bool) :
    perturb (coordinate i) = TrivSqZeroExt.inl (coordinate i) + if i then DualNumber.eps else 0 := by
  simp [coordinate, perturb, perturbPolynomial]

private theorem perturb_square (x : F) : perturb (x ^ 2) = TrivSqZeroExt.inl (x ^ 2) := by
  rw [map_pow, pow_two]
  apply TrivSqZeroExt.ext
  · simp [fst_perturb, pow_two]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_inl, fst_perturb]
    rw [mul_comm (perturb x).snd x, ← two_mul, CharP.ofNat_eq_zero F 2, zero_mul]

private theorem true_not_mem_adjoin_false : coordinate true ∉ ground⟮coordinate false⟯ := by
  let fixed := perturb.eqLocusField (TrivSqZeroExt.inlHom F F)
  have hground (x : ground) : algebraMap ground F x ∈ fixed := by
    obtain ⟨y, hy⟩ := x.property.1
    change perturb x.val = TrivSqZeroExt.inl x.val
    rw [← hy]
    exact perturb_square y
  let fixed' : IntermediateField ground F := fixed.toIntermediateField hground
  have hle : ground⟮coordinate false⟯ ≤ fixed' := by
    refine adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    change perturb (coordinate false) = TrivSqZeroExt.inl (coordinate false)
    simp [perturb_coordinate]
  intro hv
  have hh : (perturb (coordinate true)).snd = (0 : F) :=
    congrArg TrivSqZeroExt.snd (hle hv : perturb (coordinate true) = _)
  simp [perturb_coordinate] at hh

private theorem not_preserved_on_singleton {K M : Type} [Field K] [Field M] [Algebra K M]
    [IsAlgClosed M] [Algebra.IsAlgebraic K M] (E : IntermediateField K M)
    (hE : separableClosure K M ≤ E) {u : M} (hu : u ∈ E) (g : M ≃ₐ[K] M)
    (hgu : g u ∉ E) : ¬ (type_of% @OMA.S_mo_27926.main) := by
  intro h
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  let f : C(Unit, M) := ContinuousMap.const Unit u
  have hg := h K M Unit Unit (fun _ => Set.univ) (fun _ => isClosed_univ)
    (fun _ => E) (fun _ => hE) f (fun _ _ _ => hu) g
  exact hgu (hg.2 () (x := ()) (Set.mem_univ _))

private theorem field_counterexample : ¬ (type_of% @OMA.S_mo_27926.main) := by
  let K := ↥ground
  let M := AlgebraicClosure F
  let _ : Algebra.IsAlgebraic K F := ground_isAlgebraic
  let _ : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K F M
  let _ : CharP M 2 := charP_of_injective_ringHom (algebraMap F M).injective 2
  let j := IsScalarTower.toAlgHom K F M
  let u := j (coordinate false)
  let v := j (coordinate true)
  let U := K⟮u⟯
  let E : IntermediateField K M := (separableClosure U M).restrictScalars K
  have hE : separableClosure K M ≤ E := separableClosure.le_restrictScalars K U M
  have hu : u ∈ U := mem_adjoin_simple_self K u
  have huE : u ∈ E := le_restrictScalars_separableClosure U hu
  have hmap : K⟮coordinate false⟯.map j = U := by
    change (adjoin K {coordinate false}).map j = adjoin K {j (coordinate false)}
    rw [adjoin_map, Set.image_singleton]
  have hvU : v ∉ U := by
    intro hv
    rw [← hmap] at hv
    exact true_not_mem_adjoin_false ((map_mem_map _ j).mp hv)
  have hvsq : v ^ 2 ∈ U := by
    have htrace : u ^ 2 + v ^ 2 ∈ U := by
      let a : K := ⟨_, trace_sq_mem_ground (coordinate false)⟩
      have ha : algebraMap K M a = u ^ 2 + v ^ 2 := by
        change j ((coordinate false) ^ 2 + (swapVariables (coordinate false)) ^ 2) = _
        simp only [map_add, map_pow, swapVariables_coordinate]
        rfl
      rw [← ha]
      exact U.algebraMap_mem a
    have hsub : u ^ 2 + v ^ 2 - u ^ 2 ∈ U := U.sub_mem htrace (U.pow_mem hu 2)
    rwa [add_sub_cancel_left] at hsub
  have hvE : v ∉ E := by
    intro hv
    have hsep : IsSeparable U v :=
      mem_separableClosure_iff.mp (show v ∈ separableClosure U M from hv)
    let _ : CharP U 2 := (algebraMap U M).charP (algebraMap U M).injective 2
    have hdegree : (minpoly U v).natSepDegree = 1 :=
      (minpoly.natSepDegree_eq_one_iff_pow_mem 2).2 ⟨1, ⟨⟨_, hvsq⟩, rfl⟩⟩
    rw [hsep.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at hdegree
    obtain ⟨y, hy⟩ := hdegree
    exact hvU (hy ▸ y.property)
  let e : M ≃+* M := IsAlgClosure.equivOfEquiv M M swapVariables
  let g : M ≃ₐ[K] M := AlgEquiv.ofRingEquiv (f := e) (by
    intro c
    change e (algebraMap F M c.val) = algebraMap F M c.val
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    exact congrArg (algebraMap F M) c.property.2)
  have hgu : g u = v := by
    change IsAlgClosure.equivOfEquiv M M swapVariables (algebraMap F M (coordinate false)) =
      algebraMap F M (coordinate true)
    rw [IsAlgClosure.equivOfEquiv_algebraMap, swapVariables_coordinate]
    rfl
  exact not_preserved_on_singleton E hE huE g (by rw [hgu]; exact hvE)

end MO27926

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27926.main) := by
  exact MO27926.field_counterexample
