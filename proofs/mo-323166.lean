import OMAStatements.S_mo_323166

open scoped DualNumber DirectSum
open OMA.S_mo_323166

private def derivationOfLift {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {p : A →ₐ[K] K} (f : LiftAt p) : DerivationAt p :=
  ⟨(TrivSqZeroExt.sndHom (R := K) (M := K)).comp f.val.toLinearMap, by
    intro a b
    change (f.val (a * b)).snd = p a * (f.val b).snd + (f.val a).snd * p b
    rw [map_mul, DualNumber.snd_mul, f.property a, f.property b]⟩

-- Form the lift from its value and derivation coordinates.
-- adapted from `jet` in proofs/mo-239178.lean
private def liftOfDerivation {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {p : A →ₐ[K] K} (D : DerivationAt p) : LiftAt p := by
  have h_one : D.val 1 = 0 := by
    have h : D.val 1 = D.val 1 + D.val 1 := by
      simpa using D.property 1 1
    exact add_left_cancel (show D.val 1 + D.val 1 = D.val 1 + 0 by simpa using h.symm)
  refine ⟨{
    toFun := fun a => ⟨p a, D.val a⟩
    map_one' := TrivSqZeroExt.ext (map_one p) h_one
    map_mul' := fun a b => TrivSqZeroExt.ext (map_mul p a b) (D.property a b)
    map_zero' := TrivSqZeroExt.ext (map_zero p) (map_zero D.val)
    map_add' := fun a b => TrivSqZeroExt.ext (map_add p a b) (map_add D.val a b)
    commutes' := ?_ }, fun _ => rfl⟩
  intro r
  apply TrivSqZeroExt.ext
  · exact p.commutes r
  · change D.val (algebraMap K A r) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h_one, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_323166.main := by
  constructor
  · intro K A _ _ _ p
    refine ⟨⟨derivationOfLift, liftOfDerivation, ?_, ?_⟩⟩
    · intro f
      apply Subtype.ext
      apply AlgHom.ext
      intro a
      exact TrivSqZeroExt.ext (f.property a).symm rfl
    · intro D
      apply Subtype.ext
      apply LinearMap.ext
      intro a
      rfl
  · intro K _ M _ _ d hd
    let V := ⨁ i, M i
    let δ : Module.End K V :=
      DirectSum.toModule K ℤ V fun i => (DirectSum.lof K ℤ M (i - 1)).comp (d i)
    have hδ (i : ℤ) (x : M i) :
        δ (DirectSum.lof K ℤ M i x) = DirectSum.lof K ℤ M (i - 1) (d i x) :=
      DirectSum.toModule_lof K i x
    have hδ_sq : δ * δ = 0 := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Module.End.mul_apply, hδ, hd, map_zero,
        LinearMap.zero_apply]
    -- adapted from `realize_nilpotent` in proofs/mo-482456.lean
    let e : {fe : (K →ₐ[K] Module.End K V) × Module.End K V //
        fe.2 * fe.2 = 0 ∧ ∀ a, Commute fe.2 (fe.1 a)} :=
      ⟨(Algebra.ofId K (Module.End K V), δ), hδ_sq, fun a => (Algebra.commutes a δ).symm⟩
    let ρ := DualNumber.lift e
    have hρ : ρ DualNumber.eps = δ := DualNumber.lift_apply_eps e
    refine ⟨ρ, fun i x => by rw [hρ, hδ], ?_⟩
    intro σ hσ
    apply DualNumber.algHom_ext
    rw [hρ]
    apply DirectSum.linearMap_ext
    intro i
    exact LinearMap.ext fun x => (hσ i x).trans (hδ i x).symm
