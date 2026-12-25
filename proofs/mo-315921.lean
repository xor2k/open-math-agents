import OMAStatements.S_mo_315921
import Mathlib

open OMA.S_mo_315921

open IsLocalRing Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_315921.main := by
  intro R _ _ S _ _ _ φ₀
  have hqp : (RingHom.ker φ₀.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hf, hstd⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker φ₀.toRingHom)
  have hf0 : φ₀ f ≠ 0 := fun h => hf (RingHom.mem_ker.2 h)
  obtain ⟨P⟩ := hstd.nonempty_standardEtalePresentation
  set Sf := Localization.Away f
  set ι : S →ₐ[R] Sf := IsScalarTower.toAlgHom R S Sf with hι
  have hres : ∀ a : R, residue R a = algebraMap R (ResidueField R) a := fun _ => rfl
  let eq : Sf ≃ₐ[R] P.P.Ring := P.equivRing
  have hsurj : Function.Surjective (residue R) := residue_surjective
  have hunit : ∀ a : R, residue R a ≠ 0 → IsUnit a := fun a ha =>
    (residue_ne_zero_iff_isUnit a).1 ha
  have huf0 : ∀ y : S, y = f → IsUnit (φ₀.toRingHom y) := fun y hy => by
    subst hy
    exact isUnit_iff_ne_zero.2 hf0
  let ψ₀r : Sf →+* ResidueField R :=
    IsLocalization.Away.lift (S := Sf) f (g := φ₀.toRingHom) (huf0 f rfl)
  have hψ₀ι : ∀ y : S, ψ₀r (ι y) = φ₀ y := fun y =>
    IsLocalization.Away.lift_eq f (huf0 f rfl) y
  let ψ₀ : Sf →ₐ[R] ResidueField R :=
    { ψ₀r with
      commutes' := fun a => by
        show ψ₀r (algebraMap R Sf a) = _
        rw [← ι.commutes, hψ₀ι, φ₀.commutes] }
  set χ₀ : P.P.Ring →ₐ[R] ResidueField R := ψ₀.comp eq.symm.toAlgHom with hχ₀
  have hx0 := (P.P.homEquiv χ₀).2
  set x0 : ResidueField R := (P.P.homEquiv χ₀).1 with hx0def
  have hx0' : χ₀ P.P.X = x0 := rfl
  obtain ⟨a0, ha0⟩ := hsurj x0
  have haev : ∀ (g : R[X]) (a : R), residue R (g.eval a) = aeval (residue R a) g := by
    intro g a
    rw [aeval_def, hres, ← coe_aeval_eq_eval]
    exact (aeval_algebraMap_apply_eq_algebraMap_eval (A := ResidueField R) a g).symm ▸ rfl
  have hfm : P.P.f.eval a0 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, haev, ha0]
    exact hx0.1
  have hfd : IsUnit (P.P.f.derivative.eval a0) := by
    apply hunit
    rw [haev, ha0]
    exact (StandardEtalePair.HasMap.isUnit_derivative_f P.P hx0).ne_zero
  obtain ⟨a, haroot, haa⟩ :=
    HenselianLocalRing.is_henselian P.P.f P.P.monic_f a0 hfm hfd
  have hares : residue R a = x0 := by
    rw [← ha0, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact haa
  have haR : P.P.HasMap a := by
    constructor
    · rw [coe_aeval_eq_eval]
      exact haroot
    · rw [coe_aeval_eq_eval]
      apply hunit
      rw [haev, hares]
      exact hx0.2.ne_zero
  set χ : P.P.Ring →ₐ[R] R := P.P.lift a haR with hχ
  set φ : S →ₐ[R] R := χ.comp (eq.toAlgHom.comp ι) with hφ
  have hcomp : (Algebra.ofId R (ResidueField R)).comp χ = χ₀ := by
    apply StandardEtalePair.hom_ext
    rw [hx0', ← hares]
    show algebraMap R (ResidueField R) (χ P.P.X) = residue R a
    rw [hχ, StandardEtalePair.lift_X]
    rfl
  have hφres : ∀ y, residue R (φ y) = φ₀ y := by
    intro y
    have h := DFunLike.congr_fun hcomp (eq (ι y))
    change residue R (χ (eq (ι y))) = ψ₀ (eq.symm (eq (ι y))) at h
    rw [eq.symm_apply_apply] at h
    change residue R (χ (eq (ι y))) = φ₀ y
    rw [h]
    exact hψ₀ι y
  refine ⟨φ, hφres, ?_⟩
  intro ψ hψ
  have huψ : ∀ (ρ : S →ₐ[R] R), (∀ y, residue R (ρ y) = φ₀ y) →
      ∃ ρ' : P.P.Ring →ₐ[R] R, ρ'.comp (eq.toAlgHom.comp ι) = ρ ∧ residue R (ρ' P.P.X) = x0 := by
    intro ρ hρ
    have hu : ∀ y : S, y = f → IsUnit (ρ.toRingHom y) := fun y hy => by
      apply hunit
      change residue R (ρ y) ≠ 0
      rw [hρ, hy]
      exact hf0
    let ρr : Sf →+* R := IsLocalization.Away.lift (S := Sf) f (g := ρ.toRingHom) (hu f rfl)
    have hρι : ∀ y : S, ρr (ι y) = ρ y := fun y =>
      IsLocalization.Away.lift_eq f (hu f rfl) y
    let ρa : Sf →ₐ[R] R :=
      { ρr with
        commutes' := fun c => by
          show ρr (algebraMap R Sf c) = _
          rw [← ι.commutes, hρι, ρ.commutes] }
    refine ⟨ρa.comp eq.symm.toAlgHom, ?_, ?_⟩
    · ext y
      change ρr (eq.symm (eq (ι y))) = ρ y
      rw [eq.symm_apply_apply, hρι]
    · have h : (Algebra.ofId R (ResidueField R)).comp ρa = ψ₀ := by
        apply AlgHom.coe_ringHom_injective
        apply IsLocalization.ringHom_ext (Submonoid.powers f)
        ext y
        change residue R (ρr (ι y)) = ψ₀r (ι y)
        rw [hρι, hψ₀ι, hρ]
      exact DFunLike.congr_fun h (eq.symm P.P.X)
  obtain ⟨ρ', h1, h2⟩ := huψ ψ hψ
  have hb := (P.P.homEquiv ρ').2
  set b : R := (P.P.homEquiv ρ').1 with hbdef
  have h2' : residue R b = x0 := h2
  have hbroot : P.P.f.eval b = 0 := by
    have := hb.1
    rwa [coe_aeval_eq_eval] at this
  have hab : b = a := by
    obtain ⟨k, hk⟩ := Polynomial.binomExpansion P.P.f a (b - a)
    rw [add_sub_cancel, hbroot, haroot.eq_zero, zero_add] at hk
    have hda : IsUnit (P.P.f.derivative.eval a + k * (b - a)) := by
      apply hunit
      rw [map_add, map_mul, map_sub, h2', hares, sub_self, mul_zero, add_zero, haev, hares]
      exact (StandardEtalePair.HasMap.isUnit_derivative_f P.P hx0).ne_zero
    have hz : (P.P.f.derivative.eval a + k * (b - a)) * (b - a) = 0 := by
      linear_combination -hk
    exact sub_eq_zero.1 ((hda.mul_right_eq_zero).1 hz)
  have hρχ : ρ' = χ := by
    apply StandardEtalePair.hom_ext
    rw [hχ, StandardEtalePair.lift_X]
    exact hab
  rw [← h1, hρχ]
