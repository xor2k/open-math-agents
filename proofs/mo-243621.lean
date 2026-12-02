import OMAStatements.S_mo_243621
import Mathlib

namespace OMAH243621
open IsLocalRing Polynomial

theorem lift (B : Type*) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B] [Finite (ResidueField B)] (x : B) (hxB : x ∉ maximalIdeal B) :
  ∃ ζ : B, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 ∧ ζ - x ∈ maximalIdeal B := by
  let _ := Fintype.ofFinite (ResidueField B)
  set q := Fintype.card (ResidueField B) with hqdef
  have hq : (q : ResidueField B) = 0 := FiniteField.cast_card_eq_zero _
  have hq2 : 1 < q := Fintype.one_lt_card
  have hmon : (X ^ q - X : B[X]).Monic := by
    apply Polynomial.monic_X_pow_sub; simp; omega
  have he : eval x (X ^ q - X : B[X]) ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff]; simp only [eval_sub, eval_pow, eval_X, map_sub, map_pow]; rw [hqdef, FiniteField.pow_card, sub_self]
  have hd : IsUnit ((Ideal.Quotient.mk (maximalIdeal B)) (eval x (derivative (X ^ q - X : B[X])))) := by
    change IsUnit (residue B _); rw [isUnit_iff_ne_zero]; simp [Polynomial.derivative_X_pow, hq]
  obtain ⟨ζ, hroot, hζx⟩ := HenselianRing.is_henselian (I := maximalIdeal B) (X ^ q - X : B[X]) hmon x he hd
  · have hζ : IsUnit ζ := by
      by_contra hu
      have : ζ ∈ maximalIdeal B := (mem_maximalIdeal ζ).mpr hu
      exact hxB (by simpa using (maximalIdeal B).sub_mem this hζx)
    refine ⟨ζ, q - 1, by omega, ?_, hζx⟩
    have h1 : ζ ^ q = ζ := by simpa [sub_eq_zero] using hroot
    have h2 : ζ ^ (q - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), h1, one_mul]
    exact hζ.mul_right_cancel h2

theorem sol : type_of% @OMA.S_mo_243621.main := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ p l hp hl hlp hpA hinj hrank hunr
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  -- residue fields
  let kA := A ⧸ maximalIdeal A
  let kB := B ⧸ (maximalIdeal A).map (algebraMap A B)
  have htr : ∀ x : B, Algebra.trace kA kB (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (Algebra.trace A B x) := fun x => Algebra.trace_quotient_mk x
  -- a nonzero residue class of trace zero
  have hker : ∃ y : kB, y ≠ 0 ∧ Algebra.trace kA kB y = 0 := by
    have hfr : Module.finrank kA kB = l := by
      rw [finrank_quotient_map]; exact hrank
    have : Module.Finite kA kB := Module.Finite.of_restrictScalars_finite A _ _
    by_contra h
    push Not at h
    have hinjT : Function.Injective (Algebra.trace kA kB) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      by_contra hy0
      exact h y hy0 hy
    have := LinearMap.finrank_le_finrank_of_injective hinjT
    rw [hfr, Module.finrank_self] at this
    have := hl.two_le
    omega
  obtain ⟨y, hy0, hy⟩ := hker
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- Hensel lift of x to a root of unity
  have hlift : ∃ ζ : B, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 ∧ ζ - x ∈ (maximalIdeal A).map (algebraMap A B) := by
    have hxB : x ∉ maximalIdeal B := by
      intro hx; apply hy0; rw [Ideal.Quotient.eq_zero_iff_mem, hunr]; exact hx
    have : Module.Finite kA kB := Module.Finite.of_restrictScalars_finite A _ _
    have : Finite kA := (inferInstance : Finite (ResidueField A))
    have hfin : Finite kB := Module.finite_of_finite kA
    have : Finite (ResidueField B) := by
      change Finite (B ⧸ maximalIdeal B); rw [← hunr]; exact hfin
    rw [hunr]; exact lift B x hxB
  obtain ⟨ζ, n, hn, hζ, hζx⟩ := hlift
  refine ⟨ζ, n, hn, hζ, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← htr]
  have : (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B)) ζ) = Ideal.Quotient.mk _ x :=
    Ideal.Quotient.eq.mpr hζx
  rw [this]; exact hy

end OMAH243621

theorem OMA.solution : type_of% @OMA.S_mo_243621.main := OMAH243621.sol
