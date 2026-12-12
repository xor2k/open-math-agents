import OMAStatements.S_mo_294743

namespace OMA.S_mo_294743.Solution

open Finsupp

private lemma naturalFamily_iff_commutes {K : Type*} [Field K] (D : Fibres K)
    {R : Type*} [CommRing R] [Algebra K R] (T : D.Entry → R) :
    D.NaturalFamily T ↔ D.Commutes T := by
  simp only [Fibres.NaturalFamily, Fibres.Commutes, Fibres.rel, map_sub, map_sum,
    Finsupp.linearCombination_single, Algebra.smul_def, sub_eq_zero]
  refine forall₅_congr fun X Y f i j => ?_
  simp only [mul_comm (algebraMap K R (D.b f _ j))]

private def relSet {K : Type*} [Field K] (D : Fibres K) : Set (D.Entry →₀ K) :=
  {v | ∃ (X Y : D.Obj) (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)),
    v = D.rel f i j}

private noncomputable def relSpan {K : Type*} [Field K]
    (D : Fibres K) : Submodule K (D.Entry →₀ K) :=
  Submodule.span K (relSet D)

private lemma relSpan_le_ker {K : Type*} [Field K] (D : Fibres K)
    {R : Type*} [CommRing R] [Algebra K R] {T : D.Entry → R}
    (hT : D.NaturalFamily T) :
    relSpan D ≤ LinearMap.ker (linearCombination K T) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X, Y, f, i, j, rfl⟩
  exact LinearMap.mem_ker.mpr (hT f i j)

private lemma mem_relSpan {K : Type*} [Field K] (D : Fibres K) (v : D.Entry →₀ K)
    (hv : ∀ T : D.Entry → K, D.NaturalFamily T → linearCombination K T v = 0) :
    v ∈ relSpan D := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := relSpan D),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  let T : D.Entry → K := fun i => φ (single i 1)
  have hφ_eq (w : D.Entry →₀ K) : φ w = linearCombination K T w := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i a =>
      simp only [T, linearCombination_single]
      rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [hφ_eq v]
  apply hv T
  intro X Y f i j
  rw [← hφ_eq]
  exact hφ (D.rel f i j) (Submodule.subset_span ⟨X, Y, f, i, j, rfl⟩)

private lemma linearMap_eq_of_eq_on_c {K : Type*} [Field K] {D : Fibres K}
    {P : Type*} [CommRing P] [Algebra K P] {c : D.Entry → P}
    (hsurj : Function.Surjective (linearCombination K c))
    {R : Type*} [CommRing R] [Algebra K R] {l₁ l₂ : P →ₗ[K] R}
    (h : ∀ i, l₁ (c i) = l₂ (c i)) : l₁ = l₂ := by
  apply LinearMap.ext
  intro p
  obtain ⟨v, rfl⟩ := hsurj p
  simp only [LinearMap.map_finsupp_linearCombination]
  have hcomp : l₁ ∘ c = l₂ ∘ c := funext h
  rw [hcomp]

private lemma linear_part {K : Type*} [Field K] (D : Fibres K)
    {P : Type*} [CommRing P] [Algebra K P] {c : D.Entry → P} (hc : D.DualData c)
    {R : Type*} [CommRing R] [Algebra K R] (T : D.Entry → R) :
    D.Commutes T ↔ ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
  rw [← naturalFamily_iff_commutes]
  constructor
  · intro hT
    have hker : LinearMap.ker (linearCombination K c) ≤
        LinearMap.ker (linearCombination K T) := by
      intro v hv
      apply relSpan_le_ker D hT
      exact mem_relSpan D v ((hc.equalOnFamilies v).mp (LinearMap.mem_ker.mp hv))
    let q := (LinearMap.ker (linearCombination K c)).liftQ (linearCombination K T) hker
    let e := (linearCombination K c).quotKerEquivOfSurjective hc.finiteExpansion
    let l : P →ₗ[K] R := q.comp e.symm.toLinearMap
    have hl (i : D.Entry) : l (c i) = T i := by
      have hi : e (Submodule.Quotient.mk (single i (1 : K))) = c i := by
        simp [e, LinearMap.quotKerEquivOfSurjective_apply_mk]
      simp only [l, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ← hi,
        LinearEquiv.symm_apply_apply]
      simp [q]
    exact ⟨l, hl, fun l' hl' =>
      linearMap_eq_of_eq_on_c hc.finiteExpansion (fun i => (hl' i).trans (hl i).symm)⟩
  · rintro ⟨l, hl, -⟩ X Y f i j
    have hrel : linearCombination K c (D.rel f i j) = 0 :=
      (hc.equalOnFamilies _).mpr fun _ hT => hT f i j
    have h0 := congrArg l hrel
    rw [map_zero, LinearMap.map_finsupp_linearCombination] at h0
    have hcomp : l ∘ c = T := funext hl
    rwa [hcomp] at h0

private lemma algebra_part {K : Type*} [Field K] (D : Fibres K)
    {P : Type*} [CommRing P] [Algebra K P] {c : D.Entry → P} (hc : D.DualData c)
    {R : Type*} [CommRing R] [Algebra K R] (T : D.Entry → R) :
    D.Commutes T ∧ D.TensorCompatible T ↔ ∃! χ : P →ₐ[K] R, ∀ i, χ (c i) = T i := by
  constructor
  · rintro ⟨hT, hTC⟩
    obtain ⟨l, hl, huniq⟩ := (linear_part D hc T).mp hT
    have hone : l 1 = 1 := by
      rw [← hc.counit, hl, hTC.1]
    have hmul : ∀ x y, l (x * y) = l x * l y := by
      intro x y
      obtain ⟨v, rfl⟩ := hc.finiteExpansion x
      obtain ⟨w, rfl⟩ := hc.finiteExpansion y
      simp only [linearCombination_apply, Finsupp.sum]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_smul_comm, ← hc.coproduct, map_smul, hl, hTC.2,
        map_smul, map_smul, hl, hl, smul_mul_smul_comm]
    let χ : P →ₐ[K] R := AlgHom.ofLinearMap l hone hmul
    refine ⟨χ, hl, fun χ' hχ' => ?_⟩
    exact AlgHom.toLinearMap_injective (huniq χ'.toLinearMap hχ')
  · rintro ⟨χ, hχ, -⟩
    refine ⟨(linear_part D hc T).mpr ⟨χ.toLinearMap, hχ, fun l' hl' => ?_⟩, ?_⟩
    · exact linearMap_eq_of_eq_on_c (D := D) (c := c) hc.finiteExpansion
        (R := R) (l₁ := l') (l₂ := χ.toLinearMap)
        (fun i => (hl' i).trans (hχ i).symm)
    · constructor
      · rw [← hχ D.u, hc.counit, map_one]
      · intro i j
        rw [← hχ (D.prodEntry i j), hc.coproduct, map_mul, hχ i, hχ j]

end OMA.S_mo_294743.Solution

theorem OMA.solution : type_of% @OMA.S_mo_294743.main := by
  intro K _ D P _ _ c hc R _ _
  exact ⟨OMA.S_mo_294743.Solution.linear_part D hc,
    OMA.S_mo_294743.Solution.algebra_part D hc⟩
