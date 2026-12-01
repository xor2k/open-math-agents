import OMAStatements.S_mo_314055

namespace OMA.Mo314055

open MvPolynomial S_mo_314055

private abbrev Coord (n : ℕ) := MvPolynomial (Fin n) ℂ

private noncomputable def substitution {n : ℕ} (F : Fin n → Coord n) : Coord n →ₐ[ℂ] Coord n :=
  aeval F

/-- The graph equations give an étale presentation of the source coordinate ring. -/
private theorem isOpenMap_substitution {n : ℕ} (F : Fin n → Coord n)
    (h : IsUnit (jacobian F).det) : IsOpenMap (PrimeSpectrum.comap (substitution F).toRingHom) := by
  classical
  -- Use a separate copy of the polynomial ring for the target coordinates.
  let B := ULift.{0} (Coord n)
  let e : B ≃+* Coord n := ULift.ringEquiv
  let f : B →+* Coord n := (substitution F).toRingHom.comp e.toRingHom
  let : Algebra B (Coord n) := f.toAlgebra
  let D := MvPolynomial (Fin n) B
  let c : Coord n →+* D := MvPolynomial.map (e.symm.toRingHom.comp (C : ℂ →+* (Coord n)))
  let a : D →ₐ[B] Coord n := aeval X
  have haC (p : Coord n) : a (C (e.symm p)) = substitution F p := by
    rw [show a (C (e.symm p)) = f (e.symm p) from aeval_C _ _]
    simp [f]
  have hcC (z : ℂ) : c (C z) = C (e.symm (C z)) := MvPolynomial.map_C _ _
  have hcX (i : Fin n) : c (X i) = X i := MvPolynomial.map_X _ _
  have haX (i : Fin n) : a (X i) = X i := aeval_X _ _
  have hsection : a.toRingHom.comp c = RingHom.id (Coord n) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change a (c (C z)) = C z
      rw [hcC, haC, substitution, aeval_C, algebraMap_eq]
    · intro i
      change a (c (X i)) = X i
      rw [hcX, haX]
  have hsection_apply (p : Coord n) : a (c p) = p :=
    DFunLike.congr_fun hsection p
  let r : Fin n → D := fun i ↦ c (F i) - C (e.symm (X i))
  let J : Ideal D := Ideal.span (Set.range r)
  have hJ : J = RingHom.ker a.toRingHom := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change a (r i) = 0
      have hFX : substitution F (X i) = F i := aeval_X _ _
      rw [show r i = c (F i) - C (e.symm (X i)) from rfl, map_sub, hsection_apply, haC, hFX,
        sub_self]
    · let q : D →+* D ⧸ J := Ideal.Quotient.mk J
      have hq (i : Fin n) : q (c (F i)) = q (C (e.symm (X i))) := by
        apply sub_eq_zero.mp
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_range_self i)
      have hc : ((q.comp c).comp (substitution F).toRingHom) =
          (q.comp C).comp e.symm.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro z
          change q (c (substitution F (C z))) = q (C (e.symm (C z)))
          rw [show substitution F (C z) = C z from aeval_C _ _, hcC]
        · intro i
          simpa [substitution] using hq i
      have hqc : (q.comp c).comp a.toRingHom = q := by
        apply MvPolynomial.ringHom_ext
        · intro b
          obtain ⟨p, rfl⟩ := e.symm.surjective b
          change q (c (a (C (e.symm p)))) = q (C (e.symm p))
          rw [haC]
          exact DFunLike.congr_fun hc p
        · intro i
          change q (c (a (X i))) = q (X i)
          rw [haX, hcX]
      intro p hp
      have hz : q (c (a p)) = q p := DFunLike.congr_fun hqc p
      change a p = 0 at hp
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change q p = 0
      rw [← hz, hp, map_zero, map_zero]
  let G : Algebra.Generators B (Coord n) (Fin n) :=
    { val := X
      σ' := c
      aeval_val_σ' := hsection_apply }
  let P : Algebra.PreSubmersivePresentation B (Coord n) (Fin n) (Fin n) :=
    { toGenerators := G
      relation := r
      span_range_relation_eq_ker := by
        rw [G.ker_eq_ker_aeval_val]
        exact hJ
      map := id
      map_inj := Function.injective_id }
  have hmatrix : P.jacobiMatrix = c.mapMatrix (jacobian F).transpose := by
    ext i j : 1
    rw [P.jacobiMatrix_apply]
    change pderiv i (c (F j) - C (e.symm (X j))) = c (pderiv i (F j))
    rw [map_sub, pderiv_C, sub_zero]
    exact pderiv_map (φ := e.symm.toRingHom.comp C)
  have hjac : P.jacobian = (jacobian F).det := by
    rw [P.jacobian_eq_jacobiMatrix_det, hmatrix, ← RingHom.map_det, Matrix.det_transpose]
    exact hsection_apply _
  let Q : Algebra.SubmersivePresentation B (Coord n) (Fin n) (Fin n) :=
    { toPreSubmersivePresentation := P
      jacobian_isUnit := hjac.symm ▸ h }
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 B (Coord n) :=
    Q.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  have : Algebra.Etale B (Coord n) := inferInstance
  have hOpen : IsOpenMap (PrimeSpectrum.comap f) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := B) (S := (Coord n))
  have he : IsOpenMap (PrimeSpectrum.comap e.symm.toRingHom) :=
    (PrimeSpectrum.isHomeomorph_comap_of_bijective e.symm.bijective).isOpenMap
  have hcomp : f.comp e.symm.toRingHom = (substitution F).toRingHom := by
    apply RingHom.ext
    intro p
    simp [f]
  rw [← hcomp, PrimeSpectrum.comap_comp]
  exact he.comp hOpen

private theorem isUnit_of_eval_ne_zero {n : ℕ} (p : Coord n)
    (hp : ∀ x : Fin n → ℂ, eval x p ≠ 0) : IsUnit p := by
  by_contra h
  have hproper : Ideal.span ({p} : Set (Coord n)) ≠ ⊤ := by
    simpa [Ideal.span_singleton_eq_top] using h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hmem : p ∈ vanishingIdeal ℂ {x} := hx ▸ hle (Ideal.subset_span (Set.mem_singleton p))
  exact hp x (by simpa [aeval_eq_eval] using (mem_vanishingIdeal_singleton_iff x p).mp hmem)

private noncomputable abbrev point {n : ℕ} (x : Fin n → ℂ) : PrimeSpectrum (Coord n) :=
  pointToPoint x

private theorem point_injective {n : ℕ} : Function.Injective (point (n := n)) := by
  intro x y h
  have heq : vanishingIdeal ℂ {x} = vanishingIdeal ℂ {y} :=
    congrArg PrimeSpectrum.asIdeal h
  funext i
  have hx : X i - C (x i) ∈ vanishingIdeal ℂ {x} :=
    (mem_vanishingIdeal_singleton_iff x _).mpr (by simp)
  have hy := (mem_vanishingIdeal_singleton_iff y _).mp (heq ▸ hx)
  exact (sub_eq_zero.mp (by simpa only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] using hy)).symm

private theorem comap_point {n : ℕ} (F : Fin n → Coord n) (x : Fin n → ℂ) :
    PrimeSpectrum.comap (substitution F).toRingHom (point x) = point (polyMap F x) := by
  apply PrimeSpectrum.ext
  ext p
  change substitution F p ∈ vanishingIdeal ℂ {x} ↔ p ∈ vanishingIdeal ℂ {polyMap F x}
  have hcomp : (aeval x : Coord n →ₐ[ℂ] ℂ).comp (substitution F) = aeval (polyMap F x) := by
    ext i
    simp [substitution, polyMap, aeval_eq_eval]
  simp only [mem_vanishingIdeal_singleton_iff]
  change ((aeval x : Coord n →ₐ[ℂ] ℂ).comp (substitution F)) p = 0 ↔ _
  rw [hcomp]

private theorem preimage_zeroLocus {n : ℕ} (S : Set (Coord n)) :
    point ⁻¹' PrimeSpectrum.zeroLocus S = {x | ∀ p ∈ S, eval x p = 0} := by
  ext x
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.mem_ofPred_eq, Set.subset_def]
  change (∀ p ∈ S, p ∈ vanishingIdeal ℂ {x}) ↔ _
  simp [aeval_eq_eval]

/-- Every open neighborhood of a prime contains a complex point specializing from it. -/
private theorem exists_point_in_open {n : ℕ} {V : Set (PrimeSpectrum (Coord n))} (hV : IsOpen V)
    {q : PrimeSpectrum (Coord n)} (hq : q ∈ V) :
    ∃ x : Fin n → ℂ, point x ∈ V ∧ q.asIdeal ≤ (point x).asIdeal := by
  classical
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isOpen_iff V).mp hV
  have hnot : ¬ S ⊆ q.asIdeal := by
    intro hs
    have hc : q ∈ Vᶜ := hS ▸ (PrimeSpectrum.mem_zeroLocus q S).mpr hs
    exact hc hq
  obtain ⟨p, hpS, hp⟩ := Set.not_subset.mp hnot
  have hnot' : p ∉ vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ q.asIdeal) := by
    rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, q.isPrime.radical]
  rw [mem_vanishingIdeal_iff] at hnot'
  push Not at hnot'
  obtain ⟨x, hx, hp'⟩ := hnot'
  have hle : q.asIdeal ≤ (point x).asIdeal := fun t ht ↦
    (mem_vanishingIdeal_singleton_iff x t).mpr (hx t ht)
  refine ⟨x, ?_, hle⟩
  by_contra h
  have hz : point x ∈ PrimeSpectrum.zeroLocus S := hS ▸ h
  exact hp' ((mem_vanishingIdeal_singleton_iff x p).mp (hz hpS))

/-- The image on complex points is the pullback of the image on spectra. -/
private theorem image_points {n : ℕ} (F : Fin n → Coord n)
    {V : Set (PrimeSpectrum (Coord n))} (hV : IsOpen V) :
    polyMap F '' (point ⁻¹' V) =
      point ⁻¹' (PrimeSpectrum.comap (substitution F).toRingHom '' V) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨point x, hx, comap_point F x⟩
  · rintro ⟨q, hq, hy⟩
    obtain ⟨x, hx, hle⟩ := exists_point_in_open hV hq
    have hxy : (point y).asIdeal ≤ (point (polyMap F x)).asIdeal := by
      rw [← hy, ← comap_point]
      exact Ideal.comap_mono hle
    have hmax : (point y).asIdeal.IsMaximal := inferInstanceAs (vanishingIdeal ℂ {y}).IsMaximal
    have heq : point y = point (polyMap F x) :=
      PrimeSpectrum.ext (hmax.eq_of_le (point (polyMap F x)).isPrime.ne_top hxy)
    exact ⟨x, hx, point_injective heq.symm⟩

end OMA.Mo314055

open OMA.S_mo_314055 OMA.Mo314055 in
theorem OMA.solution : type_of% @OMA.S_mo_314055.main := by
  intro n _ F hF U hU
  obtain ⟨S, hS⟩ := hU
  let V := (PrimeSpectrum.zeroLocus S)ᶜ
  have hV : IsOpen V := (PrimeSpectrum.isClosed_zeroLocus S).isOpen_compl
  have hUV : U = point ⁻¹' V := by
    rw [← compl_compl U, hS, ← preimage_zeroLocus]
    rfl
  have hOpen := isOpenMap_substitution F (isUnit_of_eval_ne_zero _ hF)
  obtain ⟨T, hT⟩ := (PrimeSpectrum.isOpen_iff _).mp (hOpen V hV)
  refine ⟨T, ?_⟩
  rw [hUV, image_points F hV, ← Set.preimage_compl, hT, preimage_zeroLocus]
