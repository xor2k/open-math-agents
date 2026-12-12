import OMAStatements.S_mo_346414

open MvPolynomial

namespace OMA.Mo346414

private theorem eval_comp {σ τ : Type*}
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (x : τ → ℂ) (q : MvPolynomial σ ℂ) :
    eval x (φ q) = eval (fun i => eval x (φ (X i))) q := by
  have h : (aeval x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ).comp φ =
      aeval (fun i => eval x (φ (X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    rfl
  exact DFunLike.congr_fun h q

private theorem point_of_proper {σ : Type*} [Finite σ]
    (J : Ideal (MvPolynomial σ ℂ)) (hJ : J ≠ ⊤) :
    ∃ x : σ → ℂ, J ≤ RingHom.ker (eval x) := by
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, fun q hq => RingHom.mem_ker.mpr ?_⟩
  have hm := hJM hq
  rw [hx] at hm
  exact (mem_vanishingIdeal_iff.mp hm) x (Set.mem_singleton x)

private theorem eq_locus {N K : ℕ} (p : Fin K → MvPolynomial (Fin N) ℂ) :
    {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} =
      zeroLocus ℂ (Ideal.span (Set.range p)) := by
  ext z
  change (∀ k, eval z (p k) = 0) ↔ _
  rw [mem_zeroLocus_iff]
  constructor
  · intro hz
    have h : Ideal.span (Set.range p) ≤ RingHom.ker (eval z) :=
      Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact RingHom.mem_ker.mpr (hz k))
    exact fun q hq => RingHom.mem_ker.mp (h hq)
  · intro hz k
    exact hz (p k) (Ideal.subset_span (Set.mem_range_self k))

end OMA.Mo346414

open OMA.Mo346414 in
theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  intro N K n p
  let I := Ideal.span (Set.range p)
  change (∃ Z : Fin N → MvPolynomial (Fin n) ℂ,
      {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} =
        Set.range (fun x : Fin n → ℂ => fun i => eval x (Z i))) ↔
    ∃ φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      RingHom.ker φ = I.radical ∧
        ∀ J : Ideal (MvPolynomial (Fin N) ℂ), I ≤ J → J ≠ ⊤ → Ideal.map φ J ≠ ⊤
  rw [eq_locus]
  constructor
  · rintro ⟨Z, hZ⟩
    let φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval Z
    have hX (i) : φ (X i) = Z i := aeval_X Z i
    have hcomp (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
        eval x (φ q) = eval (fun i => eval x (Z i)) q := by
      simpa only [hX] using eval_comp φ x q
    refine ⟨φ, ?_, ?_⟩
    · rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hZ]
      ext q
      rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
      constructor
      · rintro h _ ⟨x, rfl⟩
        change eval (fun i => eval x (Z i)) q = 0
        rw [← hcomp, h, map_zero]
      · intro h
        apply MvPolynomial.funext
        intro x
        rw [hcomp, map_zero]
        exact h _ ⟨x, rfl⟩
    · intro J hIJ hJ
      obtain ⟨z, hz⟩ := point_of_proper J hJ
      have hzI : z ∈ zeroLocus ℂ I :=
        mem_zeroLocus_iff.mpr (fun q hq => RingHom.mem_ker.mp (hz (hIJ hq)))
      rw [hZ] at hzI
      obtain ⟨x, rfl⟩ := hzI
      have hm : Ideal.map φ J ≤ RingHom.ker (eval x) :=
        Ideal.map_le_iff_le_comap.mpr (fun q hq =>
          RingHom.mem_ker.mpr ((hcomp x q).trans (RingHom.mem_ker.mp (hz hq))))
      exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) hm
  · rintro ⟨φ, hφ, hmap⟩
    refine ⟨fun i => φ (X i), Set.ext fun z => ⟨?_, ?_⟩⟩
    · intro hz
      have hI : I ≤ RingHom.ker (eval z) :=
        fun q hq => RingHom.mem_ker.mpr (mem_zeroLocus_iff.mp hz q hq)
      obtain ⟨x, hx⟩ := point_of_proper _ (hmap _ hI (RingHom.ker_ne_top _))
      have hJ := Ideal.map_le_iff_le_comap.mp hx
      refine ⟨x, funext fun i => ?_⟩
      have hm : X i - C (z i) ∈ RingHom.ker (eval z) := by
        simp
      have he := RingHom.mem_ker.mp (hJ hm)
      change eval x (φ (X i - C (z i))) = 0 at he
      rw [eval_comp φ x (X i - C (z i))] at he
      simpa only [map_sub, eval_X, eval_C, sub_eq_zero] using he
    · rintro ⟨x, rfl⟩
      apply mem_zeroLocus_iff.mpr
      intro q hq
      have hker : q ∈ RingHom.ker φ := hφ.symm ▸ Ideal.le_radical hq
      change eval (fun i => eval x (φ (X i))) q = 0
      rw [← eval_comp, RingHom.mem_ker.mp hker, map_zero]
