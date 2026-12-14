import OMAStatements.S_mo_375948
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.AdjoinRoot

open Polynomial OMA.S_mo_375948
namespace Spectral

variable {R S : Type} [CommRing R] [CommRing S] {n a b : ℕ}

lemma mon (s : Fin n → R) : (evalSpecPoly s).Monic :=
  monic_X_pow_add (degree_sum_fin_lt s)

lemma deg [Nontrivial R] (s : Fin n → R) : (evalSpecPoly s).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  exact (degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt s)).trans
    (degree_X_pow n)

lemma low (s : Fin n → R) (i : Fin n) : (evalSpecPoly s).coeff i.val = s i := by
  simp only [evalSpecPoly, coeff_add, coeff_X_pow, if_neg i.isLt.ne, zero_add,
    finsetSum_coeff, coeff_C_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show i.val ≠ j.val from fun e => hj (Fin.ext e.symm)]
  · simp

lemma expandMonic {p : R[X]} (hp : p.Monic) (h : p.natDegree = n) :
    evalSpecPoly (fun i : Fin n => p.coeff i.val) = p := by
  subst n
  simpa [evalSpecPoly, ← Fin.sum_univ_eq_sum_range] using hp.as_sum.symm

lemma mapUniv (φ : MvPolynomial (Fin n) R →+* S) :
    (univSpecPoly R n).map φ = evalSpecPoly (fun i => φ (MvPolynomial.X i)) := by
  simp [univSpecPoly, evalSpecPoly, Polynomial.map_sum]

lemma eqHom (R : Type) [CommRing R] :
    factorRingHomEq R (a := a) (b := b) rfl = factorRingHom R a b := by
  apply MvPolynomial.ringHom_ext <;> intro i <;> simp [factorRingHomEq]

lemma prodMap (R : Type) [CommRing R] (a b : ℕ) :
    (univSpecPoly R (a+b)).map (factorRingHom R a b) =
      leftFactorPoly R a b * rightFactorPoly R a b := by
  nontriviality R
  rw [mapUniv]
  simp only [factorRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
  let u : Fin a → MvPolynomial (Fin a ⊕ Fin b) R := fun i => MvPolynomial.X (.inl i)
  let v : Fin b → MvPolynomial (Fin a ⊕ Fin b) R := fun i => MvPolynomial.X (.inr i)
  exact expandMonic ((mon u).mul (mon v))
    (((mon u).natDegree_mul (mon v)).trans (congrArg₂ Nat.add (deg u) (deg v)))

lemma integral (R : Type) [CommRing R] (a b : ℕ) :
    (factorRingHom R a b).IsIntegral := by
  let A := MvPolynomial (Fin (a+b)) R
  let B := MvPolynomial (Fin a ⊕ Fin b) R
  let : Algebra A B := (factorRingHom R a b).toAlgebra
  have hm : (univSpecPoly R (a+b)).Monic := mon MvPolynomial.X
  have hi (i : Fin a ⊕ Fin b) : IsIntegral A (MvPolynomial.X (R := R) i) := by
    cases i with
    | inl i =>
      let u : Fin a → B := fun j => MvPolynomial.X (.inl j)
      change IsIntegral A (u i)
      rw [← low u i]
      apply isIntegral_coeff_of_dvd _ _ hm (mon u)
      rw [show algebraMap A B = factorRingHom R a b from rfl, prodMap]
      exact dvd_mul_right _ _
    | inr i =>
      let v : Fin b → B := fun j => MvPolynomial.X (.inr j)
      change IsIntegral A (v i)
      rw [← low v i]
      apply isIntegral_coeff_of_dvd _ _ hm (mon v)
      rw [show algebraMap A B = factorRingHom R a b from rfl, prodMap]
      exact dvd_mul_left _ _
  intro p
  change IsIntegral A p
  induction p using MvPolynomial.induction_on with
  | C r =>
    have e : algebraMap A B (MvPolynomial.C r) = MvPolynomial.C r := by
      change factorRingHom R a b _ = _
      simp [factorRingHom]
    rw [← e]
    exact isIntegral_algebraMap
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp => exact hp.mul (hi i)

lemma witness {K : Type} [Field K] (φ : MvPolynomial (Fin n) R →+* K)
    (f g : K[X]) (hf : f.Monic) (hg : g.Monic) (ha : 1 ≤ f.natDegree)
    (hb : 1 ≤ g.natDegree) (he : (univSpecPoly R n).map φ = f * g) :
    PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ reducibleLocus R n := by
  have hn : f.natDegree + g.natDegree = n := by
    rw [← hf.natDegree_mul hg, ← he, mapUniv, deg]
  subst n
  let a := f.natDegree
  let b := g.natDegree
  let ψ := MvPolynomial.eval₂Hom (φ.comp MvPolynomial.C)
    (Sum.elim (fun i : Fin a => f.coeff i.val) (fun i : Fin b => g.coeff i.val))
  have hl : (leftFactorPoly R a b).map ψ = f := by
    simpa [leftFactorPoly, ψ, Polynomial.map_sum, evalSpecPoly] using
      (expandMonic hf (n := a) rfl)
  have hr : (rightFactorPoly R a b).map ψ = g := by
    simpa [rightFactorPoly, ψ, Polynomial.map_sum, evalSpecPoly] using
      (expandMonic hg (n := b) rfl)
  have hφ : ψ.comp (factorRingHom R a b) = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [factorRingHom, ψ]
    · intro i
      rw [mapUniv] at he
      simp only [RingHom.comp_apply, factorRingHom, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_X, ← coeff_map, Polynomial.map_mul, hl, hr]
      exact (congrArg (fun p : K[X] => p.coeff i.val) he.symm).trans
        (low (fun j => φ (MvPolynomial.X j)) i)
  apply Set.mem_iUnion.mpr
  refine ⟨⟨a, ha, Nat.lt_add_of_pos_right hb⟩, ?_⟩
  suffices ∀ (c : ℕ) (h : a + c = a + b),
      PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ Set.range
        (PrimeSpectrum.comap (factorRingHomEq R h)) from this _ (Nat.add_sub_of_le (by omega))
  intro c h
  have hc := Nat.add_left_cancel h
  subst c
  rw [eqHom]
  refine ⟨PrimeSpectrum.comap ψ ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  exact congrArg (fun θ => PrimeSpectrum.comap θ ⟨⊥, Ideal.isPrime_bot⟩) hφ

lemma eisen (k : Type) [Field k] (hn : 2 ≤ n) :
    Irreducible (X ^ n - C (X : k[X])) := by
  have hn' : n ≠ 0 := by omega
  have hm := monic_X_pow_sub_C (X : k[X]) hn'
  have hd := (degree_eq_natDegree hm.ne_zero).trans (congrArg Nat.cast natDegree_X_pow_sub_C)
  have hp := (Ideal.span_singleton_prime (X_ne_zero (R := k))).mpr prime_X
  refine irreducible_of_eisenstein_criterion hp ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact hp.one_notMem
  · intro j hj
    rw [hd, Nat.cast_lt] at hj
    rw [coeff_sub, coeff_X_pow, if_neg hj.ne, zero_sub, Ideal.neg_mem_iff,
      Ideal.mem_span_singleton, coeff_C]
    split <;> simp
  · rw [hd]
    exact_mod_cast (show 0 < n by omega)
  · rw [coeff_sub, coeff_X_pow, if_neg (Ne.symm hn'), zero_sub, coeff_C_zero,
      Ideal.span_singleton_pow, Ideal.neg_mem_iff, Ideal.mem_span_singleton]
    intro h
    simpa using X_pow_dvd_iff.mp h 1 (by decide)

lemma cyclic {k : Type} [Field k] (hn : (n : k) ≠ 0) (s : k[X])
    (hs : ∀ z, s.eval z = 0 → (derivative s).eval z ≠ 0) (z x : k) :
    isSmoothAt (fun i : Fin n => if i.val = 0 then s else 0) z x := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  let : NeZero n := ⟨hn'⟩
  unfold isSmoothAt evalSpecPoly
  simp only [← Fin.val_zero (n := n), Fin.val_inj, apply_ite, eval_zero, map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Fin.val_zero, pow_zero, mul_one, eval_add, eval_pow, eval_X, eval_C,
    map_add, derivative_X_pow, derivative_C, add_zero, eval_mul]
  intro h
  by_cases hx : x = 0
  · right
    exact hs z (by simpa [hx, zero_pow hn'] using h)
  · left
    exact mul_ne_zero hn (pow_ne_zero _ hx)

end Spectral

open Spectral

theorem OMA.solution : type_of% @OMA.S_mo_375948.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a b
    exact ⟨integral R a b, PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (integral R a b)⟩
  · intro R _ n
    have hc (a b : ℕ) (h : a + b = n) :
        IsClosed (Set.range (PrimeSpectrum.comap (factorRingHomEq R h))) := by
      subst n
      rw [eqHom]
      exact (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (integral R a b)).isClosed_range
    have ho : IsOpen (reducibleLocus R n)ᶜ := by
      let : Finite {a : ℕ // 1 ≤ a ∧ a < n} :=
        Finite.of_injective (fun a => (⟨a.val, a.property.2⟩ : Fin n))
          (fun _ _ h => Subtype.ext (congrArg Fin.val h))
      exact (isClosed_iUnion_of_finite fun a => hc _ _ (Nat.add_sub_of_le
        (Nat.le_of_lt a.property.2))).isOpen_compl
    exact ⟨ho, fun B _ ψ => ho.preimage (PrimeSpectrum.continuous_comap ψ)⟩
  · intro R K _ _ n φ f g
    exact witness φ f g
  · intro R _ n x hx
    obtain ⟨⟨a, ha, han⟩, y, hy⟩ := Set.mem_iUnion.mp hx
    refine ⟨a, n-a, Nat.add_sub_of_le han.le, y, ha, by omega, hy, ?_⟩
    suffices ∀ (b : ℕ) (h : a+b = n), (univSpecPoly R n).map (factorRingHomEq R h) =
        leftFactorPoly R a b * rightFactorPoly R a b from this _ _
    intro b h
    subst n
    rw [eqHom, prodMap]
  · intro R _ n
    have hm : (univSpecPoly R n).Monic := mon MvPolynomial.X
    let : Module.Finite (MvPolynomial (Fin n) R) (SpecCurveRing R n) := hm.finite_quotient
    have hi : (specCoverHom R n).IsIntegral :=
      fun x => Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin n) R) x
    have hc := PrimeSpectrum.isClosedMap_comap_of_isIntegral (R := MvPolynomial (Fin n) R)
      (S := SpecCurveRing R n) (specCoverHom R n) hi
    exact ⟨hi, hc, fun I => (hc _ (PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl,
      (hc _ (PrimeSpectrum.isClosed_zeroLocus _)).isOpen_compl⟩
  · exact fun _ _ _ _ _ _ h e => Or.inl (h e)
  · intro k _ n hn s hs z x
    exact cyclic hn s hs z x
  · intro k _ _ n hn
    have h (p : k[X]) (hd : p.natDegree = n) : ¬ Irreducible p := by
      intro hi
      have := (IsAlgClosed.splits p).natDegree_eq_one_of_irreducible hi
      omega
    exact ⟨fun s => h _ (deg s), eisen k hn, fun z => h _ natDegree_X_pow_sub_C⟩
