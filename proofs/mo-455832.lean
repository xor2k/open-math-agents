import OMAStatements.S_mo_455832

open Polynomial

/-- The product with specified ordered roots and leading coefficient, extending the monic
root-to-coefficient map in Asvin's comment on MathOverflow 455832. -/
private noncomputable def rootProduct {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin (n + 1) → R) : Polynomial R :=
  C (a 0) * ∏ i : Fin n, (X - C (a i.succ))

private lemma map_rootProduct {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (a : Fin (n + 1) → R) :
    (rootProduct a).map f = rootProduct (f ∘ a) := by
  simp [rootProduct, Polynomial.map_prod, Function.comp_apply]

private lemma rootProduct_mem {K : Type*} [Field K] {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) {a : Fin (n + 1) → K}
    (hc : a 0 ≠ 0) (ha : Function.Injective fun i : Fin n => a i.succ) :
    rootProduct a ∈ OMA.S_mo_455832.E K n G := by
  have hdeg : (rootProduct a).natDegree = n := by
    rw [rootProduct, natDegree_C_mul hc, natDegree_prod_of_monic]
    · simp
    · exact fun i _ => monic_X_sub_C (a i.succ)
  have hsep : (rootProduct a).Separable := by
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
      (separable_prod_X_sub_C_iff.mpr ha)
  have hsplit : (rootProduct a).Splits :=
    (Splits.C _).mul (Splits.prod fun i _ => Splits.X_sub_C (a i.succ))
  have hcard : Fintype.card ((rootProduct a).rootSet (rootProduct a).SplittingField) = n :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits (rootProduct a))).trans hdeg
  refine ⟨hdeg, hsep, Fintype.equivOfCardEq ((Fintype.card_fin n).trans hcard.symm), ?_⟩
  intro σ
  refine ⟨1, G.one_mem, ?_⟩
  have hσ : σ = 1 := (Gal.uniqueGalOfSplits (rootProduct a) hsplit).uniq σ
  subst σ
  intro i
  rfl

private lemma exists_rootProduct {L : Type*} [Field L] {p : Polynomial L} (hp : p.Splits) :
    ∃ a : Fin (p.natDegree + 1) → L, rootProduct a = p := by
  classical
  let l := p.roots.toList
  have hlen : l.length = p.natDegree :=
    (Multiset.length_toList _).trans hp.natDegree_eq_card_roots.symm
  rw [← hlen]
  refine ⟨Fin.cons p.leadingCoeff (fun i : Fin l.length => l[i.val]), ?_⟩
  simp only [rootProduct, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.prod_univ_fun_getElem l (fun x : L => X - C x)]
  dsimp only [l]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  exact hp.eq_prod_roots.symm

private noncomputable def coefficientPullback {K : Type*} [Field K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.aeval (fun i : Fin (n + 1) => (rootProduct MvPolynomial.X).coeff i)

private lemma aeval_coefficientPullback {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (a : Fin (n + 1) → L) (F : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial.aeval a (coefficientPullback n F) =
      MvPolynomial.aeval (fun i : Fin (n + 1) => (rootProduct a).coeff i) F := by
  let e : MvPolynomial (Fin (n + 1)) K →ₐ[K] L := MvPolynomial.aeval a
  let q := rootProduct (MvPolynomial.X (R := K) (σ := Fin (n + 1)))
  have hmap : q.map e.toRingHom = rootProduct a := by
    dsimp only [q]
    rw [map_rootProduct]
    simp [e, Function.comp_def]
  have hcoeff (i : Fin (n + 1)) : e (q.coeff i) = (rootProduct a).coeff i := by
    change e.toRingHom (q.coeff i) = _
    rw [← coeff_map, hmap]
  change (e.comp (coefficientPullback n)) F = _
  rw [coefficientPullback, MvPolynomial.comp_aeval]
  exact congrArg (fun c : Fin (n + 1) → L => MvPolynomial.aeval c F) (funext hcoeff)

/-- Over an infinite field, a polynomial vanishing on the locus where a nonzero polynomial
is nonvanishing is zero. -/
private lemma eq_zero_of_eval_ne_zero {K : Type*} [Field K] [Infinite K] {ι : Type*}
    (P D : MvPolynomial ι K) (hD : D ≠ 0)
    (h : ∀ a : ι → K, MvPolynomial.eval a D ≠ 0 → MvPolynomial.eval a P = 0) : P = 0 := by
  have hprod : D * P = 0 := by
    apply MvPolynomial.funext
    intro a
    by_cases ha : MvPolynomial.eval a D = 0
    · simp [ha]
    · simp [h a ha]
  exact (mul_eq_zero.mp hprod).resolve_left hD

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  let D : MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.X 0 * ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (MvPolynomial.X ij.1.succ - MvPolynomial.X ij.2.succ)
  have hD : D ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero 0) (Finset.prod_ne_zero_iff.mpr ?_)
    intro ij hij
    apply sub_ne_zero.mpr
    intro heq
    exact (Finset.mem_offDiag.mp hij).2.2 (Fin.succ_injective n (MvPolynomial.X_injective heq))
  have hPullback : coefficientPullback n F = 0 := by
    apply eq_zero_of_eval_ne_zero (coefficientPullback n F) D hD
    intro a ha
    have hprod : a 0 * ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (a ij.1.succ - a ij.2.succ) ≠ 0 := by
      simpa [D] using ha
    obtain ⟨hc, hdistinct⟩ := mul_ne_zero_iff.mp hprod
    have hroots : Function.Injective fun i : Fin n => a i.succ := by
      intro i j hij
      by_contra hne
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n)).offDiag := by simp [hne]
      exact (Finset.prod_ne_zero_iff.mp hdistinct (i, j) hmem) (sub_eq_zero.mpr hij)
    rw [← MvPolynomial.aeval_eq_eval, aeval_coefficientPullback, MvPolynomial.aeval_eq_eval]
    exact hF _ (rootProduct_mem G hc hroots)
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  let : Infinite L := Infinite.of_injective f f.injective
  apply (MvPolynomial.map_injective (σ := Fin (n + 1)) f f.injective)
  rw [map_zero]
  apply eq_zero_of_eval_ne_zero (MvPolynomial.map f F) (MvPolynomial.X (Fin.last n))
    (MvPolynomial.X_ne_zero _)
  intro x hx
  have hxlast : x (Fin.last n) ≠ 0 := by simpa using hx
  classical
  let p := Polynomial.ofFn (n + 1) x
  have hcoeff : (fun i : Fin (n + 1) => p.coeff i) = x := by
    funext i
    exact ofFn_coeff_eq_val_of_lt x i.isLt
  have hp : p.natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos n) x)) ?_
    change p.coeff (Fin.last n : Fin (n + 1)) ≠ 0
    rwa [congrFun hcoeff (Fin.last n)]
  have hfactor : ∃ a : Fin (n + 1) → L, rootProduct a = p := by
    rw [← hp]
    exact exists_rootProduct (IsAlgClosed.splits p)
  obtain ⟨a, ha⟩ := hfactor
  have hvanish : MvPolynomial.aeval a (coefficientPullback n F) = 0 := by
    rw [hPullback, map_zero]
  rw [aeval_coefficientPullback, ha, hcoeff] at hvanish
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using hvanish
