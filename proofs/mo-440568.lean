import OMAStatements.S_mo_440568
import Mathlib

open MvPolynomial

namespace OMA_Helpers
open OMA.S_mo_440568

variable (S : Type) [CommRing S] (r : ℕ)

lemma prod_single {R : Type} [CommRing R] (f : Fin r → ℤ) (c : Fin r → R) :
    (∏ i, (AddMonoidAlgebra.single (Pi.single i (f i)) (c i) : AddMonoidAlgebra R (Fin r → ℤ)))
      = AddMonoidAlgebra.single f (∏ i, c i) := by
  have h : ∀ s : Finset (Fin r),
      (∏ i ∈ s, (AddMonoidAlgebra.single (Pi.single i (f i)) (c i) : AddMonoidAlgebra R (Fin r → ℤ)))
      = AddMonoidAlgebra.single (∑ i ∈ s, Pi.single i (f i)) (∏ i ∈ s, c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih,
        AddMonoidAlgebra.single_mul_single]
  rw [h, Finset.univ_sum_single]

lemma rees_u (N : Fin r → ℕ) : rees S r (∏ i, X (Sum.inl i) ^ N i) =
    AddMonoidAlgebra.single (fun i => (N i : ℤ)) 1 := by
  have := prod_single r (fun i => (N i : ℤ)) (fun _ => (1 : MvPolynomial (Fin r) S))
  rw [Finset.prod_const_one] at this
  rw [← this, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, rees, aeval_X, Sum.elim_inl, AddMonoidAlgebra.single_pow, one_pow, ← Pi.single_smul]
  simp

lemma rees_v (N : Fin r → ℕ) : rees S r (∏ i, X (Sum.inr i) ^ N i) =
    AddMonoidAlgebra.single (fun i => -(N i : ℤ)) (∏ i, X i ^ N i) := by
  rw [← prod_single r (fun i => -(N i : ℤ)) (fun i => (X i ^ N i : MvPolynomial (Fin r) S)), map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, rees, aeval_X, Sum.elim_inr, AddMonoidAlgebra.single_pow, ← Pi.single_smul]
  simp

lemma rees_mon (e : Fin r ⊕ Fin r →₀ ℕ) (s : S) : rees S r (monomial e s) =
    AddMonoidAlgebra.single (fun i => (e (Sum.inl i) : ℤ) - e (Sum.inr i))
      (C s * ∏ i, X i ^ e (Sum.inr i)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type, map_mul, map_mul,
    rees_u S r (fun i => e (Sum.inl i)), rees_v S r (fun i => e (Sum.inr i)),
    AddMonoidAlgebra.single_mul_single, ← algebraMap_eq, AlgHom.commutes,
    IsScalarTower.algebraMap_apply S (MvPolynomial (Fin r) S) (Laurent S r),
    AddMonoidAlgebra.coe_algebraMap]
  simp only [Function.comp, Algebra.algebraMap_self, RingHom.id_apply,
    AddMonoidAlgebra.single_mul_single, zero_add, one_mul]
  rfl

lemma rees_uv (i : Fin r) : rees S r (X (Sum.inl i) * X (Sum.inr i)) =
      algebraMap (MvPolynomial (Fin r) S) (Laurent S r) (X i) := by
  rw [map_mul, rees, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr,
    AddMonoidAlgebra.single_mul_single, ← Pi.single_add, AddMonoidAlgebra.coe_algebraMap]
  simp

lemma rees_lift (g : MvPolynomial (Fin r) S) :
    rees S r (aeval (fun i => X (Sum.inl i) * X (Sum.inr i)) g) =
      algebraMap (MvPolynomial (Fin r) S) (Laurent S r) g := by
  have : (rees S r).comp (aeval (fun i => X (Sum.inl i) * X (Sum.inr i))) =
      IsScalarTower.toAlgHom S (MvPolynomial (Fin r) S) (Laurent S r) := by
    ext1 i
    simpa using rees_uv S r i
  exact DFunLike.congr_fun this g

lemma key (p : MvPolynomial (Fin r ⊕ Fin r) S) (e : Fin r ⊕ Fin r →₀ ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => e (Sum.inr i))
      ((rees S r p).coeff (fun i => (e (Sum.inl i) : ℤ) - e (Sum.inr i))) = MvPolynomial.coeff e p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d s =>
    have hm : (C s * ∏ i, X i ^ d (Sum.inr i) : MvPolynomial (Fin r) S) =
        monomial (Finsupp.equivFunOnFinite.symm fun i => d (Sum.inr i)) s := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; rfl
    rw [rees_mon, hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial]
    by_cases h : d = e
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h1
      · rw [coeff_monomial, if_neg]
        intro h2
        apply h
        ext i
        have h3 : ∀ i, d (Sum.inr i) = e (Sum.inr i) := fun i => by
          simpa using DFunLike.congr_fun h2 i
        rcases i with i | i
        · have h4 : (d (Sum.inl i) : ℤ) - d (Sum.inr i) = e (Sum.inl i) - e (Sum.inr i) :=
            congrFun h1 i
          have := h3 i
          omega
        · exact h3 i
      · simp

lemma inj : Function.Injective (rees S r) := by
  intro p q h
  ext e
  rw [← key, ← key, h]

lemma range_iff (x : Laurent S r) : x ∈ (rees S r).range ↔
      ∀ m : Fin r → ℤ, x.coeff m ∈ Ideal.span {∏ i, (X i : MvPolynomial (Fin r) S) ^ (-(m i)).toNat} := by
  classical
  constructor
  · rintro ⟨p, rfl⟩ m
    change (rees S r p).coeff m ∈ _
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Ideal.add_mem _ hp hq
    | monomial d s =>
      rw [rees_mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [Ideal.mem_span_singleton]
        refine Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ ?_) _
        change (-((d (Sum.inl i) : ℤ) - d (Sum.inr i))).toNat ≤ d (Sum.inr i)
        omega
      · exact Ideal.zero_mem _
  · intro h
    have hs : x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
      ext1
      conv_lhs => rw [← Finsupp.sum_single x.coeff]
      simp [Finsupp.sum]
    rw [hs]
    refine Subalgebra.sum_mem _ fun m _ => ?_
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (h m)
    refine ⟨(∏ i, X (Sum.inl i) ^ (m i).toNat) * (∏ i, X (Sum.inr i) ^ (-(m i)).toNat) *
      aeval (fun i => X (Sum.inl i) * X (Sum.inr i)) c, ?_⟩
    change rees S r _ = _
    rw [map_mul, map_mul, rees_u S r (fun i => (m i).toNat), rees_v S r (fun i => (-(m i)).toNat),
      rees_lift, AddMonoidAlgebra.coe_algebraMap, hc]
    simp only [Function.comp, Algebra.algebraMap_self, RingHom.id_apply,
      AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
    congr 1
    funext i
    simp only [Pi.add_apply]
    omega

lemma special_rename (p : MvPolynomial (Fin r) S) : special S r (rename Sum.inr p) = p := by
  rw [special, aeval_rename, Sum.elim_comp_inr, aeval_X_left_apply]

lemma ker_eq : RingHom.ker (special S r) =
      Ideal.span (Set.range fun i => (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) S)) := by
  apply le_antisymm
  · intro p hp
    set I := Ideal.span (Set.range fun i => (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r) S)) with hI
    have : ((Ideal.Quotient.mkₐ S I).comp (rename Sum.inr)).comp (special S r) =
        Ideal.Quotient.mkₐ S I := by
      ext1 i
      rcases i with i | i
      · have : Ideal.Quotient.mk I (X (Sum.inl i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
        simp [special, this]
      · simp [special]
    have h2 := DFunLike.congr_fun this p
    rw [RingHom.mem_ker] at hp
    simp only [AlgHom.comp_apply] at h2
    rw [hp, map_zero, map_zero] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2.symm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [special, RingHom.mem_ker]

lemma div (g : MvPolynomial (Fin r) S) (N : Fin r → ℕ) :
      ∃! q : MvPolynomial (Fin r ⊕ Fin r) S,
        rees S r ((∏ i, X (Sum.inl i) ^ N i) * q) =
          algebraMap (MvPolynomial (Fin r) S) (Laurent S r) (g * ∏ i, X i ^ N i) ∧
        special S r q = C (constantCoeff g) * ∏ i, X i ^ N i := by
  have ex : rees S r ((∏ i, X (Sum.inl i) ^ N i) *
      (aeval (fun i => X (Sum.inl i) * X (Sum.inr i)) g * ∏ i, X (Sum.inr i) ^ N i)) =
          algebraMap (MvPolynomial (Fin r) S) (Laurent S r) (g * ∏ i, X i ^ N i) := by
    rw [← rees_lift, map_mul (aeval _), map_prod (aeval _)]
    simp only [map_pow (aeval _), aeval_X, mul_pow, Finset.prod_mul_distrib]
    congr 1
    ring
  refine ⟨_, ⟨ex, ?_⟩, ?_⟩
  · rw [map_mul, map_prod]
    congr 1
    · have : (special S r).comp (aeval (fun i => X (Sum.inl i) * X (Sum.inr i))) =
          (Algebra.ofId S (MvPolynomial (Fin r) S)).comp (aeval (fun _ => (0 : S))) := by
        ext1 i
        simp [special]
      have h := DFunLike.congr_fun this g
      simp only [AlgHom.comp_apply] at h
      rw [h, aeval_zero']
      rfl
    · simp [special]
  · rintro q ⟨hq, -⟩
    have h := hq.trans ex.symm
    rw [map_mul, map_mul (rees S r) (∏ i, X (Sum.inl i) ^ N i), rees_u] at h
    apply inj S r
    have h2 := congrArg (fun z => AddMonoidAlgebra.single (fun i => -(N i : ℤ)) 1 * z) h
    have h3 : (AddMonoidAlgebra.single (fun i => -(N i : ℤ)) 1 *
        AddMonoidAlgebra.single (fun i => (N i : ℤ)) 1 : Laurent S r) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
      congr 1
      funext i
      simp
    simpa only [← mul_assoc, h3, one_mul] using h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_440568.main := by
  intro S _ r
  exact ⟨OMA_Helpers.inj S r, OMA_Helpers.range_iff S r, OMA_Helpers.rees_uv S r,
    fun p => ⟨_, OMA_Helpers.special_rename S r p⟩, OMA_Helpers.ker_eq S r, OMA_Helpers.div S r⟩
