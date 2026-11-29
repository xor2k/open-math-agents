import OMAStatements.S_mo_95938
import Mathlib

namespace OMA.P95938

open Polynomial IsLocalRing

/-! ### Part 1: a complete discrete valuation ring is uncountable -/

section complete

variable {S : Type} [CommRing S]

/-- Partial sums of the series `∑ b i * ϖ ^ i`. -/
noncomputable def psum (ϖ : S) (b : ℕ → Bool) (n : ℕ) : S :=
  ∑ i ∈ Finset.range n, if b i then ϖ ^ i else 0

theorem psum_cauchy (ϖ : S) (b : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    psum ϖ b n - psum ϖ b m ∈ Ideal.span {ϖ ^ m} := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have : psum ϖ b (n + 1) - psum ϖ b m =
        (psum ϖ b n - psum ϖ b m) + (if b n then ϖ ^ n else 0) := by
      simp only [psum, Finset.sum_range_succ]; ring
    rw [this]
    refine Ideal.add_mem _ ih ?_
    split_ifs
    · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hmn)
    · exact Ideal.zero_mem _

theorem uncountable_of_complete [IsDomain S] [IsDiscreteValuationRing S]
    [hc : IsAdicComplete (maximalIdeal S) S] : Uncountable S := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hmax : maximalIdeal S = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hpow : ∀ n : ℕ, (maximalIdeal S ^ n • ⊤ : Submodule S S) = Ideal.span {ϖ ^ n} := by
    intro n
    rw [hmax, Ideal.span_singleton_pow]
    simp
  have hex : ∀ b : ℕ → Bool, ∃ L : S, ∀ n, psum ϖ b n - L ∈ Ideal.span {ϖ ^ n} := by
    intro b
    obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec' (psum ϖ b) (by
      intro m n hmn
      rw [hpow, SModEq.sub_mem]
      have := psum_cauchy ϖ b hmn
      rw [← neg_sub] at this
      simpa using neg_mem this)
    refine ⟨L, fun n => ?_⟩
    have := hL n
    rwa [hpow, SModEq.sub_mem] at this
  choose F hF using hex
  have hinj : Function.Injective F := by
    intro b b' hbb
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_contra hne
      have h1 := hF b (k + 1)
      have h2 := hF b' (k + 1)
      rw [hbb] at h1
      have h3 : psum ϖ b (k + 1) - psum ϖ b' (k + 1) ∈ Ideal.span {ϖ ^ (k + 1)} := by
        have := Ideal.sub_mem _ h1 h2
        simpa using this
      have h4 : psum ϖ b k = psum ϖ b' k := by
        unfold psum
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih i (Finset.mem_range.mp hi)]
      have h5 : ϖ ^ k ∈ Ideal.span {ϖ ^ (k + 1)} := by
        simp only [psum, Finset.sum_range_succ] at h3 h4
        rw [h4] at h3
        cases hb : b k <;> cases hb' : b' k
        · exact absurd (hb.trans hb'.symm) hne
        · simp only [hb, hb'] at h3
          have := neg_mem h3
          simpa using this
        · simp only [hb, hb'] at h3
          simpa using h3
        · exact absurd (hb.trans hb'.symm) hne
      rw [Ideal.mem_span_singleton, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit] at h5
      omega
  have hinj2 : Function.Injective (fun s : Set ℕ => F (fun i => by classical exact decide (i ∈ s))) := by
    intro s t hst
    have := hinj hst
    ext i
    have hi := congrFun this i
    simpa using hi
  by_contra hcount
  rw [not_uncountable_iff] at hcount
  obtain ⟨e, he⟩ := exists_injective_nat S
  exact Function.cantor_injective _ (he.comp hinj2)

end complete

/-! ### Part 2: the ring of algebraic 2-adic integers -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The 2-adic numbers algebraic over the integers. -/
noncomputable abbrev B : Subalgebra ℤ ℚ_[2] := Subalgebra.algebraicClosure ℤ ℚ_[2]

/-- The 2-adic integers algebraic over the integers. -/
noncomputable def A : Subring ℤ_[2] := B.toSubring.comap PadicInt.Coe.ringHom

theorem mem_A {x : ℤ_[2]} : x ∈ A ↔ IsAlgebraic ℤ (x : ℚ_[2]) := Iff.rfl

theorem countable_A : Countable A := by
  have hc : Countable {x : ℚ_[2] | IsAlgebraic ℤ x} := (Algebraic.countable ℤ ℚ_[2]).to_subtype
  let g : A → {x : ℚ_[2] | IsAlgebraic ℤ x} := fun x => ⟨(x : ℤ_[2]), x.2⟩
  have hg : Function.Injective g := by
    intro x y h
    have h' : ((x : ℤ_[2]) : ℚ_[2]) = ((y : ℤ_[2]) : ℚ_[2]) := 
      congrArg (fun z : {x : ℚ_[2] | IsAlgebraic ℤ x} => (z : ℚ_[2])) h
    exact Subtype.ext (Subtype.ext h')
  exact hg.countable

theorem isUnit_A {x : A} (h : IsUnit (x : ℤ_[2])) : IsUnit x := by
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have hy' : ((x : ℤ_[2]) : ℚ_[2]) * (y : ℚ_[2]) = 1 := by exact_mod_cast congrArg Subtype.val hy
  have hyA : y ∈ A := by
    rw [mem_A, eq_inv_of_mul_eq_one_right hy']
    exact (mem_A.mp x.2).inv
  exact IsUnit.of_mul_eq_one (⟨y, hyA⟩ : A) (Subtype.ext hy)

theorem isUnit_A_iff {x : A} : IsUnit x ↔ IsUnit (x : ℤ_[2]) :=
  ⟨fun h => h.map A.subtype, isUnit_A⟩

theorem two_irreducible : Irreducible (2 : A) := by
  have h2 : Irreducible (2 : ℤ_[2]) := by
    simpa using (PadicInt.irreducible_p (p := 2))
  constructor
  · rw [isUnit_A_iff]
    exact h2.not_isUnit
  · intro a b hab
    have hab' : (2 : ℤ_[2]) = (a : ℤ_[2]) * (b : ℤ_[2]) := congrArg (A.subtype) hab
    rcases h2.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (isUnit_A h)
    · exact Or.inr (isUnit_A h)

theorem factorization_A : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization A := by
  refine ⟨2, two_irreducible, fun {x} hx => ?_⟩
  have hx' : (x : ℤ_[2]) ≠ 0 := fun h => hx (Subtype.ext h)
  have hspec := PadicInt.unitCoeff_spec hx'
  set u := PadicInt.unitCoeff hx' with hu
  have huA : (u : ℤ_[2]) ∈ A := by
    rw [mem_A, hu, PadicInt.unitCoeff_coe]
    refine (mem_A.mp x.2).mul ?_
    have h2 : IsAlgebraic ℤ ((2 : ℕ) : ℚ_[2]) := isAlgebraic_natCast _
    rw [zpow_neg, zpow_natCast]
    exact (h2.pow _).inv
  have hunit : IsUnit (⟨(u : ℤ_[2]), huA⟩ : A) := isUnit_A u.isUnit
  obtain ⟨v, hv⟩ := hunit
  refine ⟨(x : ℤ_[2]).valuation, v, ?_⟩
  rw [hv]
  apply Subtype.ext
  refine Eq.trans ?_ hspec.symm
  rw [mul_comm]
  simp
  rfl

instance : IsDiscreteValuationRing A :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization factorization_A

theorem mem_max {x : A} : x ∈ maximalIdeal A ↔ (x : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
  rw [mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_A_iff]

theorem henselian_A : HenselianLocalRing A where
  is_henselian := by
    intro f hf a0 h1 h2
    obtain ⟨a, ha, haa⟩ := HenselianRing.is_henselian (R := ℤ_[2]) (I := maximalIdeal ℤ_[2])
      (f.map A.subtype) (hf.map _) (a0 : ℤ_[2])
      (by
        have e : eval₂ A.subtype (a0 : ℤ_[2]) f = ((eval a0 f : A) : ℤ_[2]) :=
          eval₂_at_apply A.subtype a0
        rw [eval_map, e]; exact mem_max.mp h1)
      (by
        have e : eval₂ A.subtype (a0 : ℤ_[2]) (derivative f)
            = ((eval a0 (derivative f) : A) : ℤ_[2]) := eval₂_at_apply A.subtype a0
        rw [derivative_map, eval_map, e]; exact (h2.map A.subtype).map _)
    have ha0 : eval₂ A.subtype a f = 0 := by rw [← eval_map]; exact ha
    have haA : a ∈ A := by
      rw [mem_A]
      let φ : A →+* B := (PadicInt.Coe.ringHom.comp A.subtype).codRestrict B (fun x => x.2)
      have hint : IsIntegral B (a : ℚ_[2]) := by
        refine ⟨f.map φ, hf.map _, ?_⟩
        rw [eval₂_map]
        have hcomp : (algebraMap B ℚ_[2]).comp φ = PadicInt.Coe.ringHom.comp A.subtype := rfl
        rw [hcomp]
        have := hom_eval₂ f A.subtype PadicInt.Coe.ringHom a
        rw [ha0, map_zero] at this
        exact this.symm
      exact IsIntegral.trans_isAlgebraic (R := ℤ) hint
    refine ⟨⟨a, haA⟩, ?_, mem_max.mpr (by simpa using haa)⟩
    have h3 := hom_eval₂ f (RingHom.id A) A.subtype ⟨a, haA⟩
    rw [RingHom.comp_id, eval₂_id] at h3
    have h4 : A.subtype (eval ⟨a, haA⟩ f) = 0 := by rw [h3]; exact ha0
    exact Subtype.ext h4

end OMA.P95938

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95938.main) := by
  intro H
  have hK : Countable (FractionRing OMA.P95938.A) := by
    have := OMA.P95938.countable_A
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_fractionRing]
    exact Cardinal.mk_le_aleph0
  obtain ⟨L, ⟨S, i1, i2, i3, i4, i5, i6⟩, -⟩ := H (FractionRing OMA.P95938.A)
    ⟨OMA.P95938.A, inferInstance, inferInstance, inferInstance, OMA.P95938.henselian_A,
      inferInstance, inferInstance⟩
  have hunc : Uncountable S := OMA.P95938.uncountable_of_complete
  have hinj : Function.Injective (fun s : S => ((algebraMap S L s : L) : FractionRing OMA.P95938.A)) :=
    Subtype.val_injective.comp (IsFractionRing.injective S L)
  have := hinj.countable
  exact not_countable this
