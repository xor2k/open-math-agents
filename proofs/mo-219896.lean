import OMAStatements.S_mo_219896

open CategoryTheory groupHomology
open scoped TensorProduct

namespace OMA.S_mo_219896

/-- adapted from `jv` in Erdos1160.erdos_1160.variants.sum.R1.H2.R1.H2.R1.H3.R2.H1.R1.H2.lean -/
private theorem abelianization_surjective (H : Type) [Group H] :
    Function.Surjective (Abelianization.of : H →* Abelianization H) :=
  fun a => QuotientGroup.induction_on a fun x => ⟨x, rfl⟩

private theorem finite_h1 {k H : Type} [CommRing k] [Group H] [Finite H]
    (A : Rep k H) [Finite A] :
    Finite (H1 A) := by
  let : Finite (H →₀ A) := Finite.of_equiv (H → A) Finsupp.equivFunOnFinite.symm
  exact Finite.of_surjective (H1π A) ((ModuleCat.epi_iff_surjective _).1 inferInstance)

private theorem card_le_of_exact {k : Type} [CommRing k] {S : ShortComplex (ModuleCat k)} (h : S.Exact)
    [Finite S.X₁] [Finite S.X₃] :
    Nat.card S.X₂ ≤ Nat.card S.X₁ * Nat.card S.X₃ := by
  have hcard : Nat.card S.X₂ = Nat.card ((S.g.hom).ker) * Nat.card ((S.g.hom).range) := by
    rw [Submodule.card_eq_card_quotient_mul_card (S.g.hom).ker,
      Nat.card_congr (S.g.hom.quotKerEquivRange).toEquiv]
  rw [hcard, ← h.moduleCat_range_eq_ker]
  exact Nat.mul_le_mul (Nat.card_le_card_of_surjective _ S.f.hom.surjective_rangeRestrict)
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

private theorem homology_exact_bound {k H : Type} [CommRing k] [Group H] [Finite H]
    (A : Rep k H) [Finite A] (W : Submodule k A) (hW : ∀ g, W ≤ W.comap (A.ρ g)) :
    Nat.card (H1 A) ≤ Nat.card (H1 (A.subrepresentation W hW)) *
      Nat.card (H1 (A.quotient W hW)) := by
  let X : ShortComplex (Rep k H) := ShortComplex.mk (A.subtype W hW) (A.mkQ W hW) (by
    apply Rep.hom_ext
    ext y
    change W.mkQ (y : A) = 0
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact y.2)
  have hX : X.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [← ShortComplex.exact_map_iff_of_faithful X (forget₂ (Rep k H) (ModuleCat k)),
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change LinearMap.range W.subtype = LinearMap.ker W.mkQ
      rw [Submodule.range_subtype, Submodule.ker_mkQ]
    · exact (Rep.mono_iff_injective X.f).2 Subtype.val_injective
    · exact (Rep.epi_iff_surjective X.g).2 W.mkQ_surjective
  let : Finite (H1 (A.subrepresentation W hW)) := finite_h1 _
  let : Finite (A.quotient W hW) := Finite.of_surjective W.mkQ W.mkQ_surjective
  let : Finite (H1 (A.quotient W hW)) := finite_h1 _
  exact @card_le_of_exact k _ (mapShortComplex₂ X 1) (mapShortComplex₂_exact hX 1) ‹_› ‹_›

private theorem homology_cyclic_bound {H : Type} [Group H] [Finite H]
    (A : Rep ℤ H) [A.IsTrivial] (x : A) (hx : ∀ y : A, ∃ m : ℤ, m • x = y) :
    Nat.card (H1 A) ≤ Nat.card H := by
  let f : Additive (Abelianization H) →ₗ[ℤ] (Additive (Abelianization H) ⊗[ℤ] A) :=
    (TensorProduct.mk ℤ _ _).flip x
  have hf : Function.Surjective f := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero f⟩
    | tmul a y =>
      obtain ⟨m, rfl⟩ := hx y
      exact ⟨m • a, TensorProduct.smul_tmul m a x⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a, rfl⟩ := h₁
      obtain ⟨b, rfl⟩ := h₂
      exact ⟨a + b, map_add f a b⟩
  let q : H → H1 A := fun g => (H1AddEquivOfIsTrivial A).symm (f (Additive.ofMul (Abelianization.of g)))
  exact Nat.card_le_card_of_surjective q <|
    (H1AddEquivOfIsTrivial A).symm.surjective.comp <|
      hf.comp (Additive.ofMul.surjective.comp (abelianization_surjective H))

private theorem exists_fixed_prime_order {k H : Type} [CommRing k] [Group H] {p : ℕ}
    [Fact p.Prime] (hH : IsPGroup p H) (A : Rep k H) [Finite A]
    (hA : p ∣ Nat.card A) : ∃ x : A, (∀ g : H, A.ρ g x = x) ∧ addOrderOf x = p := by
  let : MulAction H A :=
    { smul := fun g x => A.ρ g x
      one_smul := fun x => by
        change A.ρ 1 x = x
        simp
      mul_smul := fun g h x => by
        change A.ρ (g * h) x = A.ρ g (A.ρ h x)
        rw [map_mul, Module.End.mul_apply] }
  have hfixed : Nat.card A ≡ Nat.card (A.ρ.invariants) [MOD p] :=
    hH.card_modEq_card_fixedPoints A
  have hdvd : p ∣ Nat.card (A.ρ.invariants) :=
    Nat.modEq_zero_iff_dvd.mp (hfixed.symm.trans hA.modEq_zero_nat)
  let := Fintype.ofFinite (A.ρ.invariants)
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  exact ⟨x.1, x.2, (addOrderOf_injective (A.ρ.invariants).subtype.toAddMonoidHom
      Subtype.val_injective x).trans hx⟩

/-- A nonzero coefficient module has a trivial subrepresentation of order `p`. -/
private theorem homology_bound {H : Type} [Group H] [Finite H] {p : ℕ}
    [Fact p.Prime] (hH : IsPGroup p H) (A : Rep ℤ H) [Finite A]
    (n : ℕ) (hA : Nat.card A = p ^ n) :
    Nat.card (H1 A) ≤ Nat.card A ^ (Nat.card H - 1) := by
  induction n generalizing A with
  | zero =>
    have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp (by simpa using hA)).1
    have : Subsingleton (H1 A) :=
      ((ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance).subsingleton
    simp
  | succ n ih =>
    have hdvd : p ∣ Nat.card A := by
      rw [hA, pow_succ]
      exact dvd_mul_left p (p ^ n)
    obtain ⟨x, hfix, horder⟩ := exists_fixed_prime_order hH A hdvd
    let : Module ℤ A := A.hV2
    let W : Submodule ℤ A := ℤ ∙ x
    have hxW : x ∈ W := Submodule.mem_span_singleton_self x
    have hmem (y : A) : y ∈ W ↔ ∃ m : ℤ, m • x = y := by
      rw [Submodule.mem_span_singleton]
      exact exists_congr fun m =>
        iff_of_eq (congrArg (· = y) (int_smul_eq_zsmul A.hV2 m x))
    have hf (g : H) {y : A} (hy : y ∈ W) : A.ρ g y = y := by
      obtain ⟨m, rfl⟩ := (hmem y).mp hy
      rw [map_zsmul, hfix]
    have hW : ∀ g, W ≤ W.comap (A.ρ g) := fun g y hy => by
      change A.ρ g y ∈ W
      rwa [hf g hy]
    let B := A.subrepresentation W hW
    have : B.IsTrivial := by
      refine @Representation.IsTrivial.mk ℤ H B _ _ _ B.hV2 B.ρ ?_
      intro g
      apply @LinearMap.ext ℤ ℤ B B _ _ _ _ B.hV2 B.hV2
      intro y
      apply Subtype.ext
      exact hf g y.2
    have hspan (y : W) : ∃ m : ℤ, m • (⟨x, hxW⟩ : W) = y := by
      obtain ⟨m, hm⟩ := (hmem y).mp y.2
      exact ⟨m, Subtype.ext hm⟩
    have hcyc := homology_cyclic_bound B ⟨x, hxW⟩ hspan
    let Q := A.quotient W hW
    let : Finite Q := Finite.of_surjective W.mkQ W.mkQ_surjective
    have hcardW : Nat.card W = p := by
      have hW' : W.toAddSubgroup = AddSubgroup.zmultiples x := by
        ext y
        change y ∈ W ↔ y ∈ AddSubgroup.zmultiples x
        rw [hmem, AddSubgroup.mem_zmultiples_iff]
      change Nat.card W.toAddSubgroup = p
      rw [hW', Nat.card_zmultiples, horder]
    have hcards : Nat.card A = Nat.card W * Nat.card Q := W.card_eq_card_quotient_mul_card
    have hp := Fact.out (p := p.Prime)
    have hcardQ : Nat.card Q = p ^ n := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [hA, hcardW, pow_succ'] using hcards.symm
    have hbase : Nat.card H ≤ p ^ (Nat.card H - 1) := by
      have := Nat.lt_pow_self (n := Nat.card H - 1) hp.one_lt
      omega
    calc
      Nat.card (H1 A) ≤ Nat.card (H1 B) * Nat.card (H1 Q) :=
        homology_exact_bound A W hW
      _ ≤ p ^ (Nat.card H - 1) * Nat.card Q ^ (Nat.card H - 1) :=
        Nat.mul_le_mul (hcyc.trans hbase) (ih Q hcardQ)
      _ = Nat.card A ^ (Nat.card H - 1) := by rw [← Nat.mul_pow, ← hcardW, ← hcards]

end OMA.S_mo_219896

open OMA.S_mo_219896 in
theorem OMA.solution : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p hp hG N _
  have : Fact p.Prime := ⟨hp⟩
  let : Finite (Additive (Abelianization N)) :=
    Finite.of_surjective (fun n : N => Additive.ofMul (Abelianization.of n))
      (Additive.ofMul.surjective.comp (abelianization_surjective N))
  let : Finite (Abelianization N) := Finite.of_equiv _ Additive.toMul
  have hab := (hG.to_subgroup N).of_surjective Abelianization.of (abelianization_surjective N)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hab
  let A := Rep.of (conjRep N)
  let B := Rep.of (quotientConjRep N)
  exact ⟨finite_h1 A, finite_h1 B, homology_bound hG A n hn,
    homology_bound (hG.to_quotient N) B n hn⟩
