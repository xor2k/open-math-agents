import OMAStatements.S_mo_322614
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_322614

lemma card_ab (p n : ℕ) (hp : p.Prime) :
    Nat.card (Quot (Conj (Multiplicative (ZMod p)) p n)) = p ^ n := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpow : ∀ x : Multiplicative (ZMod p), x ^ p ^ 1 = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    simp
  have e1 : Quot (Conj (Multiplicative (ZMod p)) p n) ≃ (Fin n → Multiplicative (ZMod p)) :=
    { toFun := Quot.lift (fun a => a.1) (by
        rintro a b ⟨g, hg⟩
        funext i
        rw [hg i, mul_comm g, mul_inv_cancel_right])
      invFun := fun f => Quot.mk _ ⟨f, fun i j => Commute.all _ _, fun i => ⟨1, hpow _⟩⟩
      left_inv := by rintro ⟨a⟩; rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e1, Nat.card_fun, Nat.card_congr (Multiplicative.toAdd (α := ZMod p)),
    Nat.card_zmod, Nat.card_fin]

lemma card_cc (p : ℕ) : Nat.card (ConjClasses (Multiplicative (ZMod p))) = p := by
  have h : Function.Bijective (ConjClasses.mk : Multiplicative (ZMod p) → _) :=
    ⟨fun a b h => isConj_iff_eq.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h), ConjClasses.mk_surjective⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_congr (Multiplicative.toAdd (α := ZMod p)),
    Nat.card_zmod]

abbrev act (G : Type) [Group G] (p n : ℕ) : MulAction G (Tup G p n) where
  smul g a := ⟨fun i => g * a.1 i * g⁻¹, fun i j => by
      have h := (a.2.1 i j).eq
      change g * a.1 i * g⁻¹ * (g * a.1 j * g⁻¹) = g * a.1 j * g⁻¹ * (g * a.1 i * g⁻¹)
      calc _ = g * (a.1 i * a.1 j) * g⁻¹ := by group
        _ = g * (a.1 j * a.1 i) * g⁻¹ := by rw [h]
        _ = _ := by group, fun i => by
      obtain ⟨k, hk⟩ := a.2.2 i
      exact ⟨k, by rw [conj_pow, hk]; group⟩⟩
  one_smul a := Subtype.ext (funext fun i => by
    change 1 * a.1 i * 1⁻¹ = a.1 i
    group)
  mul_smul g h a := Subtype.ext (funext fun i => by
    change (g * h) * a.1 i * (g * h)⁻¹ = g * (h * a.1 i * h⁻¹) * g⁻¹
    group)

lemma burnside (G : Type) [Group G] (p n : ℕ) :
    Nat.card (Quot (Conj G p n)) * Nat.card G =
      Nat.card {x : Tup G p n × G // ∀ i, Commute x.2 (x.1.1 i)} := by
  letI := act G p n
  have hs : ∀ (g : G) (a : Tup G p n) (i), (g • a).1 i = g * a.1 i * g⁻¹ := fun _ _ _ => rfl
  have e1 : Quot (Conj G p n) ≃ Quotient (MulAction.orbitRel G (Tup G p n)) :=
    Quot.congr (Equiv.refl _) (by
      intro a b
      constructor
      · rintro ⟨g, hg⟩
        refine (MulAction.orbitRel G (Tup G p n)).symm ⟨g, ?_⟩
        exact Subtype.ext (funext fun i => (hg i).symm)
      · intro h
        obtain ⟨g, hg⟩ := (MulAction.orbitRel G (Tup G p n)).symm h
        exact ⟨g, fun i => by rw [← hs]; exact congrArg (fun t : Tup G p n => t.1 i) hg.symm⟩)
  have e2 : (Σ g : G, MulAction.fixedBy (Tup G p n) g) ≃
      {x : Tup G p n × G // ∀ i, Commute x.2 (x.1.1 i)} :=
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun (g : G) (a : Tup G p n) => a ∈ MulAction.fixedBy (Tup G p n) g)).symm.trans
    ((Equiv.prodComm G (Tup G p n)).subtypeEquiv (by
      rintro ⟨g, a⟩
      change g • a = a ↔ ∀ i, Commute g (a.1 i)
      constructor
      · intro h i
        have := congrArg (fun t : Tup G p n => t.1 i) h
        exact mul_inv_eq_iff_eq_mul.1 this
      · intro h
        exact Subtype.ext (funext fun i => mul_inv_eq_iff_eq_mul.2 (h i))))
  rw [← Nat.card_congr e2, Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup G (Tup G p n)),
    Nat.card_prod, Nat.card_congr e1]

lemma height_one (G : Type) [Group G] (p : ℕ) (h : IsPGroup p G) :
    Nat.card (Quot (Conj G p 1)) = Nat.card (ConjClasses G) := by
  let e : Tup G p 1 ≃ G :=
    { toFun := fun a => a.1 0
      invFun := fun g => ⟨fun _ => g, fun _ _ => Commute.refl _, fun _ => h g⟩
      left_inv := fun a => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
      right_inv := fun g => rfl }
  refine Nat.card_congr (Quot.congr (rb := (IsConj.setoid G).r) e ?_)
  intro a b
  change (∃ g : G, ∀ i, b.1 i = g * a.1 i * g⁻¹) ↔ IsConj (a.1 0) (b.1 0)
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, (hg 0).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, fun i => by rw [Subsingleton.elim i 0]; exact hg.symm⟩

lemma weier (R : Type) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (m : ℕ) (g : PowerSeries R)
    (hg : (PowerSeries.map (IsLocalRing.residue R) g).order = (m : ℕ∞)) :
    Module.Free R (PowerSeries R ⧸ Ideal.span {g}) ∧
      Module.finrank R (PowerSeries R ⧸ Ideal.span {g}) = m := by
  have h0 : PowerSeries.map (IsLocalRing.residue R) g ≠ 0 := by
    intro h
    rw [h, PowerSeries.order_zero] at hg
    exact ENat.coe_ne_top m hg.symm
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization h0
  have hd := H.natDegree_eq_toNat_order_map
  rw [hg, ENat.toNat_coe] at hd
  let b := (AdjoinRoot.powerBasis' H.isDistinguishedAt.monic).basis
  let e : AdjoinRoot f ≃ₗ[R] (PowerSeries R ⧸ Ideal.span {g}) := H.algEquivQuotient.toLinearEquiv
  let b' := b.map e
  refine ⟨Module.Free.of_basis b', ?_⟩
  rw [Module.finrank_eq_card_basis b', Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hd]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_322614.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _ p n hp g hg
    rw [card_ab p n hp]
    exact weier R _ g hg
  · intro p n hp
    refine ⟨card_ab p n hp, card_cc p, fun hn => ?_⟩
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  · intro G _ _ p n
    exact burnside G p n
  · intro G _ p h
    exact height_one G p h
