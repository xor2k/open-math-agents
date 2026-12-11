import OMAStatements.S_mo_139522

open scoped BigOperators

namespace OMA.Mo139522

open OMA.S_mo_139522

private abbrev action {V : Type} (A B : SimpleGraph V) :
    MulAction (AutPair A B) (Equiv.Perm V) where
  smul := move
  one_smul p := by
    ext x
    rfl
  mul_smul g h p := by
    ext x
    rfl

end OMA.Mo139522

open OMA.S_mo_139522

theorem OMA.solution : type_of% @OMA.S_mo_139522.main := by
  intro V _ _ A B
  classical
  let G := AutPair A B
  let X := Equiv.Perm V
  letI : MulAction G X := OMA.Mo139522.action A B
  letI : Finite (A ≃g A) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  letI : Finite (B ≃g B) :=
    Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let I := Quotient (MulAction.orbitRel G X)
  let q : X → I := Quotient.mk (MulAction.orbitRel G X)
  letI : Finite I := Finite.of_surjective q (fun i => ⟨i.out, i.out_eq⟩)
  letI : Fintype I := Fintype.ofFinite I
  let rep : I → X := Quotient.out
  let n : I → ℕ := fun i => Nat.card (MulAction.orbit G (rep i))
  have hr (p : X) (i : I) : q p = i ↔ ∃ g : G, move g (rep i) = p := by
    have hi : q (rep i) = i := i.out_eq
    calc
      q p = i ↔ q p = q (rep i) := by rw [hi]
      _ ↔ ∃ g : G, move g (rep i) = p := Quotient.eq
  have hc (i : I) :
      Nat.card {p : X // q p = i} = n i :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun p => hr p i))
  have hsum (M : Type) [AddCommMonoid M] (f : X → M)
      (hf : ∀ g : G, ∀ p : X, f (move g p) = f p) :
      (∑ p, f p) = ∑ i, n i • f (rep i) := by
    letI (i : I) : Fintype {p : X // q p = i} := Fintype.ofFinite _
    calc
      (∑ p, f p) = ∑ z : Σ i : I, {p : X // q p = i}, f z.2.1 :=
        ((Equiv.sigmaFiberEquiv q).sum_comp f).symm
      _ = ∑ i : I, ∑ p : {p : X // q p = i}, f p.1 := Fintype.sum_sigma _
      _ = ∑ i, n i • f (rep i) := by
        apply Finset.sum_congr rfl
        intro i _
        have he (p : {p : X // q p = i}) : f p.1 = f (rep i) := by
          obtain ⟨g, hg⟩ := (hr p.1 i).mp p.2
          rw [← hg, hf]
        simp only [he, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, hc]
  refine ⟨I, inferInstance, rep, n, ?_, ?_, ?_, ?_, hsum⟩
  · intro p
    exact ⟨q p, (hr p _).mp rfl, fun i hi => ((hr p i).mpr hi).symm⟩
  · intro i
    rfl
  · intro i
    have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G (rep i))
    rw [Nat.card_prod] at h
    change n i * Nat.card (MulAction.stabilizer G (rep i)) = Nat.card G at h
    change n i = (Nat.card (B ≃g B) * Nat.card (A ≃g A)) /
      Nat.card (MulAction.stabilizer G (rep i))
    rw [← Nat.card_prod, ← h, mul_comm, Nat.mul_div_cancel_left _ Finite.card_pos]
  · have h := hsum ℕ (fun _ => 1) (fun _ _ => rfl)
    simpa [X, Fintype.card_perm, nsmul_eq_mul] using h.symm
