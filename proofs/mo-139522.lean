import OMAStatements.S_mo_139522
open OMA.S_mo_139522

abbrev omaGraphAction {V : Type} (A B : SimpleGraph V) :
    MulAction (AutPair A B) (Equiv.Perm V) where
  smul := move
  one_smul p := by
    ext x
    rfl
  mul_smul g h p := by
    ext x
    rfl

lemma omaGraphAutFinite {V : Type} [Fintype V] (A : SimpleGraph V) : Finite (A ≃g A) := by
  apply Finite.of_injective (fun g : A ≃g A => g.toEquiv)
  intro g h eq
  ext x
  exact Equiv.congr_fun eq x

theorem OMA.solution : type_of% @OMA.S_mo_139522.main := by
  classical
  intro V _ _ A B
  let G := AutPair A B
  let P := Equiv.Perm V
  letI : MulAction G P := omaGraphAction A B
  letI : Finite (A ≃g A) := omaGraphAutFinite A
  letI : Finite (B ≃g B) := omaGraphAutFinite B
  letI : Fintype G := Fintype.ofFinite (AutPair A B)
  let R := MulAction.orbitRel G P
  let I := Quotient R
  letI : Finite I := Quotient.finite R
  letI : Fintype I := Fintype.ofFinite I
  let q : P → I := Quotient.mk R
  let rep : I → P := Quotient.out
  let O (i : I) := {p : P // ∃ g : G, move g (rep i) = p}
  letI (i : I) : Fintype (O i) := Fintype.ofFinite _
  let n (i : I) := Nat.card (O i)
  have hclass (i : I) (p : P) : (∃ g : G, move g (rep i) = p) ↔ q p = i := by
    calc
      (∃ g : G, move g (rep i) = p) ↔ q p = q (rep i) := by
        exact (@Quotient.eq P R p (rep i)).symm
      _ ↔ q p = i := by rw [show q (rep i) = i from Quotient.out_eq i]
  let e : (Σ i, O i) ≃ P :=
    (Equiv.sigmaCongrRight (fun i => Equiv.subtypeEquivRight (hclass i))).trans
      (Equiv.sigmaFiberEquiv q)
  have hsum (M : Type) [AddCommMonoid M] (f : P → M)
      (hf : ∀ g : G, ∀ p : P, f (move g p) = f p) :
      (∑ p, f p) = ∑ i, n i • f (rep i) := by
    calc
      (∑ p, f p) = ∑ x : Σ i, O i, f (e x) :=
        (Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm
      _ = ∑ i, ∑ x : O i, f x.val := by
        exact Fintype.sum_sigma (fun x : Σ i, O i => f x.2.val)
      _ = ∑ i, n i • f (rep i) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (∑ x : O i, f x.val) = ∑ _x : O i, f (rep i) := by
            apply Finset.sum_congr rfl
            intro x _
            obtain ⟨g, hg⟩ := x.property
            rw [← hg, hf]
          _ = n i • f (rep i) := by
            rw [Finset.sum_const, Finset.card_univ]
            unfold n
            rw [Nat.card_eq_fintype_card]
  refine ⟨I, inferInstance, rep, n, ?_, ?_, ?_, ?_, hsum⟩
  · intro p
    refine ⟨q p, (hclass (q p) p).2 rfl, ?_⟩
    intro i hi
    exact ((hclass i p).1 hi).symm
  · intro i
    rfl
  · intro i
    let S := MulAction.stabilizer G (rep i)
    letI : Fintype S := Fintype.ofFinite _
    have hmul : n i * Nat.card S = Nat.card G := by
      change Nat.card (MulAction.orbit G (rep i)) * Nat.card S = Nat.card G
      simpa only [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (rep i)
    have hpos : 0 < Nat.card S := Nat.card_pos
    change n i = (Nat.card (B ≃g B) * Nat.card (A ≃g A)) / Nat.card S
    rw [← Nat.card_prod]
    exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm
  · have hc : Fintype.card P = ∑ i, n i := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] using
        hsum ℕ (fun _ => 1) (fun _ _ => rfl)
    calc
      (∑ i, n i) = Nat.card P := hc.symm.trans Nat.card_eq_fintype_card.symm
      _ = (Fintype.card V).factorial := by
        change Nat.card (Equiv.Perm V) = _
        rw [Nat.card_perm, Nat.card_eq_fintype_card]
