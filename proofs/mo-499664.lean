import OMAStatements.S_mo_499664

/-- Ring isomorphisms commute with the algebra maps from `ZMod p`. -/
private def overZMod (p : ℕ) {K L : Type*} [Field K] [Field L]
    [Algebra (ZMod p) K] [Algebra (ZMod p) L] (e : K ≃+* L) : K ≃ₐ[ZMod p] L :=
  AlgEquiv.ofRingEquiv (f := e) fun x =>
    RingHom.congr_fun
      (RingHom.ext_zmod (e.toRingHom.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) L)) x

private def ringAutEquivAlgAut (p : ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] :
    (K ≃+* K) ≃* (K ≃ₐ[ZMod p] K) where
  toFun := overZMod p
  invFun := AlgEquiv.toRingEquiv
  left_inv _ := RingEquiv.ext fun _ => rfl
  right_inv _ := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

private theorem card_eq_pow_card_ringAut (p : ℕ) [Fact p.Prime] (K : Type*)
    [Field K] [Fintype K] [Algebra (ZMod p) K] :
    Fintype.card K = p ^ Nat.card (K ≃+* K) := by
  rw [Nat.card_congr (ringAutEquivAlgAut p K).toEquiv, IsGalois.card_aut_eq_finrank (ZMod p) K]
  exact (FiniteField.pow_finrank_eq_card p K).symm

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  intro p _ K L _ _ _ _ _ _
  have hK := card_eq_pow_card_ringAut p K
  have hL := card_eq_pow_card_ringAut p L
  refine ⟨hK, ?_⟩
  constructor
  · rintro ⟨e⟩
    refine ⟨FiniteField.ringEquivOfCardEq ?_⟩
    rw [hK, hL, Nat.card_congr e.toEquiv]
  · rintro ⟨e⟩
    exact ⟨(ringAutEquivAlgAut p K).trans ((overZMod p e).autCongr.trans
      (ringAutEquivAlgAut p L).symm)⟩
