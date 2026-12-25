import OMAStatements.S_mo_442157

namespace OMA.S_mo_442157

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

lemma Rep.ext' {F : Foliation k R} {M : Type} [AddCommGroup M] [Module R M] {ρ τ : Rep F M}
    (h : ∀ X m, ρ.nabla X m = τ.nabla X m) : ρ = τ := by
  cases ρ
  cases τ
  congr
  funext X m
  exact h X m

lemma mk_br (F : Foliation k R) (X : F.dist) {Y Z : Derivation k R R}
    (h : (Submodule.Quotient.mk Y : Derivation k R R ⧸ F.dist) = Submodule.Quotient.mk Z) :
    (Submodule.Quotient.mk ⁅X.1, Y⁆ : Derivation k R R ⧸ F.dist) =
      Submodule.Quotient.mk ⁅X.1, Z⁆ := by
  rw [Submodule.Quotient.eq] at h ⊢
  rw [← lie_sub]
  exact F.involutive _ X.2 _ h

noncomputable def lft (F : Foliation k R) (q : Derivation k R R ⧸ F.dist) : Derivation k R R :=
  Function.surjInv (Submodule.Quotient.mk_surjective F.dist) q

lemma mk_lft (F : Foliation k R) (q : Derivation k R R ⧸ F.dist) :
    (Submodule.Quotient.mk (lft F q) : Derivation k R R ⧸ F.dist) = q :=
  Function.surjInv_eq (Submodule.Quotient.mk_surjective F.dist) q

noncomputable def bottMap (F : Foliation k R) (X : F.dist) (q : Derivation k R R ⧸ F.dist) :
    Derivation k R R ⧸ F.dist :=
  Submodule.Quotient.mk ⁅X.1, lft F q⁆

lemma bott_mk (F : Foliation k R) (X : F.dist) (Y : Derivation k R R) :
    bottMap F X (Submodule.Quotient.mk Y) = Submodule.Quotient.mk ⁅X.1, Y⁆ :=
  mk_br F X (mk_lft F _)

noncomputable def bott (F : Foliation k R) : Rep F (Derivation k R R ⧸ F.dist) where
  nabla := bottMap F
  add_left X Y q := by
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [bott_mk, Submodule.coe_add, add_lie, Submodule.Quotient.mk_add]
  smul_left f X q := by
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [bott_mk, bott_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have : ⁅((f • X : F.dist) : Derivation k R R), Z⁆ - f • ⁅X.1, Z⁆ = (-(Z f)) • X.1 := by
      ext a
      simp only [Submodule.coe_smul, Derivation.sub_apply, Derivation.commutator_apply,
        Derivation.smul_apply, Derivation.leibniz, smul_eq_mul]
      ring
    rw [this]
    exact F.dist.smul_mem _ X.2
  add_right X q q' := by
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨Z', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [← Submodule.Quotient.mk_add, bott_mk, bott_mk, bott_mk, lie_add,
      Submodule.Quotient.mk_add]
  leibniz X f q := by
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, bott_mk, bott_mk, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    congr 1
    ext a
    simp only [Derivation.add_apply, Derivation.commutator_apply,
      Derivation.smul_apply, Derivation.leibniz, smul_eq_mul]
    ring
  flat X Y q := by
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [bott_mk]
    rw [← Submodule.Quotient.mk_sub]
    congr 1
    exact lie_lie X.1 Y.1 Z

lemma rank_one {F : Foliation k R} (ρ : Rep F R) (X : F.dist) (f : R) :
    ρ.nabla X f = X.1 f + ρ.nabla X 1 * f := by
  have h := ρ.leibniz X f 1
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  ring

def toForm {F : Foliation k R} (ρ : Rep F R) : F.dist →ₗ[R] R where
  toFun X := ρ.nabla X 1
  map_add' X Y := ρ.add_left X Y 1
  map_smul' f X := ρ.smul_left f X 1

lemma toForm_closed {F : Foliation k R} (ρ : Rep F R) : IsClosedForm F (toForm ρ) := by
  intro X Y
  change X.1 (ρ.nabla Y 1) - Y.1 (ρ.nabla X 1) - ρ.nabla (F.br X Y) 1 = 0
  rw [ρ.flat, rank_one ρ X (ρ.nabla Y 1), rank_one ρ Y (ρ.nabla X 1)]
  ring

def ofForm (F : Foliation k R) (ω : F.dist →ₗ[R] R) (h : IsClosedForm F ω) : Rep F R where
  nabla X f := X.1 f + ω X * f
  add_left X Y f := by
    simp only [Submodule.coe_add, Derivation.add_apply, map_add]; ring
  smul_left f X g := by
    simp only [Submodule.coe_smul, Derivation.smul_apply, map_smul, smul_eq_mul]; ring
  add_right X f g := by
    simp only [map_add]; ring
  leibniz X f g := by
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  flat X Y f := by
    have hc := h X Y
    have hb : (F.br X Y).1 f = X.1 (Y.1 f) - Y.1 (X.1 f) :=
      Derivation.commutator_apply f
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hb]
    linear_combination (-f) * hc

def formEquiv (F : Foliation k R) : Rep F R ≃ {ω : F.dist →ₗ[R] R // IsClosedForm F ω} where
  toFun ρ := ⟨toForm ρ, toForm_closed ρ⟩
  invFun ω := ofForm F ω.1 ω.2
  left_inv ρ := Rep.ext' fun X f => (rank_one ρ X f).symm
  right_inv ω := by
    apply Subtype.ext
    ext X
    change X.1 1 + ω.1 X * 1 = ω.1 X
    simp

lemma iso_iff {F : Foliation k R} (ρ τ : Rep F R) : ρ.Isomorphic τ ↔
    ∃ u : Rˣ, ∀ X, ρ.nabla X 1 - τ.nabla X 1 = (↑u⁻¹ : R) * X.1 (u : R) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hv : ∀ f, φ f = f * φ 1 := fun f => by
      simpa using φ.map_smul f 1
    have hinv : φ.symm 1 * φ 1 = 1 := by rw [← hv]; simp
    refine ⟨⟨φ 1, φ.symm 1, by rw [mul_comm]; exact hinv, hinv⟩, fun X => ?_⟩
    have h := hφ X 1
    rw [hv, rank_one τ X (φ 1)] at h
    change ρ.nabla X 1 - τ.nabla X 1 = φ.symm 1 * X.1 (φ 1)
    linear_combination (φ.symm 1) * h + (τ.nabla X 1 - ρ.nabla X 1) * hinv
  · rintro ⟨u, hu⟩
    refine ⟨LinearEquiv.smulOfUnit u, fun X f => ?_⟩
    have e : ∀ g : R, (LinearEquiv.smulOfUnit u : R ≃ₗ[R] R) g = (u : R) * g := fun g => rfl
    rw [e, e, rank_one ρ X f, rank_one τ X (u * f)]
    simp only [Derivation.leibniz, smul_eq_mul]
    have h1 : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
    linear_combination (u : R) * f * hu X + f * X.1 (u : R) * h1

end OMA.S_mo_442157

open OMA.S_mo_442157 in
theorem OMA.solution : type_of% @OMA.S_mo_442157.main := by
  intro k R _ _ _ F
  refine ⟨⟨bott F, bott_mk F, ?_, ?_⟩, formEquiv F, fun ρ X f => rank_one ρ X f,
    fun ρ τ => iso_iff ρ τ⟩
  · intro τ h
    refine Rep.ext' fun X q => ?_
    obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (h X Z).trans (bott_mk F X Z).symm
  · intro Y
    constructor
    · intro h X hX
      have := (bott_mk F ⟨X, hX⟩ Y).symm.trans (h ⟨X, hX⟩)
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    · intro h X
      exact (bott_mk F X Y).trans ((Submodule.Quotient.mk_eq_zero _).mpr (h X.1 X.2))
