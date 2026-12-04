import OMAStatements.S_mo_311812

open OMA.S_mo_311812
open Coalgebra TensorProduct WithConv Module
open scoped TensorProduct Kronecker

universe u

section

variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A]

noncomputable def moBlock (D : CoordinateDecomposition A) (b : D.Block) : Corep A where
  Index := Fin (D.size b)
  coeff i j := D.basis ⟨b, i, j⟩
  counit_coeff := D.counit_basis b
  comul_coeff := D.comul_basis b

lemma moNatural (d : Dual A) {V W : Corep A} (f : Matrix W.Index V.Index ℂ)
    (hf : Intertwines f) : differentiate d W * f = f * differentiate d V := by
  ext i j
  have h := congrArg (fun M : Matrix W.Index V.Index A => d.ofConv (M i j)) hf
  change d.ofConv (∑ k, algebraMap ℂ A (f i k) * V.coeff k j) =
    d.ofConv (∑ k, W.coeff i k * algebraMap ℂ A (f k j)) at h
  have hm (z : ℂ) (a : A) : d.ofConv (algebraMap ℂ A z * a) = z * d.ofConv a := by
    rw [← Algebra.smul_def]
    exact d.ofConv.map_smul z a
  have hm' (z : ℂ) (a : A) : d.ofConv (a * algebraMap ℂ A z) = d.ofConv a * z := by
    rw [mul_comm a, hm, mul_comm]
  change (∑ k, d.ofConv (W.coeff i k) * f k j) = ∑ k, f i k * d.ofConv (V.coeff k j)
  simpa only [map_sum, hm, hm'] using h.symm

noncomputable def moSlice (D : CoordinateDecomposition A) (b : D.Block) (r i : Fin (D.size b)) :
    A ⊗[ℂ] A →ₗ[ℂ] A :=
  TensorProduct.lid ℂ A ∘ₗ
    TensorProduct.map (D.basis.coord ⟨b, r, i⟩) (LinearMap.id : A →ₗ[ℂ] A)

lemma moSlice_tmul (D : CoordinateDecomposition A) (b : D.Block) (r i : Fin (D.size b))
    (x y : A) : moSlice D b r i (x ⊗ₜ[ℂ] y) = D.basis.coord ⟨b, r, i⟩ x • y := by
  simp [moSlice]

lemma moSlice_comul (D : CoordinateDecomposition A) (b : D.Block) (r i : Fin (D.size b))
    (x : A) : moSlice D b r i (comul (R := ℂ) x) =
      ∑ k, D.basis.coord ⟨b, r, k⟩ x • D.basis ⟨b, i, k⟩ := by
  classical
  let L : A →ₗ[ℂ] A :=
    ∑ k, (D.basis.coord ⟨b, r, k⟩).smulRight (D.basis ⟨b, i, k⟩)
  have h : moSlice D b r i ∘ₗ comul = L := by
    apply D.basis.ext
    rintro ⟨c, p, q⟩
    simp only [LinearMap.comp_apply, D.comul_basis, map_sum, moSlice_tmul,
      L, LinearMap.sum_apply, LinearMap.smulRight_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]
    by_cases hbc : b = c
    · subst c
      by_cases hrp : r = p
      · subst p
        simp [eq_comm]
      · simp [Ne.symm hrp]
    · simp [Ne.symm hbc]
  simpa only [LinearMap.comp_apply, L, LinearMap.sum_apply, LinearMap.smulRight_apply]
    using LinearMap.congr_fun h x

lemma moRow_intertwines (D : CoordinateDecomposition A) (V : Corep A) (s : V.Index)
    (b : D.Block) (r : Fin (D.size b)) :
    Intertwines (V := V) (W := moBlock D b)
      (fun i j => D.basis.coord ⟨b, r, i⟩ (V.coeff s j)) := by
  unfold Intertwines
  ext i j
  change Fin (D.size b) at i
  have h := congrArg (moSlice D b r i) (V.comul_coeff s j)
  simp only [moSlice_comul, map_sum, moSlice_tmul, Algebra.smul_def] at h
  change (∑ t : V.Index, algebraMap ℂ A (D.basis.coord ⟨b, r, i⟩ (V.coeff s t)) *
      V.coeff t j) =
    ∑ t : Fin (D.size b), D.basis ⟨b, i, t⟩ *
      algebraMap ℂ A (D.basis.coord ⟨b, r, t⟩ (V.coeff s j))
  simpa only [mul_comm] using h.symm

lemma moRecognize (D : CoordinateDecomposition A) (d : Dual A) (E : Family A)
    (hE : ∀ {V W : Corep A} (f : Matrix W.Index V.Index ℂ),
      Intertwines f → E W * f = f * E V)
    (hD : ∀ b, E (moBlock D b) = differentiate d (moBlock D b)) :
    E = differentiate d := by
  funext V
  ext s j
  let x : A := ∑ t, (E V t j - differentiate d V t j) • V.coeff s t
  have hx : x = 0 := by
    apply D.basis.repr.injective
    ext ⟨b, r, i⟩
    let f : Matrix (moBlock D b).Index V.Index ℂ :=
      fun k t => D.basis.coord ⟨b, r, k⟩ (V.coeff s t)
    have hf : Intertwines f := moRow_intertwines D V s b r
    have hN := moNatural d f hf
    rw [← hD b] at hN
    have h := (hE f hf).symm.trans hN
    have he := congrArg (fun M : Matrix (moBlock D b).Index V.Index ℂ => M i j) h
    change (∑ t, f i t * E V t j) = ∑ t, f i t * differentiate d V t j at he
    change D.basis.coord ⟨b, r, i⟩ x = D.basis.coord ⟨b, r, i⟩ 0
    simp only [x, map_zero, map_sum, map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa only [f, mul_comm] using he
  have h := congrArg (counit (R := ℂ)) hx
  simp only [x, map_sum, map_smul, map_zero, V.counit_coeff, smul_eq_mul, Matrix.one_apply] at h
  exact sub_eq_zero.mp (by simpa using h)

lemma moInjective (D : CoordinateDecomposition A) :
    Function.Injective (differentiate : Dual A →ₐ[ℂ] Family A) := by
  intro d e h
  apply WithConv.ofConv_injective
  apply D.basis.ext
  rintro ⟨b, i, j⟩
  exact congrArg (fun E : Family A => E (moBlock D b) i j) h

lemma moLift (D : CoordinateDecomposition A) (E : Family A)
    (hE : IsTensorDerivation E) : ∃ d : Dual A, differentiate d = E := by
  classical
  let d : Dual A := WithConv.toConv (D.basis.constr ℂ
    (fun p => E (moBlock D p.1) p.2.1 p.2.2))
  refine ⟨d, (moRecognize D d E hE.1 ?_).symm⟩
  intro b
  ext i j
  change E (moBlock D b) i j = (D.basis.constr ℂ _ : A →ₗ[ℂ] ℂ) (D.basis ⟨b, i, j⟩)
  rw [Basis.constr_basis]

lemma moTensor (d : Dual A) (V W : Corep A)
    (i j : V.Index) (k l : W.Index) :
    differentiate d (V.tensor W) (i, k) (j, l) =
      (differentiate d V ⊗ₖ 1 + 1 ⊗ₖ differentiate d W :
        Matrix (V.Index × W.Index) (V.Index × W.Index) ℂ) (i, k) (j, l) ↔
      d (V.coeff i j * W.coeff k l) =
        d (V.coeff i j) * counit (R := ℂ) (W.coeff k l) +
          counit (R := ℂ) (V.coeff i j) * d (W.coeff k l) := by
  rw [V.counit_coeff, W.counit_coeff]
  rfl

lemma moDeriv_iff (D : CoordinateDecomposition A) (d : Dual A) :
    IsTensorDerivation (differentiate d) ↔ IsIdentityDerivation d := by
  constructor
  · intro h
    have coeff (p q : Σ b : D.Block, Fin (D.size b) × Fin (D.size b)) :
        d (D.basis p * D.basis q) =
          d (D.basis p) * counit (R := ℂ) (D.basis q) +
            counit (R := ℂ) (D.basis p) * d (D.basis q) := by
      obtain ⟨b, i, j⟩ := p
      obtain ⟨c, k, l⟩ := q
      exact (moTensor d (moBlock D b) (moBlock D c) i j k l).mp
        (congrArg (fun M => M (i, k) (j, l)) (h.2 (moBlock D b) (moBlock D c)))
    let ε : A →ₗ[ℂ] ℂ := counit
    let L : A →ₗ[ℂ] A →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ
      (fun a b => d.ofConv (a * b))
      (by intros; simp only [add_mul, map_add])
      (by intros; simp only [smul_mul_assoc, map_smul])
      (by intros; simp only [mul_add, map_add])
      (by intros; simp only [mul_smul_comm, map_smul])
    let R : A →ₗ[ℂ] A →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ
      (fun a b => d.ofConv a * ε b + ε a * d.ofConv b)
      (by intros; simp only [map_add, add_mul]; abel)
      (by intros; simp only [map_smul, smul_eq_mul]; ring)
      (by intros; simp only [map_add, mul_add]; abel)
      (by intros; simp only [map_smul, smul_eq_mul]; ring)
    have he : L = R := D.basis.ext (fun p => D.basis.ext (coeff p))
    intro a b
    exact congrArg (fun f : A →ₗ[ℂ] A →ₗ[ℂ] ℂ => f a b) he
  · intro h
    refine ⟨fun f hf => moNatural d f hf, ?_⟩
    intro V W
    ext ⟨i, k⟩ ⟨j, l⟩
    exact (moTensor d V W i j k l).mpr (h _ _)

noncomputable def moLie : Dual A →ₗ⁅ℂ⁆ Family A where
  __ := (differentiate : Dual A →ₐ[ℂ] Family A).toLinearMap
  map_lie' := by
    intro x y
    change differentiate (x * y - y * x) = differentiate x * differentiate y - differentiate y * differentiate x
    rw [map_sub, map_mul, map_mul]

end

theorem OMA.solution : type_of% @OMA.S_mo_311812.main := by
  intro A _ _ _ _ hD
  obtain ⟨D⟩ := hD
  let g := (TensorDerivations A).comap moLie
  let F : g →ₗ⁅ℂ⁆ Family A := moLie.comp g.incl
  let f : g →ₗ⁅ℂ⁆ TensorDerivations A :=
    { toLinearMap := F.toLinearMap.codRestrict (TensorDerivations A).toSubmodule
        (fun d => d.property)
      map_lie' := by
        intro x y
        apply Subtype.ext
        exact F.map_lie' }
  have hf : Function.Bijective f := by
    constructor
    · intro d e h
      apply Subtype.ext
      exact moInjective D (congrArg Subtype.val h)
    · intro E
      obtain ⟨d, hd⟩ := moLift D E.val E.property
      have hm : d ∈ g := by
        change differentiate d ∈ TensorDerivations A
        rw [hd]
        exact E.property
      exact ⟨⟨d, hm⟩, Subtype.ext hd⟩
  refine ⟨g, LieEquiv.ofBijective f hf, ?_, ?_⟩
  · exact moDeriv_iff D
  · intro d
    rfl
