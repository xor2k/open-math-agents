import OMAStatements.S_mo_336935
import Mathlib

open CategoryTheory OMA.S_mo_336935

namespace Aux336935

/-! Existence: prime partial ideals. -/

/-- subsets of R whose trace on each commutative subring is a prime ideal -/
def PSpec (R : Type) [Ring R] : Type :=
  {I : Set R // ∀ (C : Type) [CommRing C] (φ : C →+* R), ∃ p : PrimeSpectrum C, φ ⁻¹' I = p.asIdeal}

def pComap {R S : Type} [Ring R] [Ring S] (f : R →+* S) (I : PSpec S) : PSpec R :=
  ⟨f ⁻¹' I.1, fun C _ φ => I.2 C (f.comp φ)⟩

def pFun : RingCat.{0}ᵒᵖ ⥤ Type where
  obj R := PSpec R.unop
  map f := TypeCat.ofHom (pComap f.unop.hom)

theorem pspec_comm {R : Type} [CommRing R] (I : PSpec R) : ∃ p : PrimeSpectrum R, I.1 = p.asIdeal := by
  obtain ⟨p, hp⟩ := I.2 R (RingHom.id R)
  exact ⟨p, by simpa using hp⟩

noncomputable def pspecEquiv (R : Type) [CommRing R] : PSpec R ≃ PrimeSpectrum R where
  toFun I := (pspec_comm I).choose
  invFun p := ⟨p.asIdeal, fun C _ φ => ⟨PrimeSpectrum.comap φ p, by ext; simp⟩⟩
  left_inv I := Subtype.ext (pspec_comm I).choose_spec.symm
  right_inv p := by
    have h := (pspec_comm (⟨p.asIdeal, fun C _ φ => ⟨PrimeSpectrum.comap φ p, by ext; simp⟩⟩ : PSpec R)).choose_spec
    exact PrimeSpectrum.ext (SetLike.coe_injective h.symm)

theorem exists_ext : ∃ F : RingCat.{0}ᵒᵖ ⥤ Type, ExtendsSpec F := by
  refine ⟨pFun, ⟨NatIso.ofComponents (fun R => (pspecEquiv R.unop).toIso) ?_⟩⟩
  intro R S f
  ext I
  apply PrimeSpectrum.ext
  apply SetLike.coe_injective
  have h1 := (pspec_comm (R := S.unop) (pComap f.unop.hom I)).choose_spec
  have h2 := (pspec_comm (R := R.unop) I).choose_spec
  refine h1.symm.trans ?_
  change f.unop.hom ⁻¹' I.1 = f.unop.hom ⁻¹' _
  exact congrArg _ h2

/-! The Kochen-Specker argument. -/

section KS

variable (F : RingCat.{0}ᵒᵖ ⥤ Type) (e : (forget₂ CommRingCat.{0} RingCat.{0}).op ⋙ F ≅ specPoints)

def pt {A : Type} [Ring A] (p : pts F A) (C : Type) [CommRing C] (φ : C →+* A) : PrimeSpectrum C :=
  e.hom.app (Opposite.op (CommRingCat.of C)) (F.map (RingCat.ofHom φ).op p)

theorem pt_comp {A : Type} [Ring A] (p : pts F A) {C D : Type} [CommRing C] [CommRing D] (φ : D →+* A) (g : C →+* D) :
    pt F e p C (φ.comp g) = PrimeSpectrum.comap g (pt F e p D φ) := by
  have h := e.hom.naturality (CommRingCat.ofHom g).op
  have h2 := ConcreteCategory.congr_hom h (F.map (RingCat.ofHom φ).op p)
  have h3 : F.map (RingCat.ofHom (φ.comp g)).op p =
      F.map (RingCat.ofHom g).op (F.map (RingCat.ofHom φ).op p) := by
    rw [RingCat.ofHom_comp, op_comp, F.map_comp]
    rfl
  unfold pt
  rw [h3]
  exact h2

/-- the value 0 or 1 of an element at the point p -/
def val {A : Type} [Ring A] (p : pts F A) (a : A) : Prop :=
  Polynomial.X ∉ (pt F e p (Polynomial ℤ) (Polynomial.aeval (R := ℤ) a).toRingHom).asIdeal

def frame {A : Type} [Ring A] (E : Fin 4 → A) (h : ∀ i j, E i * E j = if i = j then E i else 0) (h1 : ∑ i, E i = 1) :
    (Fin 4 → ℤ) →+* A where
  toFun c := ∑ i, c i • E i
  map_one' := by simpa using h1
  map_zero' := by simp
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' c d := by
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, h, Pi.mul_apply]
    simp

theorem val_frame {A : Type} [Ring A] (p : pts F A) (E : Fin 4 → A)
    (h : ∀ i j, E i * E j = if i = j then E i else 0) (h1 : ∑ i, E i = 1) : ∃! i, val F e p (E i) := by
  have key : ∀ i, val F e p (E i) ↔ (Pi.single i 1 : Fin 4 → ℤ) ∉ (pt F e p _ (frame E h h1)).asIdeal := by
    intro i
    have : (Polynomial.aeval (R := ℤ) (E i)).toRingHom =
        (frame E h h1).comp (Polynomial.aeval (R := ℤ) (Pi.single i 1 : Fin 4 → ℤ)).toRingHom := by
      apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · simp [frame, Pi.single_apply]
    unfold val
    rw [this, pt_comp]
    simp
  simp only [key]
  set q := pt F e p _ (frame E h h1)
  have hs : ∑ i, (Pi.single i 1 : Fin 4 → ℤ) = 1 := by
    simpa using Finset.univ_sum_single (1 : Fin 4 → ℤ)
  obtain ⟨i, hi⟩ : ∃ i, (Pi.single i 1 : Fin 4 → ℤ) ∉ q.asIdeal := by
    by_contra hc
    push Not at hc
    apply q.2.ne_top
    rw [Ideal.eq_top_iff_one, ← hs]
    exact Ideal.sum_mem _ fun i _ => hc i
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  have h0 : (Pi.single i 1 : Fin 4 → ℤ) * Pi.single j 1 = 0 := by
    ext k
    by_cases h1 : k = i
    · subst h1
      simp [Pi.single_apply, Ne.symm hne]
    · simp [Pi.single_apply, h1]
  rcases q.2.mem_or_mem (h0 ▸ q.asIdeal.zero_mem : _ * _ ∈ q.asIdeal) with h | h
  · exact hi h
  · exact hj h

/-- the 18 vectors -/
def vec : Fin 18 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0],
    ![1, -1, 1, -1], ![1, -1, -1, 1], ![0, 0, 1, 1], ![1, 1, 1, 1], ![0, 1, 0, -1], ![1, 0, 0, 1], ![1, 0, 0, -1],
    ![0, 1, -1, 0], ![1, 1, -1, 1], ![1, 1, 1, -1], ![-1, 1, 1, 1]]

/-- the 9 orthogonal bases -/
def bas : Fin 9 → Fin 4 → Fin 18 :=
  ![![0, 1, 2, 3], ![0, 4, 5, 6], ![7, 8, 2, 9], ![7, 10, 6, 11], ![1, 4, 12, 13], ![8, 10, 13, 14], ![15, 16, 3, 9],
    ![15, 17, 5, 11], ![16, 17, 12, 14]]

/-- four times the orthogonal projection to the k-th vector -/
def N (k : Fin 18) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => (4 / ∑ l, vec k l * vec k l) * (vec k i * vec k j)

theorem N_mul : ∀ (b : Fin 9) (i j : Fin 4), N (bas b i) * N (bas b j) = if i = j then 4 * N (bas b i) else 0 := by
  decide +kernel

theorem N_sum : ∀ b : Fin 9, ∑ i, N (bas b i) = 4 := by
  decide +kernel

include e in
theorem empty_of_hom {A : Type} [Ring A] (h2 : IsUnit (4 : A)) (ψ : Matrix (Fin 4) (Fin 4) ℤ →+* A) : IsEmpty (pts F A) := by
  classical
  refine ⟨fun p => ?_⟩
  obtain ⟨u, hu⟩ := h2
  set c : A := ↑u⁻¹
  have hc4 : c * 4 = 1 := by rw [← hu]; exact u.inv_mul
  have hc : ∀ a : A, Commute c a := by
    intro a
    apply Commute.units_inv_left
    rw [hu]
    have := Nat.cast_commute 4 a
    rwa [Nat.cast_ofNat] at this
  let P : Fin 18 → A := fun k => c * ψ (N k)
  have hP : ∀ b, ∃! i, val F e p (P (bas b i)) := by
    intro b
    apply val_frame F e p (fun i => P (bas b i))
    · intro i j
      have h1 := congrArg ψ (N_mul b i j)
      rw [map_mul] at h1
      have h3 : P (bas b i) * P (bas b j) = c * c * (ψ (N (bas b i)) * ψ (N (bas b j))) := by
        change c * ψ _ * (c * ψ _) = _
        rw [mul_assoc, ← mul_assoc (ψ _) c, ← (hc (ψ (N (bas b i)))).eq]
        simp only [mul_assoc]
      rw [h3, h1]
      split_ifs with hij
      · rw [map_mul, map_ofNat, ← mul_assoc, mul_assoc c c 4, hc4, mul_one]
      · rw [map_zero, mul_zero]
    · change ∑ i, c * ψ (N (bas b i)) = 1
      rw [← Finset.mul_sum, ← map_sum, N_sum, map_ofNat, hc4]
  let x : Fin 18 → ℕ := fun k => if val F e p (P k) then 1 else 0
  have hx : ∀ b, x (bas b 0) + x (bas b 1) + x (bas b 2) + x (bas b 3) = 1 := by
    intro b
    obtain ⟨i, hi, hu⟩ := hP b
    have h1 : ∀ j, x (bas b j) = if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [x, if_pos hi, if_true]
      · simp only [x, if_neg hj, if_neg fun h => hj (hu j h)]
    rw [h1, h1, h1, h1]
    fin_cases i <;> simp
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  have h6 := hx 6
  have h7 := hx 7
  have h8 := hx 8
  simp only [bas, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega

end KS

/-! Equivalent abelian categories have equivalent derived categories. -/

theorem derived_equiv {A B : Type 1} [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{1} A] [HasDerivedCategory.{1} B] (E : A ≌ B) : Nonempty (DerivedCategory A ≌ DerivedCategory B) := by
  let G := E.functor
  haveI : G.Additive := Functor.additive_of_preserves_binary_products G
  haveI : (G.mapHomologicalComplex (ComplexShape.up ℤ)).EssSurj := by
    refine ⟨fun K => ?_⟩
    haveI : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
    refine ⟨(E.inverse.mapHomologicalComplex _).obj K, ⟨HomologicalComplex.Hom.isoOfComponents
      (fun i => E.counitIso.app (K.X i)) ?_⟩⟩
    intro i j _
    exact (E.counitIso.hom.naturality (K.d i j)).symm
  haveI : (G.mapHomologicalComplex (ComplexShape.up ℤ)).IsEquivalence := {}
  let Φ := G.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  haveI : Φ.functor.IsEquivalence := this
  haveI : Φ.IsLocalizedEquivalence := by
    apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
    intro K L f hf
    let H := G.mapHomologicalComplex (ComplexShape.up ℤ)
    let g : H.objPreimage K ⟶ H.objPreimage L :=
      H.preimage ((H.objObjPreimageIso K).hom ≫ f ≫ (H.objObjPreimageIso L).inv)
    have hg : H.map g = (H.objObjPreimageIso K).hom ≫ f ≫ (H.objObjPreimageIso L).inv := H.map_preimage _
    have hq : HomologicalComplex.quasiIso A (ComplexShape.up ℤ) g := by
      rw [HomologicalComplex.mem_quasiIso_iff] at hf ⊢
      rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology g G]
      change QuasiIso (H.map g)
      rw [hg]
      infer_instance
    refine ⟨_, _, g, hq, ⟨Arrow.isoMk (H.objObjPreimageIso K) (H.objObjPreimageIso L) ?_⟩⟩
    change _ ≫ f = H.map g ≫ _
    rw [hg]
    simp
  haveI : CatCommSq Φ.functor DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  haveI : G.mapDerivedCategory.IsEquivalence := Φ.isEquivalence DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory
  exact ⟨G.mapDerivedCategory.asEquivalence⟩

theorem four_unit {R S : Type} [Ring R] [Ring S] (h : IsUnit (2 : R)) (f : Matrix (Fin 4) (Fin 4) R →+* S) : IsUnit (4 : S) := by
  have h1 : IsUnit (4 : R) := by
    have := h.mul h
    norm_num at this
    exact this
  have h2 := h1.map (f.comp (Matrix.scalar (Fin 4)))
  rwa [map_ofNat] at h2

theorem part1 (F : RingCat.{0}ᵒᵖ ⥤ Type) (hF : ExtendsSpec F) (R S : Type) [Ring R] [Ring S] (h : IsUnit (2 : R))
    (f : Matrix (Fin 4) (Fin 4) R →+* S) : IsEmpty (pts F S) := by
  obtain ⟨e⟩ := hF
  exact empty_of_hom F e (four_unit h f) (f.comp (Int.castRingHom R).mapMatrix)

theorem no_equiv (F : RingCat.{0}ᵒᵖ ⥤ Type) (hF : ExtendsSpec F) : ¬ Nonempty (pts F ℂ ≃ pts F (Matrix (Fin 4) (Fin 4) ℂ)) := by
  rintro ⟨g⟩
  have h1 := part1 F hF ℂ _ (isUnit_iff_ne_zero.2 two_ne_zero) (RingHom.id (Matrix (Fin 4) (Fin 4) ℂ))
  obtain ⟨e⟩ := hF
  let x : PrimeSpectrum ℂ := ⟨⊥, Ideal.isPrime_bot⟩
  exact h1.false (g (e.inv.app (Opposite.op (CommRingCat.of ℂ)) x))

end Aux336935

open Aux336935 in
theorem OMA.solution : type_of% @OMA.S_mo_336935.main := by
  refine ⟨exists_ext, fun F hF => ⟨?_, ?_, ?_⟩⟩
  · intro R S _ _ h f
    exact part1 F hF R S h f
  · intro h
    exact no_equiv F hF (h _ _ ⟨ModuleCat.matrixEquivalence ℂ (0 : Fin 4)⟩)
  · intro h
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
    letI := HasDerivedCategory.standard (ModuleCat.{0} (Matrix (Fin 4) (Fin 4) ℂ))
    exact no_equiv F hF (h _ _ (derived_equiv (ModuleCat.matrixEquivalence ℂ (0 : Fin 4))))
