import OMAStatements.S_mo_352207
import Mathlib

namespace OMA_Helpers
open CategoryTheory HomologicalComplex MonoidalCategory OMA.S_mo_352207
universe u

lemma exactAt_fun {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    K.ExactAt n ↔ Function.Exact (K.d (n-1) n) (K.d n (n+1)) := by
  rw [exactAt_iff' K (n-1) n (n+1) (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

def per {R : Type u} [CommRing R] (X : Type u) [AddCommGroup X] [Module R X]
    (d : X →ₗ[R] X) (hd : d ∘ₗ d = 0) : CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := ModuleCat.of R X
  d i j := if i + 1 = j then ModuleCat.ofHom d else 0
  shape i j hij := by
    change i + 1 ≠ j at hij
    simp [hij]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    simp only [hij, hjk, ↓reduceIte]
    rw [← ModuleCat.ofHom_comp, hd]
    rfl

lemma per_d {R : Type u} [CommRing R] (X : Type u) [AddCommGroup X] [Module R X]
    (d : X →ₗ[R] X) (hd : d ∘ₗ d = 0) (i j : ℤ) (h : i + 1 = j) :
    (per X d hd).d i j = ModuleCat.ofHom d := if_pos h

lemma per_exact {R : Type u} [CommRing R] (X : Type u) [AddCommGroup X] [Module R X]
    (d : X →ₗ[R] X) (hd : d ∘ₗ d = 0) (n : ℤ) :
    (per X d hd).ExactAt n ↔ Function.Exact d d := by
  rw [exactAt_fun, per_d X d hd _ _ (by omega), per_d X d hd _ _ rfl]
  rfl

lemma zero_quasiIso_iff {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ L) (hK : ∀ n, K.ExactAt n) : QuasiIso f ↔ ∀ n, L.ExactAt n := by
  rw [quasiIso_iff]
  exact forall_congr' fun n => quasiIsoAt_iff_exactAt f n (hK n)

lemma flat_iff {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    Module.Flat R M ↔ (tensorLeft M).PreservesHomology := by
  rw [Module.Flat.iff_lTensor_preserves_shortComplex_exact]
  exact ⟨fun h => Functor.preservesHomology_of_map_exact _ h, fun h C hC => hC.map _⟩

lemma flat_of {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (H : ∀ {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L), QuasiIso f →
      QuasiIso (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ f hf
  let C := B ⧸ LinearMap.range f
  let g : B →ₗ[R] C := (LinearMap.range f).mkQ
  let d : (A × B × C) →ₗ[R] (A × B × C) :=
    LinearMap.prod 0 (LinearMap.prod (f ∘ₗ LinearMap.fst R A (B × C))
      (g ∘ₗ LinearMap.fst R B C ∘ₗ LinearMap.snd R A (B × C)))
  have hgf : ∀ a, g (f a) = 0 := fun a => (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
  have hdv : ∀ a b c, d (a, b, c) = (0, f a, g b) := fun a b c => rfl
  have hd : d ∘ₗ d = 0 := by
    ext x <;> simp [hdv, hgf]
  have hex : Function.Exact d d := by
    rintro ⟨a, b, c⟩
    constructor
    · intro h
      rw [hdv] at h
      simp only [Prod.mk_eq_zero, true_and] at h
      have ha : a = 0 := hf (by simpa using h.1)
      obtain ⟨a', ha'⟩ := (Submodule.Quotient.mk_eq_zero _).1 h.2
      obtain ⟨b', hb'⟩ := Submodule.mkQ_surjective _ c
      exact ⟨(a', b', 0), by rw [hdv, ha', ha]; exact congrArg _ (congrArg _ hb')⟩
    · rintro ⟨y, hy⟩
      rw [← hy]
      exact LinearMap.congr_fun hd y
  let Z : CochainComplex (ModuleCat.{u} R) ℤ := per PUnit 0 (by simp)
  have hZ : ∀ n, Z.ExactAt n := fun n =>
    (per_exact _ _ _ n).2 fun x => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  have hq : QuasiIso (0 : Z ⟶ per _ d hd) :=
    (zero_quasiIso_iff _ hZ).2 fun n => (per_exact _ _ _ n).2 hex
  have hZ' : ∀ n, (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z).ExactAt n := by
    intro n
    rw [exactAt_fun]
    have : Subsingleton (TensorProduct R M PUnit.{u+1}) := inferInstance
    exact fun x => ⟨fun _ => ⟨0, this.elim _ _⟩, fun _ => this.elim _ _⟩
  have h0 := (zero_quasiIso_iff _ hZ').1 (H _ hq) 0
  rw [exactAt_fun] at h0
  have h1 : Function.Exact (d.lTensor M) (d.lTensor M) := by
    have e1 := per_d _ d hd (0-1) 0 (by omega)
    have e2 := per_d _ d hd 0 (0+1) rfl
    simp only [Functor.mapHomologicalComplex_obj_d] at h0
    rw [e1, e2] at h0
    exact h0
  rw [injective_iff_map_eq_zero]
  intro x hx
  have c1 : d ∘ₗ LinearMap.inl R A (B × C) =
      (LinearMap.inr R A (B × C) ∘ₗ LinearMap.inl R B C) ∘ₗ f := by
    ext x <;> simp [hdv]
  have c2 : LinearMap.fst R A (B × C) ∘ₗ d = 0 := by
    ext x <;> simp [hdv]
  obtain ⟨y, hy⟩ := (h1 ((LinearMap.inl R A (B × C)).lTensor M x)).1 (by
    rw [← LinearMap.lTensor_comp_apply, c1, LinearMap.lTensor_comp_apply, hx, map_zero])
  have h2 := congrArg ((LinearMap.fst R A (B × C)).lTensor M) hy
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, c2,
    LinearMap.fst_comp_inl] at h2
  simpa using h2.symm

lemma zero_exact (n : ℤ) : zeroComplex.ExactAt n := by
  rw [exactAt_fun]
  exact fun x => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩

lemma two_d (i j : ℤ) (h : i + 1 = j) : twoComplex.d i j =
    ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) := if_pos h

lemma two_exact (n : ℤ) : twoComplex.ExactAt n := by
  rw [exactAt_fun, two_d _ _ (by omega), two_d _ _ rfl]
  have : ∀ x : ZMod 4, 2 * x = 0 ↔ ∃ y : ZMod 4, 2 * y = x := by decide
  exact this

lemma not_q : ¬ QuasiIso (((tensorRight mod2Module).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (0 : zeroComplex ⟶ twoComplex)) := by
  intro h
  have hZ' : ∀ n, (((tensorRight mod2Module).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj zeroComplex).ExactAt n := by
    intro n
    rw [exactAt_fun]
    have : Subsingleton (TensorProduct (ZMod 4) PUnit.{1} mod2Module) := inferInstance
    exact fun x => ⟨fun _ => ⟨0, this.elim _ _⟩, fun _ => this.elim _ _⟩
  have h0 := (zero_quasiIso_iff _ hZ').1 h 0
  rw [exactAt_fun] at h0
  simp only [Functor.mapHomologicalComplex_obj_d] at h0
  rw [two_d _ _ (by omega), two_d _ _ rfl] at h0
  have h1 : Function.Exact ((LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)).rTensor mod2Module)
    ((LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)).rTensor mod2Module) := h0
  have h2 : ∀ m : mod2Module, (2 : ZMod 4) • m = 0 := by
    have : ∀ m : ZMod 2, (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4)) * m = 0 := by
      decide
    exact this
  have hz : (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)).rTensor mod2Module = 0 := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← smul_eq_mul,
      TensorProduct.smul_tmul, h2, TensorProduct.tmul_zero]
    rfl
  rw [hz] at h1
  let o : mod2Module := (1 : ZMod 2)
  obtain ⟨y, hy⟩ := (h1 ((1 : ZMod 4) ⊗ₜ[ZMod 4] o)).1 rfl
  have h3 := congrArg (TensorProduct.lid (ZMod 4) mod2Module) hy
  rw [TensorProduct.lid_tmul, one_smul, LinearMap.zero_apply, map_zero] at h3
  exact absurd (show (0 : ZMod 2) = 1 from h3) (by decide)

end OMA_Helpers

open CategoryTheory HomologicalComplex MonoidalCategory OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_352207.main := by
  have key : ∀ {R : Type _} [CommRing R] (M : ModuleCat R), Module.Flat R M →
      ∀ {K L : CochainComplex (ModuleCat R) ℤ} (f : K ⟶ L), QuasiIso f →
        QuasiIso (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
    intro R _ M hM K L f hf
    have := (flat_iff M).1 hM
    infer_instance
  refine ⟨fun M => ⟨flat_iff M, key M, flat_of M⟩, fun {K} _ M => ?_, fun n => ?_, ?_, not_q⟩
  · have hM : Module.Flat K M := inferInstance
    exact ⟨hM, key M hM, fun C hC n => Module.Flat.rTensor_shortComplex_exact M (C.sc n) (hC n)⟩
  · exact (inferInstance : Module.Flat (ZMod 4) (ZMod 4))
  · exact (zero_quasiIso_iff _ zero_exact).2 two_exact
